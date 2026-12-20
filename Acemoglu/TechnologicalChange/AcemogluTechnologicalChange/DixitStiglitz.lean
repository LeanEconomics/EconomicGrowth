/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import TIOProductDifferentiation.DixitStiglitz

/-! # The Dixit–Stiglitz model with finitely many varieties (Acemoglu §12.4.1)

Acemoglu, *Introduction to Modern Economic Growth*, §12.4.1, MS pp. 460–463, with Exercises
12.10–12.12 (MS p. 471).

Utility `u(C, y)` with the CES index `C = (Σᵢ cᵢ^{(ε−1)/ε})^{ε/(ε−1)}` (12.8), `ε > 1`, which is
Tirole's `cesIndex` with `ρ = (ε − 1)/ε` (`dsIndex`); budget `Σ pᵢcᵢ + y ≤ m` (12.9); the ideal
price index `P = (Σ pᵢ^{1−ε})^{1/(1−ε)}` (12.11, `priceIndex`); demands
`cᵢ = (pᵢ/P)^{−ε}C` (12.10, `dsDemand`).

* Love of variety: `C(C̄/N, …, C̄/N) = N^{1/(ε−1)}C̄`, so `u` rises with `N`
  (`claim_12_4_1_love_of_variety`, Tirole's `ds_symmetric_point`).
* The first-order conditions: between varieties (`equation_12_9_foc`, from Tirole's
  `eq_7_18`) and between `C` and `y` (`equation_12_12_foc`).
* (12.10)–(12.11): the demand system reproduces `C`, its expenditure is `PC`, and it satisfies
  (12.10) (`equation_12_10`); conversely (12.10) and the definition of `C` force (12.11)
  (`exercise_12_10`, also `equation_12_11`).
* (12.13)–(12.14): ignoring its effect on `P` and `C`, a firm's unique optimal price is
  `εψ/(ε − 1)` (`equation_12_14`, from Tirole's `eq_7_19`), the Lerner rule (`claim_7_5_i`).
* (12.15) and profits: `P = N^{−1/(ε−1)}εψ/(ε − 1)` (`equation_12_15`),
  `π = N^{−ε/(ε−1)}Cψ/(ε − 1) = (m − g)/(εN)` and `C = N^{1/(ε−1)}(ε − 1)(m − g)/(εψ)`
  (`claim_12_4_1_profit`, from the symmetric identity `ds_symmetric_profit`).
* Exercise 12.12 (`g` for the printed `v`): `∂π/∂N > 0` iff `P g_P(P, m) > (ε − 1)(m − g)`
  (`exercise_12_12`), with instances where profits rise (`exercise_12_12_rising`) and fall
  (`exercise_12_12_falling`) with `N`.
* Exercise 12.11: with the own effect on `P` (and on spending `E(P) = m − g(P, m)`), the price
  index responds by `∂P/∂pᵢ = P sᵢ/pᵢ` (`exercise_12_11_index`), the first-order condition at
  a symmetric point gives `p = ψ(1 + B)/B` with `B = (ε − 1)(1 − 1/N) − ζ/N`, `ζ` the elasticity
  of `E` (`exercise_12_11_foc`), and `p → εψ/(ε − 1)` as `N → ∞` (`exercise_12_11_limit`).
-/

namespace Acemoglu.TechnologicalChange

open Set Filter Topology TIO.ProductSelection

/-! ### Definitions -/

/-- The Dixit–Stiglitz consumption index (12.8): Tirole's `cesIndex` with `ρ = (ε − 1)/ε`. -/
noncomputable def dsIndex {N : ℕ} (ε : ℝ) (c : Fin N → ℝ) : ℝ := cesIndex ((ε - 1) / ε) c

/-- The ideal price index (12.11): `P = (Σᵢ pᵢ^{1−ε})^{1/(1−ε)}`. -/
noncomputable def priceIndex {N : ℕ} (ε : ℝ) (p : Fin N → ℝ) : ℝ :=
  (∑ i, p i ^ (1 - ε)) ^ (1 / (1 - ε))

/-- The demand for a variety with price `pᵢ` (12.10): `cᵢ = (pᵢ/P)^{−ε}C`. -/
noncomputable def dsDemand (ε P C pi : ℝ) : ℝ := (pi / P) ^ (-ε) * C

/-- The monopoly price `εψ/(ε − 1)` (12.14). -/
noncomputable def dsMarkupPrice (ε ψ : ℝ) : ℝ := ε / (ε - 1) * ψ

theorem ds_rho_ne {ε : ℝ} (hε : 1 < ε) : (ε - 1) / ε ≠ 0 :=
  div_ne_zero (by linarith) (by linarith)

theorem ds_one_div_rho (ε : ℝ) : 1 / ((ε - 1) / ε) = ε / (ε - 1) := by
  rw [one_div_div]

/-! ### Love of variety (p. 460) -/

/-- Acemoglu, §12.4.1, MS p. 460 (love of variety): splitting `C̄ > 0` equally over `N ≥ 1`
varieties gives `C = N^{1/(ε−1)}C̄`, so for `u` strictly increasing in `C` the utility
`u(N^{1/(ε−1)}C̄, y)` is strictly increasing in `N`. -/
theorem claim_12_4_1_love_of_variety {ε Cbar : ℝ} (hε : 1 < ε) (hC : 0 < Cbar) :
    (∀ N : ℕ, 1 ≤ N → dsIndex ε (fun _ : Fin N => Cbar / N) = (N : ℝ) ^ (1 / (ε - 1)) * Cbar) ∧
      ∀ (u : ℝ → ℝ → ℝ), (∀ y, StrictMono fun C => u C y) → ∀ (y : ℝ) (N N' : ℕ), 1 ≤ N →
        N < N' → u ((N : ℝ) ^ (1 / (ε - 1)) * Cbar) y < u ((N' : ℝ) ^ (1 / (ε - 1)) * Cbar) y := by
  refine ⟨fun N hN => ?_, fun u hu y N N' hN hNN' => ?_⟩
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have h := (Prod.ext_iff.1 (TIO.ProductDifferentiation.ds_symmetric_point (n := N) (I := 0)
      (c := 0) (ds_rho_ne hε) (div_pos hC hNr)).1).2
    simp only at h
    rw [dsIndex, h, ds_one_div_rho ε]
    have hε1 : ε - 1 ≠ 0 := by linarith
    have e : ε / (ε - 1) = 1 / (ε - 1) + 1 := by field_simp; ring
    rw [e, Real.rpow_add_one hNr.ne']
    field_simp
  · apply hu y
    have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hlt : (N : ℝ) < N' := by exact_mod_cast hNN'
    have := Real.rpow_lt_rpow hNr hlt (one_div_pos.2 (by linarith : (0 : ℝ) < ε - 1))
    exact mul_lt_mul_of_pos_right this hC

/-! ### First-order conditions (p. 461) -/

/-- Acemoglu, MS p. 461, the first-order condition between varieties: if the positive bundle
`c` maximises `U(m − Σ pⱼcⱼ, C)` (Tirole's `dsUtility`, with `U(y, C) = u(C, y)`), `U` is
differentiable there with `∂U/∂y > 0`, and prices are positive, then
`(cᵢ/cᵢ′)^{−1/ε} = pᵢ/pᵢ′` (from Tirole's `eq_7_18`). -/
theorem equation_12_9_foc {N : ℕ} {U : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {m ε : ℝ}
    {p c : Fin N → ℝ} (hε : 1 < ε) (hc : ∀ j, 0 < c j) (hp : ∀ j, 0 < p j)
    (hmax : ∀ c' : Fin N → ℝ, (∀ j, 0 < c' j) →
      TIO.ProductDifferentiation.dsUtility U m ((ε - 1) / ε) p c' ≤
        TIO.ProductDifferentiation.dsUtility U m ((ε - 1) / ε) p c)
    (hU : HasFDerivAt U L (m - ∑ j, p j * c j, cesIndex ((ε - 1) / ε) c)) (hU1 : 0 < L (1, 0))
    (i i' : Fin N) : (c i / c i') ^ (-1 / ε) = p i / p i' := by
  have h1 := TIO.ProductDifferentiation.eq_7_18 (ds_rho_ne hε) hc hmax hU i
  have h2 := TIO.ProductDifferentiation.eq_7_18 (ds_rho_ne hε) hc hmax hU i'
  set K := L (0, 1) * (∑ j, c j ^ ((ε - 1) / ε)) ^ (1 / ((ε - 1) / ε) - 1) with hK
  have he : (ε - 1) / ε - 1 = -1 / ε := by field_simp; ring
  rw [he] at h1 h2
  have hpos : 0 < c i' ^ (-1 / ε) := Real.rpow_pos_of_pos (hc i') _
  rw [Real.div_rpow (hc i).le (hc i').le, div_eq_div_iff hpos.ne' (hp i').ne']
  have : L (1, 0) * (p i * c i' ^ (-1 / ε)) = L (1, 0) * (c i ^ (-1 / ε) * p i') := by
    calc L (1, 0) * (p i * c i' ^ (-1 / ε)) = (L (1, 0) * p i) * c i' ^ (-1 / ε) := by ring
      _ = K * c i ^ (-1 / ε) * c i' ^ (-1 / ε) := by rw [h1]
      _ = (K * c i' ^ (-1 / ε)) * c i ^ (-1 / ε) := by ring
      _ = L (1, 0) * p i' * c i ^ (-1 / ε) := by rw [h2]
      _ = L (1, 0) * (c i ^ (-1 / ε) * p i') := by ring
  have := mul_left_cancel₀ hU1.ne' this
  linarith

/-- Acemoglu, MS p. 461, the first-order condition between `C` and `y`: if `C` maximises
`u(C, m − PC)` locally and `u` is differentiable at `(C, m − PC)` with `∂u/∂C > 0`, then
`(∂u/∂y)/(∂u/∂C) = 1/P`. -/
theorem equation_12_12_foc {u : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {m P C : ℝ} (hP : 0 < P)
    (hmax : IsLocalMax (fun C' => u (C', m - P * C')) C) (hu : HasFDerivAt u L (C, m - P * C))
    (hC : 0 < L (1, 0)) : L (0, 1) / L (1, 0) = 1 / P := by
  have hpath : HasDerivAt (fun C' : ℝ => (C', m - P * C')) ((1 : ℝ), -P) C := by
    have h2 : HasDerivAt (fun C' : ℝ => m - P * C') (-P) C := by
      simpa using ((hasDerivAt_id C).const_mul P).const_sub m
    exact (hasDerivAt_id C).prodMk h2
  have hd := hu.comp_hasDerivAt C hpath
  have h0 := hmax.hasDerivAt_eq_zero hd
  have hL : L ((1 : ℝ), -P) = L (1, 0) - P * L (0, 1) := by
    rw [TIO.ProductDifferentiation.ds_L_apply]; ring
  rw [hL] at h0
  rw [div_eq_div_iff hC.ne' hP.ne']
  linarith

/-! ### (12.10)–(12.11) (p. 461; Exercise 12.10) -/

/-- The sum `S = Σ pᵢ^{1−ε}` is positive for `N ≥ 1` positive prices, and `P^{1−ε} = S`. -/
theorem priceIndex_spec {N : ℕ} {ε : ℝ} {p : Fin N → ℝ} (hε : 1 < ε) (hN : 1 ≤ N)
    (hp : ∀ i, 0 < p i) :
    0 < ∑ i, p i ^ (1 - ε) ∧ 0 < priceIndex ε p ∧
      priceIndex ε p ^ (1 - ε) = ∑ i, p i ^ (1 - ε) := by
  have hS : 0 < ∑ i, p i ^ (1 - ε) := by
    have : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hp i) _) this
  refine ⟨hS, Real.rpow_pos_of_pos hS _, ?_⟩
  rw [priceIndex, one_div, Real.rpow_inv_rpow hS.le (by linarith)]

/-- `Σᵢ (pᵢ/Q)^{1−ε} = S/Q^{1−ε}` for `Q > 0`. -/
theorem ds_sum_ratio {N : ℕ} {ε Q : ℝ} {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) (hQ : 0 < Q) :
    ∑ i, (p i / Q) ^ (1 - ε) = (∑ i, p i ^ (1 - ε)) / Q ^ (1 - ε) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Real.div_rpow (hp i).le hQ.le _

/-- `((pᵢ/Q)^{−ε}C)^{(ε−1)/ε} = (pᵢ/Q)^{1−ε}C^{(ε−1)/ε}`. -/
theorem ds_demand_rpow {ε Q C pi : ℝ} (hε : 1 < ε) (hpi : 0 < pi) (hQ : 0 < Q) (hC : 0 ≤ C) :
    dsDemand ε Q C pi ^ ((ε - 1) / ε) = (pi / Q) ^ (1 - ε) * C ^ ((ε - 1) / ε) := by
  have hr : 0 ≤ pi / Q := (div_pos hpi hQ).le
  rw [dsDemand, Real.mul_rpow (Real.rpow_nonneg hr _) hC, ← Real.rpow_mul hr]
  congr 2
  field_simp
  ring

/-- Acemoglu, equations (12.10)–(12.11), MS p. 461: with `N ≥ 1` positive prices, `P` from
(12.11) and `C > 0`, the demands `cᵢ = (pᵢ/P)^{−ε}C` satisfy (12.10) `(cᵢ/C)^{−1/ε} = pᵢ/P`,
reproduce the index (`dsIndex ε c = C`) and cost `Σ pᵢcᵢ = PC`, so the budget becomes
`PC + y ≤ m`. -/
theorem equation_12_10 {N : ℕ} {ε C : ℝ} {p : Fin N → ℝ} (hε : 1 < ε) (hN : 1 ≤ N)
    (hp : ∀ i, 0 < p i) (hC : 0 < C) :
    (∀ i, (dsDemand ε (priceIndex ε p) C (p i) / C) ^ (-1 / ε) = p i / priceIndex ε p) ∧
      dsIndex ε (fun i => dsDemand ε (priceIndex ε p) C (p i)) = C ∧
      ∑ i, p i * dsDemand ε (priceIndex ε p) C (p i) = priceIndex ε p * C := by
  obtain ⟨hS, hP, hPS⟩ := priceIndex_spec hε hN hp
  set P := priceIndex ε p with hPdef
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have hr : 0 ≤ p i / P := (div_pos (hp i) hP).le
    rw [dsDemand, mul_div_assoc, div_self hC.ne', mul_one, ← Real.rpow_mul hr]
    rw [show -ε * (-1 / ε) = 1 by field_simp, Real.rpow_one]
  · rw [dsIndex, cesIndex]
    have : ∑ i, dsDemand ε P C (p i) ^ ((ε - 1) / ε) = C ^ ((ε - 1) / ε) := by
      rw [Finset.sum_congr rfl fun i _ => ds_demand_rpow hε (hp i) hP hC.le, ← Finset.sum_mul,
        ds_sum_ratio hp hP, ← hPS, div_self (Real.rpow_pos_of_pos hP _).ne', one_mul]
    rw [this, one_div, Real.rpow_rpow_inv hC.le (ds_rho_ne hε)]
  · have hterm : ∀ i, p i * dsDemand ε P C (p i) = P * C * (p i / P) ^ (1 - ε) := by
      intro i
      have hr : 0 < p i / P := div_pos (hp i) hP
      rw [dsDemand, show (1 - ε) = -ε + 1 by ring, Real.rpow_add_one hr.ne']
      field_simp
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, ds_sum_ratio hp hP, ← hPS,
      div_self (Real.rpow_pos_of_pos hP _).ne', mul_one]

/-- Acemoglu, Exercise 12.10, MS p. 471: (12.10) with some index `Q > 0` (that is,
`(cᵢ/C)^{−1/ε} = pᵢ/Q` for all `i`, `cᵢ > 0`) together with the definition of `C` (12.8)
forces `Q` to be the ideal price index (12.11). -/
theorem exercise_12_10 {N : ℕ} {ε C Q : ℝ} {p c : Fin N → ℝ} (hε : 1 < ε) (hN : 1 ≤ N)
    (hp : ∀ i, 0 < p i) (hc : ∀ i, 0 < c i) (hC : 0 < C) (hQ : 0 < Q)
    (hfoc : ∀ i, (c i / C) ^ (-1 / ε) = p i / Q) (hCdef : C = dsIndex ε c) :
    Q = priceIndex ε p := by
  obtain ⟨hS, -, -⟩ := priceIndex_spec hε hN hp
  have hci : ∀ i, c i = dsDemand ε Q C (p i) := by
    intro i
    have h := hfoc i
    have hr : 0 ≤ c i / C := (div_pos (hc i) hC).le
    have : c i / C = (p i / Q) ^ (-ε) := by
      rw [← h, ← Real.rpow_mul hr, show -1 / ε * -ε = 1 by field_simp, Real.rpow_one]
    rw [dsDemand, ← this]
    field_simp
  have hsum : ∑ i, c i ^ ((ε - 1) / ε) = C ^ ((ε - 1) / ε) := by
    have h := hCdef
    rw [dsIndex, cesIndex, one_div] at h
    have hs0 : 0 ≤ ∑ i, c i ^ ((ε - 1) / ε) :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hc i).le _
    rw [h, Real.rpow_inv_rpow hs0 (ds_rho_ne hε)]
  have hCr : 0 < C ^ ((ε - 1) / ε) := Real.rpow_pos_of_pos hC _
  rw [Finset.sum_congr rfl fun i _ => by rw [hci i, ds_demand_rpow hε (hp i) hQ hC.le],
    ← Finset.sum_mul, ds_sum_ratio hp hQ] at hsum
  have h1 : (∑ i, p i ^ (1 - ε)) / Q ^ (1 - ε) = 1 := by
    have := mul_right_cancel₀ hCr.ne' (hsum.trans (one_mul _).symm)
    exact this
  have hQS : Q ^ (1 - ε) = ∑ i, p i ^ (1 - ε) := by
    have hQe : 0 < Q ^ (1 - ε) := Real.rpow_pos_of_pos hQ _
    field_simp at h1
    linarith
  rw [priceIndex, ← hQS, one_div, Real.rpow_rpow_inv hQ.le (by linarith)]

/-- Acemoglu, equation (12.11), MS p. 461: the ideal price index is the unit cost of the
index — the demand system of (12.10) costs `P` per unit of `C` (`equation_12_10`), and it is
the only index consistent with (12.10) (`exercise_12_10`). -/
theorem equation_12_11 {N : ℕ} {ε : ℝ} {p : Fin N → ℝ} (hε : 1 < ε) (hN : 1 ≤ N)
    (hp : ∀ i, 0 < p i) :
    ∑ i, p i * dsDemand ε (priceIndex ε p) 1 (p i) = priceIndex ε p ∧
      dsIndex ε (fun i => dsDemand ε (priceIndex ε p) 1 (p i)) = 1 := by
  obtain ⟨-, h2, h3⟩ := equation_12_10 (C := 1) hε hN hp one_pos
  exact ⟨by rw [h3, mul_one], h2⟩

/-! ### (12.13)–(12.14): the monopoly price (p. 462) -/

/-- For `x > 0`: `(x/P)^{−ε}C = (P^εC)x^{−(1/(1−ρ))}` with `ρ = (ε − 1)/ε`, Tirole's
constant-elasticity form. -/
theorem ds_demand_tirole {ε P C x : ℝ} (hε : 1 < ε) (hP : 0 < P) (hx : 0 < x) :
    dsDemand ε P C x = P ^ ε * C * x ^ (-(1 / (1 - (ε - 1) / ε))) := by
  have e : -(1 / (1 - (ε - 1) / ε)) = -ε := by field_simp; ring
  rw [e, dsDemand, Real.div_rpow hx.le hP.le, Real.rpow_neg hP.le, Real.rpow_neg hx.le]
  field_simp

/-- Acemoglu, equations (12.13)–(12.14), MS p. 462: taking `P > 0` and `C > 0` as given, the
profit `(pᵢ − ψ)(pᵢ/P)^{−ε}C` of variety `i` is maximised over `pᵢ > 0` at the constant markup
`pᵢ = εψ/(ε − 1)` and only there (Tirole's `eq_7_19`); the Lerner rule
`p(1 − 1/ε) = ψ` holds (Tirole's `claim_7_5_i`). -/
theorem equation_12_14 {ε P C ψ : ℝ} (hε : 1 < ε) (hP : 0 < P) (hC : 0 < C) (hψ : 0 < ψ) :
    0 < dsMarkupPrice ε ψ ∧
      (∀ p, 0 < p → (p - ψ) * dsDemand ε P C p ≤
        (dsMarkupPrice ε ψ - ψ) * dsDemand ε P C (dsMarkupPrice ε ψ)) ∧
      (∀ p₀, 0 < p₀ → (∀ p, 0 < p → (p - ψ) * dsDemand ε P C p ≤ (p₀ - ψ) * dsDemand ε P C p₀) →
        p₀ = dsMarkupPrice ε ψ) ∧
      dsMarkupPrice ε ψ * (1 - 1 / ε) = ψ := by
  have hρ0 : 0 < (ε - 1) / ε := div_pos (by linarith) (by linarith)
  have hρ1 : (ε - 1) / ε < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hk : 0 < P ^ ε * C := mul_pos (Real.rpow_pos_of_pos hP _) hC
  have hmk : ψ / ((ε - 1) / ε) = dsMarkupPrice ε ψ := by
    rw [dsMarkupPrice]; field_simp
  obtain ⟨⟨h0, hmax⟩, huniq⟩ := TIO.ProductDifferentiation.eq_7_19 hk hψ hρ0 hρ1
  rw [hmk] at h0 hmax huniq
  have hprof : ∀ x, 0 < x → TIO.Monopoly.priceProfit
      (fun x => P ^ ε * C * x ^ (-(1 / (1 - (ε - 1) / ε)))) (fun q => ψ * q) x =
        (x - ψ) * dsDemand ε P C x := by
    intro x hx
    rw [TIO.Monopoly.priceProfit, ds_demand_tirole hε hP hx]; ring
  refine ⟨h0, fun p hp => ?_, fun p₀ hp₀ hall => ?_, ?_⟩
  · have := hmax p hp
    rwa [hprof p hp, hprof _ h0] at this
  · apply huniq
    refine ⟨hp₀, fun p hp => ?_⟩
    rw [hprof p hp, hprof p₀ hp₀]
    exact hall p hp
  · have : ε - 1 ≠ 0 := by linarith
    rw [dsMarkupPrice]; field_simp

/-! ### (12.15) and profits (pp. 462–463) -/

/-- The symmetric identity behind (12.15) and the profit formulas: with every variety priced
at `p > 0`, `N > 0` varieties, `P = N^{−1/(ε−1)}p`, spending `E` on the varieties and
`C = E/P`, each variety sells `(p/P)^{−ε}C = E/(pN)`. -/
theorem ds_symmetric_demand {ε N p E : ℝ} (hε : 1 < ε) (hN : 0 < N) (hp : 0 < p) :
    dsDemand ε (N ^ (-1 / (ε - 1)) * p) (E / (N ^ (-1 / (ε - 1)) * p)) p = E / (p * N) := by
  have hNa : 0 < N ^ (-1 / (ε - 1)) := Real.rpow_pos_of_pos hN _
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hratio : p / (N ^ (-1 / (ε - 1)) * p) = N ^ (1 / (ε - 1)) := by
    rw [mul_comm, ← div_div, div_self hp.ne', one_div, ← Real.rpow_neg hN.le]
    congr 1; ring
  rw [dsDemand, hratio, ← Real.rpow_mul hN.le]
  have e1 : N ^ (1 / (ε - 1) * -ε) = N ^ (-1 / (ε - 1)) / N := by
    rw [← Real.rpow_sub_one hN.ne']; congr 1; field_simp; ring
  rw [e1]
  field_simp

/-- Acemoglu, equation (12.15), MS p. 462: with `N ≥ 1` varieties all priced at `p > 0`,
`P = N^{−1/(ε−1)}p`; at the markup price, `P = N^{−1/(ε−1)}εψ/(ε − 1)`. -/
theorem equation_12_15 {N : ℕ} {ε p : ℝ} (hε : 1 < ε) (hN : 1 ≤ N) (hp : 0 < p) :
    priceIndex ε (fun _ : Fin N => p) = (N : ℝ) ^ (-1 / (ε - 1)) * p := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hε2 : 1 - ε ≠ 0 := by linarith
  rw [priceIndex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.mul_rpow hNr.le (Real.rpow_nonneg hp.le _), one_div,
    Real.rpow_rpow_inv hp.le (by linarith)]
  congr 2
  field_simp
  ring

/-- Acemoglu, §12.4.1, MS pp. 462–463, profits at the symmetric markup equilibrium, `N > 0`
varieties (`N` real), `P = N^{−1/(ε−1)}εψ/(ε − 1)`, spending `E = m − g(P, m)` and
`C = E/P` (12.12): `π = N^{−ε/(ε−1)}Cψ/(ε − 1) = E/(εN)` and
`C = N^{1/(ε−1)}(ε − 1)E/(εψ)`. -/
theorem claim_12_4_1_profit {ε ψ N E : ℝ} (hε : 1 < ε) (hψ : 0 < ψ) (hN : 0 < N) :
    let P := N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ
    (dsMarkupPrice ε ψ - ψ) * dsDemand ε P (E / P) (dsMarkupPrice ε ψ) =
        N ^ (-ε / (ε - 1)) * (E / P) * ψ / (ε - 1) ∧
      (dsMarkupPrice ε ψ - ψ) * dsDemand ε P (E / P) (dsMarkupPrice ε ψ) = E / (ε * N) ∧
      E / P = N ^ (1 / (ε - 1)) * ((ε - 1) / (ε * ψ) * E) := by
  intro P
  have hpm : 0 < dsMarkupPrice ε ψ := by
    rw [dsMarkupPrice]; have : 0 < ε - 1 := by linarith
    positivity
  have hd := ds_symmetric_demand (E := E) hε hN hpm
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hNa : 0 < N ^ (-1 / (ε - 1)) := Real.rpow_pos_of_pos hN _
  have e1 : N ^ (-ε / (ε - 1)) = N ^ (-1 / (ε - 1)) / N := by
    rw [← Real.rpow_sub_one hN.ne']; congr 1; field_simp; ring
  have e2 : N ^ (1 / (ε - 1)) = (N ^ (-1 / (ε - 1)))⁻¹ := by
    rw [← Real.rpow_neg hN.le]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hd, e1]; simp only [P, dsMarkupPrice]; field_simp; ring
  · rw [hd]; simp only [dsMarkupPrice]; field_simp; ring
  · rw [e2]; simp only [P, dsMarkupPrice]; field_simp

/-! ### Exercise 12.12: profits and the number of varieties (pp. 463, 471) -/

/-- Acemoglu, Exercise 12.12, MS p. 471 (the printed `v(·)` is the `g(·, m)` of (12.12)): with
`P(N) = N^{−1/(ε−1)}εψ/(ε − 1)` and `π(N) = (m − G(P(N)))/(εN)`, if `G = g(·, m)` is
differentiable at `P(N)` with derivative `G′`, then
`π′(N) = [G′P(N)/(ε − 1) − (m − G(P(N)))]/(εN²)`, so profits rise with `N` iff
`P g_P(P, m) > (ε − 1)(m − g(P, m))`. -/
theorem exercise_12_12 {ε ψ m N G' : ℝ} {G : ℝ → ℝ} (hε : 1 < ε) (hN : 0 < N)
    (hG : HasDerivAt G G' (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)) :
    let P := N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ
    HasDerivAt (fun N' => (m - G (N' ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)) / (ε * N'))
        ((G' * P / (ε - 1) - (m - G P)) / (ε * N ^ 2)) N ∧
      (0 < (G' * P / (ε - 1) - (m - G P)) / (ε * N ^ 2) ↔ (ε - 1) * (m - G P) < P * G') := by
  intro P
  have hε1 : 0 < ε - 1 := by linarith
  have hPd : HasDerivAt (fun N' => N' ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ)
      (-P / ((ε - 1) * N)) N := by
    have h := (Real.hasDerivAt_rpow_const (p := -1 / (ε - 1)) (Or.inl hN.ne')).mul_const
      (dsMarkupPrice ε ψ)
    convert h using 1
    simp only [P]
    rw [Real.rpow_sub_one hN.ne']
    field_simp
  have hnum := (hG.comp N hPd).const_sub m
  have hden : HasDerivAt (fun N' => ε * N') ε N := by simpa using (hasDerivAt_id N).const_mul ε
  have hq := hnum.div hden (by positivity)
  refine ⟨hq.congr_deriv ?_, ?_⟩
  · simp only [Function.comp, P]
    field_simp
  · rw [div_pos_iff_of_pos_right (by positivity), sub_pos, lt_div_iff₀ hε1]
    constructor <;> intro h <;> linarith

/-- Exercise 12.12, profits rising with `N`: `ε = 2`, `ψ = 1/2`, `m = 2`, `g(P, m) = P²` (the
`U = C + v(y)` household of Exercise 12.13 with `α = 1/2`): at `N = 1`, `P = 1` and
`π′(1) = 1/2 > 0`. -/
theorem exercise_12_12_rising :
    HasDerivAt (fun N' : ℝ => (2 - (N' ^ (-1 / ((2 : ℝ) - 1)) * dsMarkupPrice 2 (1 / 2)) ^ 2) /
      (2 * N')) (1 / 2) 1 := by
  have hP : (1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) * dsMarkupPrice 2 (1 / 2) = 1 := by
    rw [Real.one_rpow, dsMarkupPrice]; norm_num
  have hG : HasDerivAt (fun P : ℝ => P ^ 2) 2 ((1 : ℝ) ^ (-1 / ((2 : ℝ) - 1)) *
      dsMarkupPrice 2 (1 / 2)) := by
    rw [hP]; simpa using hasDerivAt_pow 2 (1 : ℝ)
  have h := (exercise_12_12 (m := 2) (G := fun P => P ^ 2) (by norm_num) one_pos hG).1
  rw [hP] at h
  convert h using 1
  norm_num

/-- Exercise 12.12, profits falling with `N`: if `g` does not depend on `P` (`G′ = 0`) and
spending `m − g` is positive, `π′(N) < 0`. -/
theorem exercise_12_12_falling {ε ψ m N g0 : ℝ} (hε : 1 < ε) (hN : 0 < N) (hE : g0 < m) :
    HasDerivAt (fun N' => (m - g0) / (ε * N')) (-(m - g0) / (ε * N ^ 2)) N ∧
      -(m - g0) / (ε * N ^ 2) < 0 := by
  have hG : HasDerivAt (fun _ : ℝ => g0) 0 (N ^ (-1 / (ε - 1)) * dsMarkupPrice ε ψ) :=
    hasDerivAt_const _ _
  have h := (exercise_12_12 (m := m) hε hN hG).1
  refine ⟨?_, ?_⟩
  · convert h using 1; ring
  · apply div_neg_of_neg_of_pos (by linarith); have : 0 < ε := by linarith
    positivity

/-! ### Exercise 12.11: the own-price effect on the price index (pp. 462, 471) -/

/-- Variety `i`'s own-price version of the price index: `P(x) = (x^{1−ε} + K)^{1/(1−ε)}`, with
`K = Σ_{j≠i} pⱼ^{1−ε}`. -/
noncomputable def ownIndex (ε K x : ℝ) : ℝ := (x ^ (1 - ε) + K) ^ (1 / (1 - ε))

/-- Variety `i`'s expenditure share `s(x) = x^{1−ε}/(x^{1−ε} + K)`. -/
noncomputable def ownShare (ε K x : ℝ) : ℝ := x ^ (1 - ε) / (x ^ (1 - ε) + K)

/-- Acemoglu, Exercise 12.11, MS p. 471, the own effect on the index: `∂P/∂pᵢ = P sᵢ/pᵢ`
(equivalently `(pᵢ/P)^{−ε}`), and `∂sᵢ/∂pᵢ = (1 − ε)sᵢ(1 − sᵢ)/pᵢ`. -/
theorem exercise_12_11_index {ε K x : ℝ} (hε : 1 < ε) (hK : 0 ≤ K) (hx : 0 < x) :
    HasDerivAt (ownIndex ε K) (ownIndex ε K x * ownShare ε K x / x) x ∧
      HasDerivAt (ownShare ε K) ((1 - ε) * ownShare ε K x * (1 - ownShare ε K x) / x) x := by
  have hxe : 0 < x ^ (1 - ε) := Real.rpow_pos_of_pos hx _
  have hS : 0 < x ^ (1 - ε) + K := by linarith
  have hf : HasDerivAt (fun y => y ^ (1 - ε) + K) ((1 - ε) * x ^ (1 - ε - 1)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).add_const K
  have hxm : x ^ (1 - ε - 1) = x ^ (1 - ε) / x := Real.rpow_sub_one hx.ne' _
  refine ⟨?_, ?_⟩
  · have h := hf.rpow_const (p := 1 / (1 - ε)) (Or.inl hS.ne')
    refine h.congr_deriv ?_
    rw [hxm, Real.rpow_sub_one hS.ne', ownIndex, ownShare]
    have : (1 : ℝ) - ε ≠ 0 := by linarith
    field_simp
  · have hg : HasDerivAt (fun y => y ^ (1 - ε)) ((1 - ε) * x ^ (1 - ε - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have h := hg.div hf hS.ne'
    refine h.congr_deriv ?_
    rw [hxm, ownShare]
    field_simp

/-- Acemoglu, Exercise 12.11, MS p. 471, the first-order condition with the own effect on `P`
and on spending: variety `i` sells `sᵢE(P)/pᵢ` (its share of spending `E(P) = m − g(P, m)`),
so its profit is `π(x) = (x − ψ)s(x)E(P(x))/x`. If `x > 0` is a local maximum, `E(P(x)) > 0` and
`E` has derivative `E′` at `P(x)`, then with `s = s(x)` and `ζ = E′P(x)/E(P(x))`,
`x·B = ψ(1 + B)` where `B = (ε − 1)(1 − s) − ζs`. At a symmetric point with `N` varieties,
`s = 1/N`. -/
theorem exercise_12_11_foc {ε K x ψ E' : ℝ} {E : ℝ → ℝ} (hε : 1 < ε) (hK : 0 ≤ K) (hx : 0 < x)
    (hE : HasDerivAt E E' (ownIndex ε K x)) (hEpos : 0 < E (ownIndex ε K x))
    (hmax : IsLocalMax (fun y => (y - ψ) * (ownShare ε K y * E (ownIndex ε K y) / y)) x) :
    let s := ownShare ε K x
    let ζ := E' * ownIndex ε K x / E (ownIndex ε K x)
    x * ((ε - 1) * (1 - s) - ζ * s) = ψ * (1 + ((ε - 1) * (1 - s) - ζ * s)) := by
  intro s ζ
  obtain ⟨hP, hs⟩ := exercise_12_11_index hε hK hx
  have hxe : 0 < x ^ (1 - ε) := Real.rpow_pos_of_pos hx _
  have hPpos : 0 < ownIndex ε K x := Real.rpow_pos_of_pos (by linarith) _
  have hspos : 0 < ownShare ε K x := div_pos hxe (by linarith)
  have hEP := hE.comp x hP
  have hq := (hs.mul hEP).div (hasDerivAt_id x) hx.ne'
  have hπ := ((hasDerivAt_id x).sub_const ψ).mul hq
  have h0 := hmax.hasDerivAt_eq_zero hπ
  simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply, id] at h0
  simp only [s, ζ]
  generalize ownShare ε K x = S at h0 hspos ⊢
  generalize E (ownIndex ε K x) = e at h0 hEpos ⊢
  generalize ownIndex ε K x = Q at h0 hPpos ⊢
  have h0' : S * e * ψ - (x - ψ) * (ε - 1) * S * (1 - S) * e + (x - ψ) * S ^ 2 * E' * Q = 0 := by
    field_simp at h0
    linear_combination h0
  have hdiv : E' * Q / e * e = E' * Q := div_mul_cancel₀ _ hEpos.ne'
  have key : S * e * (x * ((ε - 1) * (1 - S) - E' * Q / e * S) -
      ψ * (1 + ((ε - 1) * (1 - S) - E' * Q / e * S))) = 0 := by
    linear_combination -h0' - (x - ψ) * S ^ 2 * hdiv
  have hse : S * e ≠ 0 := by positivity
  have := (mul_eq_zero.1 key).resolve_left hse
  linarith

/-- At a symmetric point (`N ≥ 1` varieties at the common price `p`, so
`K = (N − 1)p^{1−ε}`) the own share is `1/N`. -/
theorem exercise_12_11_symmetric_share {ε p : ℝ} {N : ℕ} (hp : 0 < p) (hN : 1 ≤ N) :
    ownShare ε ((N - 1 : ℝ) * p ^ (1 - ε)) p = 1 / N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpe : 0 < p ^ (1 - ε) := Real.rpow_pos_of_pos hp _
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have e : p ^ (1 - ε) + (N - 1 : ℝ) * p ^ (1 - ε) = N * p ^ (1 - ε) := by ring
  rw [ownShare, e, div_mul_eq_div_div_swap, div_self hpe.ne']

/-- Acemoglu, Exercise 12.11, MS p. 471, the limit: at the symmetric point the first-order
condition gives `p_N = ψ(1 + B_N)/B_N` with `B_N = (ε − 1)(1 − 1/N) − ζ_N/N`; for bounded
spending elasticities `ζ_N`, `p_N → εψ/(ε − 1)`, the constant markup (12.14). -/
theorem exercise_12_11_limit {ε ψ M : ℝ} {ζ : ℕ → ℝ} (hε : 1 < ε) (hζ : ∀ n, |ζ n| ≤ M) :
    Tendsto (fun n : ℕ => ψ * (1 + ((ε - 1) * (1 - 1 / (n : ℝ)) - ζ n / n)) /
        ((ε - 1) * (1 - 1 / (n : ℝ)) - ζ n / n)) atTop (𝓝 (dsMarkupPrice ε ψ)) := by
  have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h2 : Tendsto (fun n : ℕ => ζ n / n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => M * (1 / (n : ℝ)))
    · intro n
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, mul_one_div]
      exact div_le_div_of_nonneg_right (hζ n) (Nat.cast_nonneg n)
    · simpa using h1.const_mul M
  have hB : Tendsto (fun n : ℕ => (ε - 1) * (1 - 1 / (n : ℝ)) - ζ n / n) atTop
      (𝓝 (ε - 1)) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (ε - 1)).sub h2
    simpa using this
  have hlim := ((hB.const_add 1).const_mul ψ).div hB (by linarith)
  convert hlim using 2
  rw [dsMarkupPrice]
  have : ε - 1 ≠ 0 := by linarith
  field_simp
  ring

end Acemoglu.TechnologicalChange
