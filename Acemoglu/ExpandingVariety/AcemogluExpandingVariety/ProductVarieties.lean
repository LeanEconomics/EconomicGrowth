/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluExpandingVariety.KnowledgeSpillovers
import TIOProductDifferentiation.DixitStiglitz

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
