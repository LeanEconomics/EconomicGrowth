/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDirectedTechnicalChange.SemiEndogDTC
import UzawaModern.Growth.Uzawa

/-! # Endogenous labour-augmenting technological change (Acemoglu, §15.6)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 15, §15.6 (MS pp. 591–594), with
Exercises 15.22(1), 15.23–15.25. The second factor is capital, `H = K`, with machine varieties
`N_L`, `N_K`, capital accumulating at the exogenous rate `K̇/K = s_K` (15.46), labour `L`
constant, `γ = γ_K/γ_L`.

* Sector statics (15.15)–(15.17): derived sector output (`laborAugmenting_sectorOutput`,
  `laborAugmenting_sectorOutput_eq`), factor prices as marginal products
  (`laborAugmenting_factorPrice_eq`, `laborAugmenting_marginal_product`), and total machine
  profits `N π = (1 − β) × factor payments` (`laborAugmenting_profit_share`); the relative factor
  price `r/w_L` is (15.19) with `H = K` (`laborAugmenting_ratio`).
* **Proposition 15.12**: `σ < 1` and rising `K/L` make `N_L/N_K` rise (`proposition_15_12`).
* **Proposition 15.13** (**Exercise 15.22(1)**): with `δ < 1`, (15.37) at every date and
  capital deepening, the relative price of the intermediates is not constant: no BGP
  (`proposition_15_13`, `exercise_15_22_1`).
* (15.47) (**Exercise 15.23**): with `δ = 1`, technology market clearing gives
  `rK/(w_L L) = η⁻¹` (`equation_15_47`, `exercise_15_23`); with the exact value of the growing
  capital-sector profits it is `η⁻¹(r − s_K)/r`, still constant (`equation_15_47_exact`,
  `laborAugmenting_value_growing`).
* (15.48): constant capital share and (15.46) give `Ṅ_L/N_L − Ṅ_K/N_K = s_K` (`equation_15_48`).
* (15.49) (**Exercise 15.24**), corrected: `r = β/(1−β) γ_K^{ε/σ} N_K [γ_L^{ε/σ} z^{(σ−1)/σ} +
  γ_K^{ε/σ}]^{1/(σ−1)}` with `z = N_L L/(N_K K)` (`equation_15_49`, `exercise_15_24`); the printed
  formula is false (`equation_15_49_printed_false`).
* **Proposition 15.14**: on any constant growth path (`laborAugmenting_IsCGP`) `N_K` is
  constant, all scientists work on labour-augmenting machines, `N_L` grows at `s_K`, and
  necessarily `s_K = η_L S` (`proposition_15_14_necessary`); when `s_K = η_L S` the constant growth
  path exists, with interest rate that can be any positive target such as `ρ + θ s_K`
  (`proposition_15_14`); the printed claim (existence for every `s_K`) is false
  (`proposition_15_14_printed_false`); output on the path has Uzawa's labour-augmenting
  representation (`proposition_15_14_uzawa`, from EG `labor_augmenting_representation`), with a
  concrete instance (`proposition_15_14_uzawa_instance`).
* **Exercise 15.25**: uniqueness — the capital share pins `z`, the interest rate pins `N_K`, and
  the path from given initial stocks is unique (`exercise_15_25`).
-/

namespace Acemoglu.DirectedTechnicalChange

open Real Filter Topology Set MeasureTheory

section LaborAugmentingStatics

/-- Acemoglu, (15.16)–(15.17), MS p. 574: derived output of the sector using factor `X` with
`N` machine varieties at relative price `p`: `Y = p^{(1−β)/β} N X/(1 − β)`. -/
noncomputable def laborAugmenting_sectorOutput (β p N X : ℝ) : ℝ :=
  p ^ ((1 - β) / β) * N * X / (1 - β)

/-- Acemoglu, §15.3, MS p. 575: the factor price is the value marginal product
`β p Y/X` of the factor in its sector. -/
noncomputable def laborAugmenting_factorPrice (β p N X : ℝ) : ℝ :=
  β * p * laborAugmenting_sectorOutput β p N X / X

/-- Acemoglu, (15.15), MS p. 574: profit per machine `π = β p^{1/β} X`. -/
noncomputable def laborAugmenting_profit (β p X : ℝ) : ℝ :=
  β * p ^ (1 / β) * X

/-- `p · p^{(1−β)/β} = p^{1/β}`. -/
theorem laborAugmenting_rpow_combine {β p : ℝ} (hp : 0 < p) (hβ : β ≠ 0) :
    p * p ^ ((1 - β) / β) = p ^ (1 / β) := by
  conv_lhs => arg 1; rw [← Real.rpow_one p]
  rw [← Real.rpow_add hp]
  congr 1
  field_simp
  ring

/-- Acemoglu, (15.16), MS p. 574: with machine demand `x = p^{1/β}X` for each of the `N`
varieties, `(1−β)⁻¹ (N x^{1−β}) X^β = p^{(1−β)/β} N X/(1−β)`. -/
theorem laborAugmenting_sectorOutput_eq {β p N X : ℝ} (hp : 0 < p) (hX : 0 < X) :
    1 / (1 - β) * (N * (p ^ (1 / β) * X) ^ (1 - β)) * X ^ β =
      laborAugmenting_sectorOutput β p N X := by
  unfold laborAugmenting_sectorOutput
  rw [Real.mul_rpow (by positivity) hX.le, ← Real.rpow_mul hp.le]
  have h1 : X ^ (1 - β) * X ^ β = X := by
    rw [← Real.rpow_add hX]; simp
  have h2 : 1 / β * (1 - β) = (1 - β) / β := by ring
  rw [h2]
  calc 1 / (1 - β) * (N * (p ^ ((1 - β) / β) * X ^ (1 - β))) * X ^ β
      = p ^ ((1 - β) / β) * N * (X ^ (1 - β) * X ^ β) / (1 - β) := by ring
    _ = _ := by rw [h1]

/-- Acemoglu, §15.3, MS p. 575: in the sector production function
`(1−β)⁻¹ M X^β` (`M = ∫ x^{1−β}` fixed), the value marginal product of `X` is `β p Y/X`. -/
theorem laborAugmenting_marginal_product {β p M X : ℝ} (hX : 0 < X) :
    HasDerivAt (fun X => p * (1 / (1 - β) * M * X ^ β))
      (β * (p * (1 / (1 - β) * M * X ^ β)) / X) X := by
  have := ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hX.ne')).const_mul
    (1 / (1 - β) * M)).const_mul p
  convert this using 1
  rw [Real.rpow_sub hX, Real.rpow_one]
  field_simp

/-- The factor price `β p Y/X` equals `β/(1−β) p^{1/β} N`. -/
theorem laborAugmenting_factorPrice_eq {β p N X : ℝ} (hp : 0 < p) (hX : 0 < X) (hβ : β ≠ 0) :
    laborAugmenting_factorPrice β p N X = β / (1 - β) * p ^ (1 / β) * N := by
  unfold laborAugmenting_factorPrice laborAugmenting_sectorOutput
  rw [← laborAugmenting_rpow_combine hp hβ]
  field_simp

/-- Acemoglu, §15.6, MS p. 593: total profits of the machines of a sector are a fraction
`1 − β` of that sector's factor payments, `N π = (1 − β) w X`. -/
theorem laborAugmenting_profit_share {β p N X : ℝ} (hp : 0 < p) (hX : 0 < X) (hβ : β ≠ 0)
    (hβ1 : β ≠ 1) :
    N * laborAugmenting_profit β p X = (1 - β) * laborAugmenting_factorPrice β p N X * X := by
  rw [laborAugmenting_factorPrice_eq hp hX hβ]
  unfold laborAugmenting_profit
  have : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ1)
  field_simp

/-- Acemoglu, (15.19) with `H = K`, MS p. 593: `r/w_L = (p_K/p_L)^{1/β} N_K/N_L`; with
`p_K/p_L` from (15.18) this is the relative wage `spilloverDTC_relWage` at `(N_K/N_L, K/L)`. -/
theorem laborAugmenting_ratio {γ ε β σ pL pK NL NK K L : ℝ} (hpL : 0 < pL) (hpK : 0 < pK)
    (hK : 0 < K) (hL : 0 < L) (hβ : β ≠ 0) (hβ1 : β ≠ 1) (hNL : 0 < NL)
    (hp : pK / pL = spilloverDTC_relPrice γ ε β σ (NK / NL) (K / L)) :
    laborAugmenting_factorPrice β pK NK K / laborAugmenting_factorPrice β pL NL L =
      spilloverDTC_relWage γ ε β σ (NK / NL) (K / L) := by
  rw [laborAugmenting_factorPrice_eq hpK hK hβ, laborAugmenting_factorPrice_eq hpL hL hβ]
  unfold spilloverDTC_relWage
  rw [← hp, Real.div_rpow hpK.le hpL.le]
  have : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ1)
  have h1 : 0 < pL ^ (1 / β) := by positivity
  field_simp

end LaborAugmentingStatics

section LaborAugmentingBias

/-- Acemoglu, Proposition 15.12, MS p. 592: with `H = K`, `0 < σ < 1` and `δ ≤ 1`, if `K/L` is
strictly increasing over time then so is the BGP ratio `N_L/N_K = 1/N*` of (15.27)/(15.37)
(`δ = 0` gives (15.27)): technological change is labour-augmenting. -/
theorem proposition_15_12 {η γ ε σ δ : ℝ} {k : ℝ → ℝ} (hη : 0 < η) (hγ : 0 < γ) (hσ : 0 < σ)
    (hσ1 : σ < 1) (hδ : δ ≤ 1) (hk : ∀ t, 0 < k t) (hmono : StrictMono k) :
    StrictMono (fun t => 1 / spilloverDTC_Nstar η γ ε σ δ (k t)) := by
  intro a b hab
  have hds : δ * σ < 1 := by
    rcases le_or_gt 0 δ with h0 | h0
    · nlinarith
    · nlinarith
  have he : (σ - 1) / (1 - δ * σ) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hlt : spilloverDTC_Nstar η γ ε σ δ (k b) < spilloverDTC_Nstar η γ ε σ δ (k a) := by
    unfold spilloverDTC_Nstar
    have := Real.rpow_lt_rpow_of_neg (hk a) (hmono hab) he
    have hA : 0 < η ^ (σ / (1 - δ * σ)) * γ ^ (ε / (1 - δ * σ)) := by positivity
    exact mul_lt_mul_of_pos_left this hA
  exact one_div_lt_one_div_of_lt (spilloverDTC_Nstar_pos hη hγ (hk b)) hlt

/-- `p(N*(k), k) = γ^{εβ/σ} C k^{−β(1−δ)/(1−δσ)}`, in logarithms. -/
theorem laborAugmenting_log_price {η γ ε β σ δ k : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hk : 0 < k)
    (hσ : σ ≠ 0) (hds : δ * σ ≠ 1) :
    Real.log (spilloverDTC_relPrice γ ε β σ (spilloverDTC_Nstar η γ ε σ δ k) k) =
      ε * β / σ * Real.log γ - β / σ * (σ / (1 - δ * σ) * Real.log η +
        ε / (1 - δ * σ) * Real.log γ) - β * (1 - δ) / (1 - δ * σ) * Real.log k := by
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hds'' : 1 - σ * δ ≠ 0 := by rw [mul_comm]; exact hds'
  unfold spilloverDTC_relPrice spilloverDTC_Nstar
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- Acemoglu, Proposition 15.13, MS p. 592 (Exercise 15.22(1)): **no BGP with `δ < 1`**. Suppose
`0 < β`, `δ < 1`, `δσ ≠ 1`, technology market clearing (15.36) holds at every date (so `N_K/N_L`
is given by (15.37)), and `K/L = k₀e^{s_K t}` with `s_K > 0` (15.46). Then the relative price
`p_K/p_L` of (15.18) is not constant, so the path is not a BGP. -/
theorem proposition_15_13 {η γ ε β σ δ k0 sK : ℝ} {N : ℝ → ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hk0 : 0 < k0) (hsK : 0 < sK) (hβ : 0 < β) (hσ : σ ≠ 0) (hδ : δ < 1) (hds : δ * σ ≠ 1)
    (hN : ∀ t, 0 < N t)
    (hclear : ∀ t, spilloverDTC_clearing η γ ε β σ δ (N t) (k0 * Real.exp (sK * t)) = 1) :
    ¬ ∀ t, spilloverDTC_relPrice γ ε β σ (N t) (k0 * Real.exp (sK * t)) =
      spilloverDTC_relPrice γ ε β σ (N 0) (k0 * Real.exp (sK * 0)) := by
  intro hconst
  have hNt : ∀ t, N t = spilloverDTC_Nstar η γ ε σ δ (k0 * Real.exp (sK * t)) := fun t =>
    (equation_15_37 hη hγ (hN t) (by positivity) hβ.ne' hσ hds).1 (hclear t)
  have h1 := hconst 1
  rw [hNt 1, hNt 0] at h1
  have h2 := congrArg Real.log h1
  rw [laborAugmenting_log_price hη hγ (by positivity) hσ hds,
    laborAugmenting_log_price hη hγ (by positivity) hσ hds] at h2
  have hds' : 1 - δ * σ ≠ 0 := sub_ne_zero.2 (Ne.symm hds)
  have hc : β * (1 - δ) / (1 - δ * σ) ≠ 0 :=
    div_ne_zero (mul_ne_zero hβ.ne' (by linarith)) hds'
  have h3 : Real.log (k0 * Real.exp (sK * 1)) = Real.log (k0 * Real.exp (sK * 0)) := by
    have := mul_left_cancel₀ hc (by linarith : β * (1 - δ) / (1 - δ * σ) *
      Real.log (k0 * Real.exp (sK * 1)) = β * (1 - δ) / (1 - δ * σ) *
      Real.log (k0 * Real.exp (sK * 0)))
    exact this
  rw [Real.log_mul hk0.ne' (Real.exp_pos _).ne', Real.log_mul hk0.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at h3
  linarith

/-- Acemoglu, Exercise 15.22(1), MS p. 607: prove Proposition 15.13 (see `proposition_15_13`). -/
theorem exercise_15_22_1 {η γ ε β σ δ k0 sK : ℝ} {N : ℝ → ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hk0 : 0 < k0) (hsK : 0 < sK) (hβ : 0 < β) (hσ : σ ≠ 0) (hδ : δ < 1) (hds : δ * σ ≠ 1)
    (hN : ∀ t, 0 < N t)
    (hclear : ∀ t, spilloverDTC_clearing η γ ε β σ δ (N t) (k0 * Real.exp (sK * t)) = 1) :
    ¬ ∀ t, spilloverDTC_relPrice γ ε β σ (N t) (k0 * Real.exp (sK * t)) =
      spilloverDTC_relPrice γ ε β σ (N 0) (k0 * Real.exp (sK * 0)) :=
  proposition_15_13 hη hγ hk0 hsK hβ hσ hδ hds hN hclear

end LaborAugmentingBias

section LaborAugmentingShares

/-- Acemoglu, (15.47), MS p. 593 (Exercise 15.23): with `δ = 1`, BGP technology market clearing
`η_L N_L π_L = η_K N_K π_K` gives `rK/(w_L L) = η_L/η_K = η⁻¹`, where `r` and `w_L` are the
value marginal products of capital and labour. -/
theorem equation_15_47 {β ηL ηK pL pK NL NK K L : ℝ} (hpL : 0 < pL) (hpK : 0 < pK)
    (hK : 0 < K) (hL : 0 < L) (hNL : 0 < NL) (hηK : 0 < ηK) (hβ : 0 < β) (hβ1 : β < 1)
    (hTMC : ηL * (NL * laborAugmenting_profit β pL L) =
      ηK * (NK * laborAugmenting_profit β pK K)) :
    laborAugmenting_factorPrice β pK NK K * K / (laborAugmenting_factorPrice β pL NL L * L) =
      ηL / ηK := by
  rw [laborAugmenting_profit_share hpL hL hβ.ne' hβ1.ne,
    laborAugmenting_profit_share hpK hK hβ.ne' hβ1.ne] at hTMC
  have hw : 0 < laborAugmenting_factorPrice β pL NL L := by
    rw [laborAugmenting_factorPrice_eq hpL hL hβ.ne']
    have : 0 < 1 - β := by linarith
    positivity
  have h1 : 0 < 1 - β := by linarith
  rw [div_eq_div_iff (by positivity) hηK.ne']
  nlinarith

/-- Acemoglu, Exercise 15.23, MS p. 607: derive (15.47) (see `equation_15_47`). -/
theorem exercise_15_23 {β ηL ηK pL pK NL NK K L : ℝ} (hpL : 0 < pL) (hpK : 0 < pK)
    (hK : 0 < K) (hL : 0 < L) (hNL : 0 < NL) (hηK : 0 < ηK) (hβ : 0 < β) (hβ1 : β < 1)
    (hTMC : ηL * (NL * laborAugmenting_profit β pL L) =
      ηK * (NK * laborAugmenting_profit β pK K)) :
    laborAugmenting_factorPrice β pK NK K * K / (laborAugmenting_factorPrice β pL NL L * L) =
      ηL / ηK :=
  equation_15_47 hpL hpK hK hL hNL hηK hβ hβ1 hTMC

/-- Acemoglu, §15.6, MS p. 593: the value of a stream of profits `π₀e^{gs}` discounted at the
constant rate `r > g` is `π₀/(r − g)`. Capital-sector profits `β p_K^{1/β} K` grow with `K`, so
`V_K = π_K/(r − s_K)`, not `π_K/r`. -/
theorem laborAugmenting_value_growing {r g π0 : ℝ} (hrg : g < r) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-r * s) * (π0 * Real.exp (g * s)) = π0 / (r - g) := by
  have hfun : (fun s => Real.exp (-r * s) * (π0 * Real.exp (g * s))) =
      fun s => π0 * Real.exp ((g - r) * s) := by
    funext s; rw [mul_left_comm, ← Real.exp_add]; ring_nf
  rw [hfun, integral_const_mul, integral_exp_mul_Ioi (by linarith : g - r < 0) 0, mul_zero,
    Real.exp_zero]
  have h1 : g - r ≠ 0 := by linarith
  have h2 : r - g ≠ 0 := by linarith
  field_simp
  ring

/-- Acemoglu, (15.47), MS p. 593, **exact version**: with `V_L = π_L/r` (constant labour-sector
profits) and `V_K = π_K/(r − s_K)` (capital-sector profits growing at `s_K < r`), technology
market clearing `η_L N_L V_L = η_K N_K V_K` gives `rK/(w_L L) = η⁻¹ (r − s_K)/r`: the capital
share is constant, though not equal to `η⁻¹` as printed. -/
theorem equation_15_47_exact {β ηL ηK pL pK NL NK K L r sK : ℝ} (hpL : 0 < pL) (hpK : 0 < pK)
    (hK : 0 < K) (hL : 0 < L) (hNL : 0 < NL) (hηK : 0 < ηK) (hβ : 0 < β) (hβ1 : β < 1)
    (hr : 0 < r) (hsK : sK < r)
    (hTMC : ηL * (NL * (laborAugmenting_profit β pL L / r)) =
      ηK * (NK * (laborAugmenting_profit β pK K / (r - sK)))) :
    laborAugmenting_factorPrice β pK NK K * K / (laborAugmenting_factorPrice β pL NL L * L) =
      ηL / ηK * ((r - sK) / r) := by
  have hrs : 0 < r - sK := by linarith
  have hTMC' : ηL * (r - sK) / r * (NL * laborAugmenting_profit β pL L) =
      ηK * (NK * laborAugmenting_profit β pK K) := by
    field_simp at hTMC ⊢; linarith
  rw [laborAugmenting_profit_share hpL hL hβ.ne' hβ1.ne,
    laborAugmenting_profit_share hpK hK hβ.ne' hβ1.ne] at hTMC'
  have hw : 0 < laborAugmenting_factorPrice β pL NL L := by
    rw [laborAugmenting_factorPrice_eq hpL hL hβ.ne']
    have : 0 < 1 - β := by linarith
    positivity
  have h1 : 0 < 1 - β := by linarith
  rw [div_eq_iff (by positivity)]
  field_simp
  field_simp at hTMC'
  nlinarith

/-- Acemoglu, §15.6, MS p. 593: the capital share
`rK/(w_L L) = ω(N_K/N_L, K/L)·K/L = γ^{ε/σ}(N_K K/(N_L L))^{(σ−1)/σ}`. -/
theorem laborAugmenting_capShare_eq {γ ε β σ N k : ℝ} (hγ : 0 < γ) (hN : 0 < N) (hk : 0 < k)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) :
    spilloverDTC_relWage γ ε β σ N k * k = γ ^ (ε / σ) * (N * k) ^ ((σ - 1) / σ) := by
  rw [spilloverDTC_relWage_eq hγ hN hk hβ hσ]
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
  field_simp
  ring

/-- A constant capital share with `σ ≠ 1` forces `N_K K/(N_L L)` to be constant. -/
theorem laborAugmenting_m_const {γ ε β σ c : ℝ} {N k : ℝ → ℝ} (hγ : 0 < γ)
    (hN : ∀ t, 0 < N t) (hk : ∀ t, 0 < k t) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hc : ∀ t, spilloverDTC_relWage γ ε β σ (N t) (k t) * k t = c) (t : ℝ) :
    N t * k t = N 0 * k 0 := by
  have h := (hc t).trans (hc 0).symm
  rw [laborAugmenting_capShare_eq hγ (hN t) (hk t) hβ hσ,
    laborAugmenting_capShare_eq hγ (hN 0) (hk 0) hβ hσ] at h
  have hg : 0 < γ ^ (ε / σ) := by positivity
  have h2 := mul_left_cancel₀ hg.ne' h
  have hpos1 : 0 < N t * k t := mul_pos (hN t) (hk t)
  have hpos0 : 0 < N 0 * k 0 := mul_pos (hN 0) (hk 0)
  have he : (σ - 1) / σ ≠ 0 := div_ne_zero (sub_ne_zero.2 hσ1) hσ
  refine Real.log_injOn_pos (Set.mem_Ioi.2 hpos1) (Set.mem_Ioi.2 hpos0) ?_
  have h3 := congrArg Real.log h2
  rw [Real.log_rpow hpos1, Real.log_rpow hpos0] at h3
  exact mul_left_cancel₀ he h3

/-- Acemoglu, (15.48), MS p. 593: if the capital share `rK/(w_L L)` is constant (as (15.47)
implies), `σ ≠ 1`, labour is constant and `K̇ = s_K K` (15.46), then
`Ṅ_L/N_L − Ṅ_K/N_K = s_K`. -/
theorem equation_15_48 {γ ε β σ c sK L : ℝ} {NK NL K dNK dNL : ℝ → ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hNK : ∀ t, 0 < NK t) (hNL : ∀ t, 0 < NL t) (hKp : ∀ t, 0 < K t) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hσ1 : σ ≠ 1) (hK : ∀ t, HasDerivAt K (sK * K t) t)
    (hdNK : ∀ t, HasDerivAt NK (dNK t) t) (hdNL : ∀ t, HasDerivAt NL (dNL t) t)
    (hc : ∀ t, spilloverDTC_relWage γ ε β σ (NK t / NL t) (K t / L) * (K t / L) = c) (t : ℝ) :
    dNL t / NL t - dNK t / NK t = sK := by
  have hm := laborAugmenting_m_const (N := fun t => NK t / NL t) (k := fun t => K t / L) hγ
    (fun t => div_pos (hNK t) (hNL t)) (fun t => div_pos (hKp t) hL) hβ hσ hσ1 hc
  set m0 := NK 0 / NL 0 * (K 0 / L) with hm0
  have hf : (fun t => NK t * K t / NL t) = fun _ => m0 * L := by
    funext s
    have := hm s
    rw [← this]
    have := hNL s
    field_simp
  have hd : HasDerivAt (fun t => NK t * K t / NL t)
      (((dNK t * K t + NK t * (sK * K t)) * NL t - NK t * K t * dNL t) / NL t ^ 2) t :=
    ((hdNK t).mul (hK t)).div (hdNL t) (hNL t).ne'
  rw [hf] at hd
  have h0 := hd.unique (hasDerivAt_const t (m0 * L))
  have hNLt := hNL t
  have hNKt := hNK t
  have hKt := hKp t
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · field_simp
    have : NK t * K t * (dNL t * NK t - NL t * dNK t - sK * NK t * NL t) = 0 := by
      linear_combination (-NK t) * h0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_pos hNKt hKt).ne'
    · linarith
  · exact absurd h0 (pow_pos hNLt 2).ne'

end LaborAugmentingShares

section LaborAugmentingInterest

/-- Acemoglu, (15.49), MS p. 593, corrected: the interest rate (marginal product of capital) as
a function of `N_K` and `z = N_L L/(N_K K)`:
`r = β/(1−β) γ_K^{ε/σ} N_K [γ_L^{ε/σ} z^{(σ−1)/σ} + γ_K^{ε/σ}]^{1/(σ−1)}`. -/
noncomputable def laborAugmenting_interest (γL γK ε β σ NK z : ℝ) : ℝ :=
  β / (1 - β) * γK ^ (ε / σ) * NK *
    (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) ^ (1 / (σ - 1))

/-- The coefficient of `N_K` in `laborAugmenting_interest` is positive. -/
theorem laborAugmenting_interest_coef_pos {γL γK ε β σ z : ℝ} (hγL : 0 < γL) (hγK : 0 < γK)
    (hz : 0 < z) (hβ : 0 < β) (hβ1 : β < 1) :
    0 < β / (1 - β) * γK ^ (ε / σ) *
      (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) ^ (1 / (σ - 1)) := by
  have : 0 < 1 - β := by linarith
  positivity

theorem laborAugmenting_interest_eq_coef (γL γK ε β σ NK z : ℝ) :
    laborAugmenting_interest γL γK ε β σ NK z = β / (1 - β) * γK ^ (ε / σ) *
      (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) ^ (1 / (σ - 1)) * NK := by
  unfold laborAugmenting_interest; ring

/-- Acemoglu, (15.49), MS p. 593 (Exercise 15.24), **corrected**. Let `σ = 1 + (ε − 1)β`,
`0 < β < 1`, `ε ≠ 1`, prices normalised by (15.10) `γ_L^ε p_L^{1−ε} + γ_K^ε p_K^{1−ε} = 1`, the
relative price `p_K/p_L` given by (15.18), and `r = β/(1−β) p_K^{1/β} N_K` the value marginal
product of capital (`laborAugmenting_factorPrice_eq`). Then `r` is `laborAugmenting_interest` at
`z = N_L L/(N_K K)`. -/
theorem equation_15_49 {γL γK ε β σ pL pK NL NK K L : ℝ} (hγL : 0 < γL) (hγK : 0 < γK)
    (hpL : 0 < pL) (hpK : 0 < pK) (hNL : 0 < NL) (hNK : 0 < NK) (hK : 0 < K) (hL : 0 < L)
    (hβ : 0 < β) (hβ1 : β < 1) (hε0 : 0 ≤ ε) (hε : ε ≠ 1) (hσdef : σ = 1 + (ε - 1) * β)
    (hnorm : γL ^ ε * pL ^ (1 - ε) + γK ^ ε * pK ^ (1 - ε) = 1)
    (hp : pK / pL = spilloverDTC_relPrice (γK / γL) ε β σ (NK / NL) (K / L)) :
    β / (1 - β) * pK ^ (1 / β) * NK =
      laborAugmenting_interest γL γK ε β σ NK (NL * L / (NK * K)) := by
  have hσ1 : σ - 1 ≠ 0 := by
    rw [hσdef]; simp only [add_sub_cancel_left]
    exact mul_ne_zero (sub_ne_zero.2 hε) hβ.ne'
  have hσ : σ ≠ 0 := by rw [hσdef]; nlinarith
  obtain ⟨p, hpdef⟩ : ∃ p, p = pK / pL := ⟨_, rfl⟩
  rw [← hpdef] at hp
  have hpp : 0 < p := by rw [hpdef]; exact div_pos hpK hpL
  obtain ⟨z, hz⟩ : ∃ z, z = NL * L / (NK * K) := ⟨_, rfl⟩
  have hzp : 0 < z := by rw [hz]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = γL ^ ε * p ^ (ε - 1) + γK ^ ε := ⟨_, rfl⟩
  have hBp : 0 < B := by rw [hB]; positivity
  -- normalisation in terms of p_K and B
  have hpL' : pL ^ (1 - ε) = pK ^ (1 - ε) * p ^ (ε - 1) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    rw [hpdef]
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
    ring
  have hKB : pK ^ (1 - ε) * B = 1 := by
    have h := hnorm
    rw [hpL'] at h
    rw [hB]
    linear_combination h
  -- p_K^{1/β} = B^{1/(σ-1)}
  have hpow : pK ^ (1 / β) = B ^ (1 / (σ - 1)) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    have hl := congrArg Real.log hKB
    rw [Real.log_one, Real.log_mul (by positivity) hBp.ne', Real.log_rpow hpK] at hl
    rw [Real.log_rpow hpK, Real.log_rpow hBp]
    have h1e : (1 - ε) ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
    have hlog : Real.log pK = Real.log B / (ε - 1) := by
      have h1e' : ε - 1 ≠ 0 := sub_ne_zero.2 hε
      field_simp
      linarith
    rw [hlog, hσdef]
    have h1e' : ε - 1 ≠ 0 := sub_ne_zero.2 hε
    field_simp
    ring
  -- B = γ_K^{ε(σ-1)/σ} * Inner
  have hInner : B = γK ^ (ε * (σ - 1) / σ) *
      (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) := by
    have e1 : γL ^ ε * p ^ (ε - 1) =
        γK ^ (ε * (σ - 1) / σ) * (γL ^ (ε / σ) * z ^ ((σ - 1) / σ)) := by
      refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity))
        (Set.mem_Ioi.2 (by positivity)) ?_
      rw [hp, hz]
      unfold spilloverDTC_relPrice
      simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_div]
      rw [hσdef] at hσ ⊢
      field_simp
      ring
    have e2 : γK ^ ε = γK ^ (ε * (σ - 1) / σ) * γK ^ (ε / σ) := by
      rw [← Real.rpow_add hγK]; congr 1; field_simp; ring
    rw [hB, e1, e2]; ring
  have hfin : B ^ (1 / (σ - 1)) = γK ^ (ε / σ) *
      (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) ^ (1 / (σ - 1)) := by
    rw [hInner, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hγK.le]
    congr 2
    field_simp
  unfold laborAugmenting_interest
  rw [hpow, hfin, ← hz]
  ring

/-- Acemoglu, Exercise 15.24, MS p. 607: derive (15.49) (see `equation_15_49`). -/
theorem exercise_15_24 {γL γK ε β σ pL pK NL NK K L : ℝ} (hγL : 0 < γL) (hγK : 0 < γK)
    (hpL : 0 < pL) (hpK : 0 < pK) (hNL : 0 < NL) (hNK : 0 < NK) (hK : 0 < K) (hL : 0 < L)
    (hβ : 0 < β) (hβ1 : β < 1) (hε0 : 0 ≤ ε) (hε : ε ≠ 1) (hσdef : σ = 1 + (ε - 1) * β)
    (hnorm : γL ^ ε * pL ^ (1 - ε) + γK ^ ε * pK ^ (1 - ε) = 1)
    (hp : pK / pL = spilloverDTC_relPrice (γK / γL) ε β σ (NK / NL) (K / L)) :
    laborAugmenting_factorPrice β pK NK K =
      laborAugmenting_interest γL γK ε β σ NK (NL * L / (NK * K)) := by
  rw [laborAugmenting_factorPrice_eq hpK hK hβ.ne']
  exact equation_15_49 hγL hγK hpL hpK hNL hNK hK hL hβ hβ1 hε0 hε hσdef hnorm hp

/-- Acemoglu, (15.49), MS p. 593, **printed formula false**. The book prints
`r = βγ_K N_K[γ_L z^{(σ−1)/σ} + γ_L]^{1/(σ−1)}`. At `γ_L = γ_K = 1`, `N_L = N_K = K = L = 1`,
`β = 1/2`, `ε = 3` (`σ = 2`) the equilibrium has `p_K = p_L = √2` and `r = 2`, while the printed
formula gives `1`. (Besides the repeated `γ_L`, the printed formula lacks the factor `1/(1−β)`
and the exponents `ε/σ` on the `γ`'s.) -/
theorem equation_15_49_printed_false :
    ¬ ∀ γL γK ε β σ pL pK NL NK K L : ℝ, 0 < γL → 0 < γK → 0 < pL → 0 < pK → 0 < NL →
      0 < NK → 0 < K → 0 < L → 0 < β → β < 1 → 0 ≤ ε → ε ≠ 1 → σ = 1 + (ε - 1) * β →
      γL ^ ε * pL ^ (1 - ε) + γK ^ ε * pK ^ (1 - ε) = 1 →
      pK / pL = spilloverDTC_relPrice (γK / γL) ε β σ (NK / NL) (K / L) →
      laborAugmenting_factorPrice β pK NK K =
        β * γK * NK * (γL * (NL * L / (NK * K)) ^ ((σ - 1) / σ) + γL) ^ (1 / (σ - 1)) := by
  intro H
  have hs : (0 : ℝ) < √2 := by positivity
  have hsq : (√2 : ℝ) ^ (2 : ℝ) = 2 := by
    rw [Real.rpow_two, Real.sq_sqrt (by norm_num)]
  have hm2 : (√2 : ℝ) ^ (-2 : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg hs.le, hsq]; norm_num
  have h := H 1 1 3 (1 / 2) 2 √2 √2 1 1 1 1 one_pos one_pos hs hs one_pos one_pos one_pos
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hm2])
    (by unfold spilloverDTC_relPrice; norm_num)
  rw [laborAugmenting_factorPrice_eq hs one_pos (by norm_num)] at h
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, hsq] at h
  norm_num at h

end LaborAugmentingInterest

section LaborAugmentingCGP

/-- Acemoglu, §15.6, MS p. 593: a **constant growth path** of the capital model with extreme
state dependence (`δ = 1`): positive stocks, `K̇ = s_K K` (15.46), the innovation possibilities
frontier `Ṅ_K = η_K N_K S_K`, `Ṅ_L = η_L N_L S_L` (15.32 at `δ = 1`), all `S` scientists employed
(their wage is positive), a constant capital share `rK/(w_L L)` (what technology market
clearing (15.47) delivers) and a constant interest rate (15.49) (needed by (15.22) for constant
consumption growth). -/
def laborAugmenting_IsCGP (γL γK ε β σ ηL ηK S sK L : ℝ) (NK NL K SK SL : ℝ → ℝ) : Prop :=
  (∀ t, 0 < NK t ∧ 0 < NL t ∧ 0 < K t) ∧ (∀ t, HasDerivAt K (sK * K t) t) ∧
    (∀ t, HasDerivAt NK (ηK * NK t * SK t) t) ∧ (∀ t, HasDerivAt NL (ηL * NL t * SL t) t) ∧
    (∀ t, 0 ≤ SK t ∧ 0 ≤ SL t ∧ SK t + SL t = S) ∧
    (∃ c, ∀ t, spilloverDTC_relWage (γK / γL) ε β σ (NK t / NL t) (K t / L) * (K t / L) = c) ∧
    (∃ r0, ∀ t, laborAugmenting_interest γL γK ε β σ (NK t) (NL t * L / (NK t * K t)) = r0)

/-- Acemoglu, Proposition 15.14, MS p. 593, **necessary conditions**: on any constant growth
path (`σ ≠ 1`, `0 < β < 1`, `η_K > 0`), `N_K` is constant, no scientist works on
capital-augmenting machines, all work on labour-augmenting ones, `N_L` grows at `s_K` (purely
labour-augmenting technological change), and therefore `s_K = η_L S`. -/
theorem proposition_15_14_necessary {γL γK ε β σ ηL ηK S sK L : ℝ} {NK NL K SK SL : ℝ → ℝ}
    (hγL : 0 < γL) (hγK : 0 < γK) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β < 1) (hσ : σ ≠ 0)
    (hσ1 : σ ≠ 1) (hηK : 0 < ηK)
    (hcgp : laborAugmenting_IsCGP γL γK ε β σ ηL ηK S sK L NK NL K SK SL) :
    (∀ t, NK t = NK 0) ∧ (∀ t, SK t = 0) ∧ (∀ t, SL t = S) ∧ (∀ t, ηL * SL t = sK) ∧
      sK = ηL * S := by
  obtain ⟨hpos, hK, hNK, hNL, hS, ⟨c, hc⟩, ⟨r0, hr⟩⟩ := hcgp
  have hm := laborAugmenting_m_const (N := fun t => NK t / NL t) (k := fun t => K t / L)
    (div_pos hγK hγL) (fun t => div_pos (hpos t).1 (hpos t).2.1)
    (fun t => div_pos (hpos t).2.2 hL) hβ.ne' hσ hσ1 hc
  -- `z = N_L L/(N_K K)` is constant
  have hz : ∀ t, NL t * L / (NK t * K t) = NL 0 * L / (NK 0 * K 0) := by
    intro t
    have h := hm t
    obtain ⟨a1, a2, a3⟩ := hpos t
    obtain ⟨b1, b2, b3⟩ := hpos 0
    field_simp at h ⊢
    linarith
  have hNKc : ∀ t, NK t = NK 0 := by
    intro t
    have h := (hr t).trans (hr 0).symm
    rw [hz t, laborAugmenting_interest_eq_coef, laborAugmenting_interest_eq_coef] at h
    have hcoef := laborAugmenting_interest_coef_pos (ε := ε) (σ := σ) hγL hγK
      (by obtain ⟨b1, b2, b3⟩ := hpos 0; positivity : 0 < NL 0 * L / (NK 0 * K 0)) hβ hβ1
    exact mul_left_cancel₀ hcoef.ne' h
  have hSK : ∀ t, SK t = 0 := by
    intro t
    have hfun : NK = fun _ => NK 0 := funext hNKc
    have h := (hNK t).unique (by rw [hfun]; exact hasDerivAt_const t (NK 0))
    have hNKt := (hpos t).1
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 (mul_pos hηK hNKt).ne'
    · exact h1
  have hSL : ∀ t, SL t = S := fun t => by linarith [(hS t).2.2, hSK t]
  have h48 := equation_15_48 (div_pos hγK hγL) hL (fun t => (hpos t).1) (fun t => (hpos t).2.1)
    (fun t => (hpos t).2.2) hβ.ne' hσ hσ1 hK hNK hNL hc
  have hgrow : ∀ t, ηL * SL t = sK := by
    intro t
    have h := h48 t
    rw [hSK t] at h
    have := (hpos t).1
    have := (hpos t).2.1
    field_simp at h
    linarith
  refine ⟨hNKc, hSK, hSL, hgrow, ?_⟩
  rw [← hSL 0]; exact (hgrow 0).symm

/-- Acemoglu, Proposition 15.14, MS p. 593, **existence (corrected)**: if `s_K = η_L S`, then for
any `N_K⁰, N_L⁰, K⁰ > 0` the path `N_K ≡ N_K⁰`, `N_L = N_L⁰e^{s_K t}`, `K = K⁰e^{s_K t}`,
`S_K = 0`, `S_L = S` is a constant growth path: only labour-augmenting technological change, a
constant interest rate and a constant capital share. -/
theorem proposition_15_14 {γL γK ε β σ ηL ηK S sK L NK0 NL0 K0 : ℝ} (hγL : 0 < γL)
    (hγK : 0 < γK) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hL : 0 < L) (hNK0 : 0 < NK0) (hNL0 : 0 < NL0)
    (hK0 : 0 < K0) (hS : 0 ≤ S) (hsK : sK = ηL * S) :
    laborAugmenting_IsCGP γL γK ε β σ ηL ηK S sK L (fun _ => NK0)
      (fun t => NL0 * Real.exp (sK * t)) (fun t => K0 * Real.exp (sK * t)) (fun _ => 0)
      (fun _ => S) := by
  have hz : ∀ t, NL0 * Real.exp (sK * t) * L / (NK0 * (K0 * Real.exp (sK * t))) =
      NL0 * L / (NK0 * K0) := by
    intro t; have := Real.exp_pos (sK * t); field_simp
  have hr : ∀ t, NK0 / (NL0 * Real.exp (sK * t)) * (K0 * Real.exp (sK * t) / L) =
      NK0 / NL0 * (K0 / L) := by
    intro t; have := Real.exp_pos (sK * t); field_simp
  refine ⟨fun t => ⟨hNK0, by positivity, by positivity⟩, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ⟨le_rfl, hS, by ring⟩,
    ⟨(γK / γL) ^ (ε / σ) * (NK0 / NL0 * (K0 / L)) ^ ((σ - 1) / σ), fun t => ?_⟩,
    ⟨laborAugmenting_interest γL γK ε β σ NK0 (NL0 * L / (NK0 * K0)), fun t => ?_⟩⟩
  · convert semiEndogDTC_hasDerivAt_exp K0 sK t using 1
  · simpa using hasDerivAt_const t NK0
  · convert semiEndogDTC_hasDerivAt_exp NL0 sK t using 1
    rw [hsK]; ring
  · rw [laborAugmenting_capShare_eq (div_pos hγK hγL) (div_pos hNK0 (by positivity))
      (div_pos (by positivity) hL) hβ hσ, hr t]
  · rw [hz t]

/-- Acemoglu, Proposition 15.14, MS p. 593: the interest rate on the constant growth path can be
given any positive value `r*` (for instance `ρ + θ s_K`, as the Euler equation (15.22) requires)
by the choice of the constant `N_K`. -/
theorem laborAugmenting_interest_solve {γL γK ε β σ z r : ℝ} (hγL : 0 < γL) (hγK : 0 < γK)
    (hz : 0 < z) (hβ : 0 < β) (hβ1 : β < 1) (hr : 0 < r) :
    ∃ NK0, 0 < NK0 ∧ laborAugmenting_interest γL γK ε β σ NK0 z = r := by
  have hc := laborAugmenting_interest_coef_pos (ε := ε) (σ := σ) hγL hγK hz hβ hβ1
  refine ⟨r / (β / (1 - β) * γK ^ (ε / σ) *
    (γL ^ (ε / σ) * z ^ ((σ - 1) / σ) + γK ^ (ε / σ)) ^ (1 / (σ - 1))), div_pos hr hc, ?_⟩
  rw [laborAugmenting_interest_eq_coef]
  have h1 : (1 - β) ≠ 0 := (by linarith : (0 : ℝ) < 1 - β).ne'
  field_simp

/-- Acemoglu, Proposition 15.14, MS p. 593, **printed claim false**: the book asserts a constant
growth path for every exogenous `s_K > 0`. With `s_K ≠ η_L S` none exists (instance
`s_K = 2`, `η_L = S = 1`, `σ = 2`, `β = 1/2`). -/
theorem proposition_15_14_printed_false :
    ¬ ∀ γL γK ε β σ ηL ηK S sK L : ℝ, 0 < γL → 0 < γK → 0 < L → 0 < β → β < 1 → σ ≠ 0 →
      σ ≠ 1 → 0 < ηL → 0 < ηK → 0 < S → 0 < sK →
      ∃ NK NL K SK SL : ℝ → ℝ, laborAugmenting_IsCGP γL γK ε β σ ηL ηK S sK L NK NL K SK SL := by
  intro H
  obtain ⟨NK, NL, K, SK, SL, hcgp⟩ := H 1 1 3 (1 / 2) 2 1 1 1 2 1 one_pos one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos one_pos one_pos
    (by norm_num)
  have := (proposition_15_14_necessary one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos hcgp).2.2.2.2
  norm_num at this

/-- Acemoglu, Exercise 15.25, MS p. 607: **uniqueness**. (i) Two constant growth paths with the
same initial stocks coincide: `N_K` is constant and `N_L`, `K` grow at `s_K` from their initial
values. (ii) The capital share pins down `z = N_L L/(N_K K)` (`σ ≠ 1`) and, given `z`, the
interest rate pins down `N_K`. -/
theorem exercise_15_25 {γL γK ε β σ ηL ηK S sK L : ℝ} {NK NL K SK SL : ℝ → ℝ}
    (hγL : 0 < γL) (hγK : 0 < γK) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β < 1) (hσ : σ ≠ 0)
    (hσ1 : σ ≠ 1) (hηK : 0 < ηK)
    (hcgp : laborAugmenting_IsCGP γL γK ε β σ ηL ηK S sK L NK NL K SK SL) :
    (∀ t, NK t = NK 0 ∧ NL t = NL 0 * Real.exp (sK * t) ∧ K t = K 0 * Real.exp (sK * t)) ∧
      (∀ m1 m2, 0 < m1 → 0 < m2 → (γK / γL) ^ (ε / σ) * m1 ^ ((σ - 1) / σ) =
        (γK / γL) ^ (ε / σ) * m2 ^ ((σ - 1) / σ) → m1 = m2) ∧
      (∀ z N1 N2, 0 < z → laborAugmenting_interest γL γK ε β σ N1 z =
        laborAugmenting_interest γL γK ε β σ N2 z → N1 = N2) := by
  have hnec := proposition_15_14_necessary hγL hγK hL hβ hβ1 hσ hσ1 hηK hcgp
  obtain ⟨hpos, hK, -, hNL, -, -, -⟩ := hcgp
  -- an ODE `ẋ = s x` has the solution `x(0)e^{st}`
  have hexpsol : ∀ (x : ℝ → ℝ), (∀ t, HasDerivAt x (sK * x t) t) →
      ∀ t, x t = x 0 * Real.exp (sK * t) := by
    intro x hx t
    have hM : ∀ t, HasDerivAt (fun t => x t * Real.exp (-sK * t)) 0 t := by
      intro t
      convert (hx t).mul (semiEndogDTC_hasDerivAt_exp_lin (-sK) t) using 1
      ring
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hM t).differentiableAt) (fun t => (hM t).deriv) t 0
    simp only [mul_zero, Real.exp_zero, mul_one] at hconst
    calc x t = x t * Real.exp (-sK * t) * Real.exp (sK * t) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ = _ := by rw [hconst]
  refine ⟨fun t => ⟨hnec.1 t, hexpsol NL (fun t => ?_) t, hexpsol K hK t⟩, ?_, ?_⟩
  · convert hNL t using 1
    rw [← hnec.2.2.2.1 t]; ring
  · intro m1 m2 h1 h2 heq
    have hg : 0 < (γK / γL) ^ (ε / σ) := by positivity
    have h := mul_left_cancel₀ hg.ne' heq
    have he : (σ - 1) / σ ≠ 0 := div_ne_zero (sub_ne_zero.2 hσ1) hσ
    refine Real.log_injOn_pos (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) ?_
    have h3 := congrArg Real.log h
    rw [Real.log_rpow h1, Real.log_rpow h2] at h3
    exact mul_left_cancel₀ he h3
  · intro z N1 N2 hz heq
    rw [laborAugmenting_interest_eq_coef, laborAugmenting_interest_eq_coef] at heq
    exact mul_left_cancel₀ (laborAugmenting_interest_coef_pos hγL hγK hz hβ hβ1).ne' heq

/-- The constant growth path of `proposition_15_14` as EG's `BalancedGrowthData`: start `0`,
output `F(N_K⁰K⁰, N_L⁰L)`, investment `s_K K⁰`, consumption the rest, everything except labour
growing at `s_K`, no depreciation. -/
noncomputable def laborAugmenting_cgpData (F : ℝ → ℝ → ℝ) (NK0 NL0 K0 L sK : ℝ) :
    UzawaModern.Uzawa.BalancedGrowthData :=
  ⟨0, F (NK0 * K0) (NL0 * L), F (NK0 * K0) (NL0 * L) - sK * K0, sK * K0, K0, L, sK, sK, sK, sK,
    0, 0⟩

/-- Acemoglu, Proposition 15.14 and MS p. 594, **link to Uzawa's theorem**: on the constant
growth path, output `Y(t) = F(N_K K(t), N_L(t) L)` (`F` with constant returns) with
`N_K ≡ N_K⁰`, `N_L = N_L⁰e^{s_K t}`, `K = K⁰e^{s_K t}`, investment `s_K K`, consumption
`Y − s_K K ≥ 0`, fits EG's `BalancedGrowthData` (`laborAugmenting_cgpData`); Uzawa's
labour-augmenting representation
(`UzawaModern.Uzawa.BalancedGrowthData.labor_augmenting_representation`) then writes output with
the date-0 technology and labour-augmenting index `A(t) = e^{s_K t} = N_L(t)/N_L⁰`. -/
theorem proposition_15_14_uzawa {F : ℝ → ℝ → ℝ}
    (hF : ∀ a x y, 0 < x → 0 < y → 0 < a → F (a * x) (a * y) = a * F x y)
    {NK0 NL0 K0 L sK : ℝ} (hNK0 : 0 < NK0) (hNL0 : 0 < NL0) (hK0 : 0 < K0) (hL : 0 < L)
    (hsK : 0 < sK) (hC : sK * K0 ≤ F (NK0 * K0) (NL0 * L)) (t : ℝ) (ht : 0 ≤ t) :
    (laborAugmenting_cgpData F NK0 NL0 K0 L sK).technology t =
        NL0 * Real.exp (sK * t) / NL0 ∧
      (laborAugmenting_cgpData F NK0 NL0 K0 L sK).output t =
        F (NK0 * (laborAugmenting_cgpData F NK0 NL0 K0 L sK).capital t)
          (NL0 * ((laborAugmenting_cgpData F NK0 NL0 K0 L sK).technology t *
            (laborAugmenting_cgpData F NK0 NL0 K0 L sK).labor t)) := by
  set p := laborAugmenting_cgpData F NK0 NL0 K0 L sK with hp
  have htech : p.technology t = Real.exp (sK * t) := by
    simp [p, laborAugmenting_cgpData, UzawaModern.Uzawa.BalancedGrowthData.technology]
  refine ⟨by rw [htech]; field_simp, ?_⟩
  have key := p.labor_augmenting_representation (F := fun K X s =>
      F (NK0 * K) (NL0 * Real.exp (sK * s) * X)) hK0 hL
    (show 0 ≤ F (NK0 * K0) (NL0 * L) - sK * K0 by linarith)
    (show 0 < sK * K0 by positivity) (fun s _ => ?_) (fun s _ => ?_)
    (fun s _ => ?_) (fun K X a hK hX ha => ?_) t ht
  · rw [key]
    simp [p, laborAugmenting_cgpData]
  · simp [p, laborAugmenting_cgpData, UzawaModern.Uzawa.BalancedGrowthData.output,
      UzawaModern.Uzawa.BalancedGrowthData.consumption,
      UzawaModern.Uzawa.BalancedGrowthData.investment, UzawaModern.Uzawa.trajectory]
    ring
  · have h := UzawaModern.Uzawa.hasDerivAt_trajectory K0 sK 0 s
    have e : p.investment s - p.depreciation * p.capital s =
        sK * UzawaModern.Uzawa.trajectory K0 sK 0 s := by
      rw [hp]
      simp only [laborAugmenting_cgpData, UzawaModern.Uzawa.BalancedGrowthData.investment,
        UzawaModern.Uzawa.BalancedGrowthData.capital, UzawaModern.Uzawa.trajectory]
      ring
    rw [e]
    exact h
  · simp only [p, laborAugmenting_cgpData, UzawaModern.Uzawa.BalancedGrowthData.output,
      UzawaModern.Uzawa.BalancedGrowthData.capital, UzawaModern.Uzawa.BalancedGrowthData.labor,
      UzawaModern.Uzawa.trajectory, sub_zero, zero_mul, Real.exp_zero, mul_one]
    rw [show NK0 * (K0 * Real.exp (sK * s)) = Real.exp (sK * s) * (NK0 * K0) by ring,
      show NL0 * Real.exp (sK * s) * L = Real.exp (sK * s) * (NL0 * L) by ring,
      hF _ _ _ (by positivity) (by positivity) (Real.exp_pos _)]
    ring
  · simp only [p, laborAugmenting_cgpData, mul_zero, Real.exp_zero, mul_one]
    rw [show NK0 * (a * K) = a * (NK0 * K) by ring, show NL0 * (a * X) = a * (NL0 * X) by ring]
    exact hF _ _ _ (by positivity) (by positivity) ha

/-- Non-vacuity of `proposition_15_14_uzawa`: the linear (constant-returns) technology
`F(x, y) = x + y` with `N_K⁰ = N_L⁰ = K⁰ = L = 1`, `s_K = 1/2` satisfies its hypotheses. -/
theorem proposition_15_14_uzawa_instance :
    (∀ a x y : ℝ, 0 < x → 0 < y → 0 < a → (a * x) + (a * y) = a * (x + y)) ∧
      (1 / 2 : ℝ) * 1 ≤ (1 * 1) + (1 * 1) :=
  ⟨fun a x y _ _ _ => by ring, by norm_num⟩

end LaborAugmentingCGP

end Acemoglu.DirectedTechnicalChange
