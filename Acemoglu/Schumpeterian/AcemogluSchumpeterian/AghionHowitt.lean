/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AKMMGrowth.QualityLadders
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The one-sector Aghion–Howitt model (Acemoglu, §14.2.1)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 14, §14.2.1 (MS pp. 517–520), with
Exercises 14.13(1), 14.15 and 14.16. One final good `Y = (1−β)⁻¹x^{1−β}(qL_E)^β` (14.25), one
machine line of quality `q`, machines at marginal cost `ψ = 1 − β`, risk-neutral households
(`r = ρ`), labour `L_E + L_R = L`, and research labour innovating at the Poisson rate `ηL_R`
(new quality `λq`).

* Statics: the demand `x = p^{−1/β}qL_E` (`aghionHowitt_demand`); the monopoly price `1`,
  quantity `qL_E` and profit `βqL_E` (`aghionHowitt_monopoly`, from AKMM `eq_13_33`,
  `eq_13_34`); output `qL_E/(1−β)` and wage `w(q) = βq/(1−β)` (`aghionHowitt_output_wage`).
* The steady-state value `V(q) = βq(L − L_R)/(ρ + z)` (`aghionHowitt_value`, from AKMM
  `quality_value`); free entry `w(q) = ηV(λq)` holds iff `L_R = L_R*` of (14.26)
  (`equation_14_26`); `L_R* > 0` iff `λ(1−β)ηL > ρ`, and `L_R* < L`
  (`aghionHowitt_LRstar_pos_iff`, `aghionHowitt_LRstar_lt`).
* Poisson machinery (Mathlib `poissonMeasure`): `E[m^N] = e^{(m−1)r}` and `E[N] = r` for
  `N ~ Po(r)` (`aghionHowitt_poisson_pow`, `aghionHowitt_poisson_mean`).
* Expected log output grows at `ηL_R ln λ`, expected output at `(λ−1)ηL_R`, and
  `ln λ < λ − 1` (`aghionHowitt_expected_log_output`, `aghionHowitt_expected_output`,
  `exercise_14_16`).
* **Proposition 14.4, corrected.** The household's transversality condition with expected
  wealth `E[V(q_t)] = V(q_0)e^{(λ−1)zt}` holds iff `(λ−1)z < ρ` (`aghionHowitt_tvc_iff`).
  A steady state with `L_R ∈ (0, L)` satisfying free entry and the TVC exists iff
  `0 < λ(1−β)ηL − ρ < (1 + λ(1−β))ρ/(λ−1)` (`proposition_14_4`), and then it is unique and
  `L_R = L_R*`. The corrected condition implies the printed (14.27) (`equation_14_27_of_tvc`);
  the printed (14.27), with `ln λ` in place of `λ − 1`, is not sufficient
  (`proposition_14_4_printed_false`).
* **Exercise 14.15**: the waiting time to the next innovation is exponential with rate
  `ηL_R*`; its mean is `1/(ηL_R*)` and `P(no innovation in (s, s+t]) = e^{−ηL_R* t}`
  (`exercise_14_15`).
* **Exercise 14.13(1)** (static part): with `Y = (1−β)⁻¹∫qx^{1−β}L_E^β`, the monopolist on a
  line of quality `q` earns `βq^{1/β}L_E`, strictly increasing in `q`, so the value of a new
  machine is largest on the leading line; with free entry, research takes place only on
  lines of maximal quality (`exercise_14_13_profit`, `exercise_14_13_1`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory ProbabilityTheory AKMM.Growth

section AghionHowittStatics

/-- Acemoglu, §14.2.1, MS p. 518: **demand for the machine**. The marginal product of `x`
in (14.25), `x^{−β}(qL_E)^β`, equals the price `p > 0` iff `x = p^{−1/β}qL_E`; and it is the
derivative of `Y = (1−β)⁻¹x^{1−β}(qL_E)^β` in `x`. -/
theorem aghionHowitt_demand {β p q LE x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p)
    (hq : 0 < q) (hLE : 0 < LE) (hx : 0 < x) :
    HasDerivAt (fun y => 1 / (1 - β) * y ^ (1 - β) * (q * LE) ^ β)
        (x ^ (-β) * (q * LE) ^ β) x ∧
      (x ^ (-β) * (q * LE) ^ β = p ↔ x = p ^ (-(1 / β)) * (q * LE)) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hqL : 0 < q * LE := by positivity
  refine ⟨?_, ?_⟩
  · have h := ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hx.ne')).const_mul
      (1 / (1 - β))).mul_const ((q * LE) ^ β)
    convert h using 1
    rw [show 1 - β - 1 = -β by ring]
    field_simp
  · have key : x ^ (-β) * (q * LE) ^ β = (x / (q * LE)) ^ (-β) := by
      rw [Real.div_rpow hx.le hqL.le, Real.rpow_neg hx.le, Real.rpow_neg hqL.le]
      field_simp
    rw [key]
    have hxq : 0 < x / (q * LE) := by positivity
    constructor
    · intro h
      have := congrArg (fun y : ℝ => y ^ (-(1 / β))) h
      rw [← Real.rpow_mul hxq.le, show -β * -(1 / β) = 1 by field_simp, Real.rpow_one] at this
      rw [← this]; field_simp
    · intro h
      rw [h, mul_div_assoc, div_self hqL.ne', mul_one, ← Real.rpow_mul hp.le,
        show -(1 / β) * -β = 1 by field_simp, Real.rpow_one]

/-- Acemoglu, §14.2.1, MS p. 518: **the monopolist**. Facing the inverse demand
`p(x) = x^{−β}(qL_E)^β` with marginal cost `ψ = 1 − β`, profit `(qL_E)^βx^{1−β} − (1−β)x` is
maximised over `x ≥ 0` at `x = qL_E`, where the price is `1` and the profit is `βqL_E`.
From AKMM `eq_13_33`, `eq_13_34` with `(A, φ, ψ, L_y) = (1, β, 1 − β, qL_E)`. -/
theorem aghionHowitt_monopoly {β q LE x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hLE : 0 < LE) (hx : 0 ≤ x) :
    (q * LE) ^ β * x ^ (1 - β) - (1 - β) * x ≤
        (q * LE) ^ β * (q * LE) ^ (1 - β) - (1 - β) * (q * LE) ∧
      (q * LE) ^ β * (q * LE) ^ (-β) = 1 ∧
      1 * (q * LE) - (1 - β) * (q * LE) = β * q * LE := by
  have h1β : 0 < 1 - β := by linarith
  have hqL : 0 < q * LE := by positivity
  have hX : romerXMon 1 β (1 - β) (q * LE) = q * LE := by
    unfold romerXMon romerX
    rw [one_mul, div_self h1β.ne', Real.one_rpow, one_mul]
  have h := eq_13_33 (A := 1) (φ := β) (ψ := 1 - β) (Ly := q * LE) one_pos hβ0 hβ1 h1β hqL hx
  rw [hX] at h
  refine ⟨by simpa using h.1, ?_, by ring⟩
  have h2 := h.2
  rw [one_mul, div_self h1β.ne'] at h2
  exact h2

/-- Acemoglu, §14.2.1, MS p. 518: **output and the wage**. With `x = qL_E`, output (14.25) is
`Y = qL_E/(1−β)`, and the wage, the marginal product of production labour at fixed `x`, is
`w(q) = βq/(1−β)`. -/
theorem aghionHowitt_output_wage {β q LE : ℝ} (hβ1 : β < 1) (hq : 0 < q) (hLE : 0 < LE) :
    1 / (1 - β) * (q * LE) ^ (1 - β) * (q * LE) ^ β = q * LE / (1 - β) ∧
      HasDerivAt (fun l => 1 / (1 - β) * (q * LE) ^ (1 - β) * (q * l) ^ β)
        (β * q / (1 - β)) LE := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hqL : 0 < q * LE := by positivity
  have hpow : (q * LE) ^ (1 - β) * (q * LE) ^ β = q * LE := by
    rw [← Real.rpow_add hqL, show 1 - β + β = 1 by ring, Real.rpow_one]
  refine ⟨by rw [mul_assoc, hpow]; field_simp, ?_⟩
  have hd : HasDerivAt (fun l => q * l) q LE := by
    simpa using (hasDerivAt_id LE).const_mul q
  have h := (hd.rpow_const (p := β) (Or.inl hqL.ne')).const_mul (1 / (1 - β) * (q * LE) ^ (1 - β))
  convert h using 1
  have hpow2 : (q * LE) ^ (1 - β) * (q * LE) ^ (β - 1) = 1 := by
    rw [← Real.rpow_add hqL, show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero]
  rw [show 1 / (1 - β) * (q * LE) ^ (1 - β) * (q * β * (q * LE) ^ (β - 1)) =
    β * q / (1 - β) * ((q * LE) ^ (1 - β) * (q * LE) ^ (β - 1)) by ring, hpow2, mul_one]

end AghionHowittStatics

section AghionHowittSteadyState

/-- Acemoglu, (14.26), MS p. 519: steady-state research employment
`L_R* = (λ(1−β)ηL − ρ)/(η + λ(1−β)η)`. -/
noncomputable def aghionHowitt_LRstar (lam β η L ρ : ℝ) : ℝ :=
  (lam * (1 - β) * η * L - ρ) / (η + lam * (1 - β) * η)

/-- Acemoglu, §14.2.1, MS p. 518: **the monopolist's value**. With `r = ρ`, production
employment `L − L_R` and creative destruction at the constant rate `z` (`ρ + z > 0`), a value
`V` solving `V̇ = (ρ + z)V − βq(L − L_R)` without a bubble is `V = βq(L − L_R)/(ρ + z)`.
From AKMM `quality_value`. -/
theorem aghionHowitt_value {β q L LR ρ z : ℝ} {V : ℝ → ℝ} (hρz : 0 < ρ + z)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V ((ρ + z) * V t - β * q * (L - LR)) t)
    (hnb : Tendsto (fun T => Real.exp (-(ρ + z) * T) * V T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → V t = β * q * (L - LR) / (ρ + z) :=
  quality_value hρz hV hnb

/-- Acemoglu, (14.26), MS p. 519: **free entry into research**. With `w(q) = βq/(1−β)`,
`V(λq) = βλq(L − L_R)/(ρ + ηL_R)` and `z = ηL_R`, free entry `w(q) = ηV(λq)` holds iff
`λ(1−β)η(L − L_R)/(ρ + ηL_R) = 1`, iff `L_R = L_R*`. -/
theorem equation_14_26 {lam β η L ρ q LR : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hlam : 0 < lam) (hq : 0 < q) (hρz : 0 < ρ + η * LR) :
    (β * q / (1 - β) = η * (β * (lam * q) * (L - LR) / (ρ + η * LR)) ↔
        lam * (1 - β) * η * (L - LR) / (ρ + η * LR) = 1) ∧
      (lam * (1 - β) * η * (L - LR) / (ρ + η * LR) = 1 ↔
        LR = aghionHowitt_LRstar lam β η L ρ) := by
  have h1β : 0 < 1 - β := by linarith
  have hden : 0 < η + lam * (1 - β) * η := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hρz.ne', one_mul]
    constructor
    · intro h
      field_simp at h
      nlinarith [mul_pos hβ0 hq]
    · intro h
      field_simp
      have hb : 0 < β * q := mul_pos hβ0 hq
      rw [← h]
      ring
  · rw [div_eq_iff hρz.ne', one_mul, aghionHowitt_LRstar, eq_div_iff hden.ne']
    constructor <;> intro h <;> linarith

/-- Acemoglu, (14.26), MS p. 519: `L_R* > 0` iff `λ(1−β)ηL > ρ`. -/
theorem aghionHowitt_LRstar_pos_iff {lam β η L ρ : ℝ} (hβ1 : β < 1) (hη : 0 < η)
    (hlam : 0 < lam) :
    0 < aghionHowitt_LRstar lam β η L ρ ↔ 0 < lam * (1 - β) * η * L - ρ := by
  have h1β : 0 < 1 - β := by linarith
  have hden : 0 < η + lam * (1 - β) * η := by positivity
  unfold aghionHowitt_LRstar
  exact div_pos_iff_of_pos_right hden

/-- Acemoglu, (14.26), MS p. 519: production employment is positive, `L_R* < L`, when
`ηL + ρ > 0`: indeed `L − L_R* = (ηL + ρ)/(η + λ(1−β)η)`. -/
theorem aghionHowitt_LRstar_lt {lam β η L ρ : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hlam : 0 < lam)
    (hρ : 0 < η * L + ρ) :
    L - aghionHowitt_LRstar lam β η L ρ = (η * L + ρ) / (η + lam * (1 - β) * η) ∧
      aghionHowitt_LRstar lam β η L ρ < L := by
  have h1β : 0 < 1 - β := by linarith
  have hden : 0 < η + lam * (1 - β) * η := by positivity
  have e : L - aghionHowitt_LRstar lam β η L ρ = (η * L + ρ) / (η + lam * (1 - β) * η) := by
    unfold aghionHowitt_LRstar
    field_simp
    ring
  refine ⟨e, ?_⟩
  have : 0 < (η * L + ρ) / (η + lam * (1 - β) * η) := div_pos hρ hden
  linarith

end AghionHowittSteadyState

section AghionHowittPoisson

/-- For `N ~ Po(r)`: `∑ₙ P(N = n)mⁿ = e^{(m−1)r}` (a `HasSum`). -/
theorem aghionHowitt_poisson_pow_hasSum (r : NNReal) (m : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial) * m ^ n)
      (Real.exp ((m - 1) * r)) := by
  have hexp : HasSum (fun n : ℕ => (m * r) ^ n / (n.factorial : ℝ)) (Real.exp (m * r)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (m * r)
    rwa [← Real.exp_eq_exp_ℝ] at this
  have h := hexp.mul_left (Real.exp (-(r : ℝ)))
  rw [← Real.exp_add, show -(r : ℝ) + m * r = (m - 1) * r by ring] at h
  refine h.congr_fun fun n => ?_
  rw [mul_pow]; ring

/-- Acemoglu, §14.2.1 (and AKMM `quality_single_ladder`): for `N ~ Po(r)` (Mathlib
`poissonMeasure`), `E[mᴺ] = e^{(m−1)r}`. -/
theorem aghionHowitt_poisson_pow (r : NNReal) (m : ℝ) :
    ∫ n, m ^ n ∂(poissonMeasure r) = Real.exp ((m - 1) * r) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact (aghionHowitt_poisson_pow_hasSum r m).tsum_eq

/-- For `N ~ Po(r)`, `∑ₙ n P(N = n) = r` (a `HasSum`). -/
theorem aghionHowitt_poisson_mean_hasSum (r : NNReal) :
    HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial) * (n : ℝ)) r := by
  have h1 := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h1
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  refine h1.congr_fun fun k => ?_
  push_cast [Nat.factorial_succ, pow_succ]
  field_simp

/-- Acemoglu, §14.2.1: for `N ~ Po(r)` (Mathlib `poissonMeasure`), `E[N] = r`. -/
theorem aghionHowitt_poisson_mean (r : NNReal) :
    ∫ n, (n : ℝ) ∂(poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact (aghionHowitt_poisson_mean_hasSum r).tsum_eq

/-- Acemoglu, Proposition 14.4 and Exercise 14.16, MS pp. 519, 559: **average growth**. If
the number of innovations by `t` is `N ~ Po(zt)` and output is `Y_0λᴺ` (`Y_0, λ > 0`), then
`E[ln Y(t)] = ln Y_0 + zt ln λ`: log output grows on average at `z ln λ` (`= ηL_R* ln λ`
with `z = ηL_R*`). -/
theorem aghionHowitt_expected_log_output {Y0 lam : ℝ} (r : NNReal) (hY0 : 0 < Y0)
    (hlam : 0 < lam) :
    ∫ n, Real.log (Y0 * lam ^ n) ∂(poissonMeasure r) = Real.log Y0 + r * Real.log lam := by
  have e : (fun n : ℕ => Real.log (Y0 * lam ^ n)) =
      fun n : ℕ => Real.log Y0 + (n : ℝ) * Real.log lam := by
    funext n
    rw [Real.log_mul hY0.ne' (pow_pos hlam n).ne', Real.log_pow]
  rw [e, integral_poissonMeasure]
  simp only [smul_eq_mul]
  have h := ((hasSum_one_poissonMeasure r).mul_right (Real.log Y0)).add
    ((aghionHowitt_poisson_mean_hasSum r).mul_right (Real.log lam))
  rw [one_mul] at h
  refine (h.congr_fun fun n => ?_).tsum_eq
  ring

/-- Acemoglu, §14.2.1 (AKMM `quality_single_ladder`): with `N ~ Po(r)`, expected output
`E[Y_0λᴺ] = Y_0e^{(λ−1)r}`; with `r = zt` it grows at the rate `(λ−1)z`. -/
theorem aghionHowitt_expected_output (Y0 lam : ℝ) (r : NNReal) :
    ∫ n, Y0 * lam ^ n ∂(poissonMeasure r) = Y0 * Real.exp ((lam - 1) * r) := by
  rw [integral_const_mul, aghionHowitt_poisson_pow]

/-- Acemoglu, Exercise 14.16, MS p. 559: (1) with `N_t ~ Po(zt)`, the average growth rate of
log output is `(E[ln Y(t)] − ln Y_0)/t = z ln λ`, i.e. `g* = ηL_R* ln λ` for `z = ηL_R*`;
(2) expected output grows at `(λ−1)z` instead, and `ln λ < λ − 1` for `λ > 1`: the average
growth of log output is smaller because of Jensen's inequality (growth comes in discrete
multiplicative jumps). -/
theorem exercise_14_16 {Y0 lam z t : ℝ} {r : NNReal} (hY0 : 0 < Y0) (hlam : 1 < lam)
    (ht : 0 < t) (hr : (r : ℝ) = z * t) :
    (∫ n, Real.log (Y0 * lam ^ n) ∂(poissonMeasure r) - Real.log Y0) / t = z * Real.log lam ∧
      ∫ n, Y0 * lam ^ n ∂(poissonMeasure r) = Y0 * Real.exp ((lam - 1) * z * t) ∧
      Real.log lam < lam - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [aghionHowitt_expected_log_output _ hY0 (by linarith), hr]
    field_simp
    ring
  · rw [aghionHowitt_expected_output, hr]
    ring_nf
  · have := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < lam) (by linarith)
    exact this

end AghionHowittPoisson

section AghionHowittProposition

/-- Acemoglu, Proposition 14.4 and Exercise 14.16, MS pp. 519–520: **the transversality
condition**. With linear utility the household's wealth is the firm's value; its expected
value is `E[V(q_t)] = V_0e^{(λ−1)zt}` (AKMM `quality_single_ladder`), and the TVC
`e^{−ρt}E[V(q_t)] → 0` holds iff `(λ − 1)z < ρ`. -/
theorem aghionHowitt_tvc_iff {V0 lam z ρ : ℝ} (hV0 : 0 < V0) :
    Tendsto (fun t => Real.exp (-ρ * t) * (V0 * Real.exp ((lam - 1) * z * t))) atTop (𝓝 0) ↔
      (lam - 1) * z < ρ := by
  have e : (fun t => Real.exp (-ρ * t) * (V0 * Real.exp ((lam - 1) * z * t))) =
      fun t => V0 * Real.exp (((lam - 1) * z - ρ) * t) := by
    funext t
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  rw [e]
  constructor
  · intro h
    by_contra hk
    have hk := not_lt.mp hk
    have hge : ∀ t, 0 ≤ t → V0 ≤ V0 * Real.exp (((lam - 1) * z - ρ) * t) := by
      intro t ht
      have : 1 ≤ Real.exp (((lam - 1) * z - ρ) * t) :=
        Real.one_le_exp (mul_nonneg (by linarith) ht)
      nlinarith
    have hlim : V0 ≤ 0 := by
      refine ge_of_tendsto h ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact hge t ht
    linarith
  · intro hk
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hk))).const_mul V0
    simpa [Function.comp_def] using h

/-- Acemoglu, Proposition 14.4 and Exercise 14.16, MS pp. 519, 559 (**corrected**): **the
steady-state equilibrium**. Let `0 < β < 1`, `η > 0`, `λ > 1`, `ρ > 0`, `L > 0`. Research
employment `L_R ∈ (0, L)` with free entry `λ(1−β)η(L − L_R)/(ρ + ηL_R) = 1` and the
transversality condition `(λ−1)ηL_R < ρ` exists iff
`0 < λ(1−β)ηL − ρ < (1 + λ(1−β))ρ/(λ − 1)`, and then `L_R = L_R*` of (14.26). The printed
(14.27) has `ln λ` in place of `λ − 1` (see `proposition_14_4_printed_false`). -/
theorem proposition_14_4 {lam β η L ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hlam : 1 < lam) (hρ : 0 < ρ) (hL : 0 < L) :
    ((∃ LR, 0 < LR ∧ LR < L ∧ lam * (1 - β) * η * (L - LR) / (ρ + η * LR) = 1 ∧
        (lam - 1) * (η * LR) < ρ) ↔
      (0 < lam * (1 - β) * η * L - ρ ∧
        lam * (1 - β) * η * L - ρ < (1 + lam * (1 - β)) * ρ / (lam - 1))) ∧
      ∀ LR, 0 < LR → lam * (1 - β) * η * (L - LR) / (ρ + η * LR) = 1 →
        LR = aghionHowitt_LRstar lam β η L ρ := by
  have h1β : 0 < 1 - β := by linarith
  have hl1 : 0 < lam - 1 := by linarith
  have hs : 0 < lam * (1 - β) := by nlinarith
  have hden : 0 < η + lam * (1 - β) * η := by positivity
  have huniq : ∀ LR, 0 < LR → lam * (1 - β) * η * (L - LR) / (ρ + η * LR) = 1 →
      LR = aghionHowitt_LRstar lam β η L ρ := fun LR hLR h =>
    ((equation_14_26 (q := 1) hβ0 hβ1 hη (by linarith) one_pos (by positivity)).2).1 h
  refine ⟨?_, huniq⟩
  have hLRe : η * aghionHowitt_LRstar lam β η L ρ =
      (lam * (1 - β) * η * L - ρ) / (1 + lam * (1 - β)) := by
    unfold aghionHowitt_LRstar
    have : (1 + lam * (1 - β)) ≠ 0 := by positivity
    field_simp
  have htvc : (lam - 1) * (η * aghionHowitt_LRstar lam β η L ρ) < ρ ↔
      lam * (1 - β) * η * L - ρ < (1 + lam * (1 - β)) * ρ / (lam - 1) := by
    rw [hLRe, lt_div_iff₀ hl1, mul_div_assoc', div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨LR, hLR0, -, hfe, hT⟩
    have e := huniq LR hLR0 hfe
    subst e
    exact ⟨(aghionHowitt_LRstar_pos_iff hβ1 hη (by linarith)).1 hLR0, htvc.1 hT⟩
  · rintro ⟨h1, h2⟩
    refine ⟨aghionHowitt_LRstar lam β η L ρ,
      (aghionHowitt_LRstar_pos_iff hβ1 hη (by linarith)).2 h1,
      (aghionHowitt_LRstar_lt hβ1 hη (by linarith) (by positivity)).2, ?_, htvc.2 h2⟩
    have hpos := (aghionHowitt_LRstar_pos_iff hβ1 hη (by linarith)).2 h1
    exact ((equation_14_26 (q := 1) hβ0 hβ1 hη (by linarith) one_pos
      (by positivity)).2).2 rfl

/-- Acemoglu, (14.27), MS p. 519: the corrected condition implies (14.27) (read with the
intended bracketing `(1 + λ(1−β))ρ/ln λ`), since `ln λ < λ − 1`: (14.27) is necessary for the
equilibrium. -/
theorem equation_14_27_of_tvc {lam β η L ρ : ℝ} (hβ1 : β < 1) (hlam : 1 < lam) (hρ : 0 < ρ)
    (h : lam * (1 - β) * η * L - ρ < (1 + lam * (1 - β)) * ρ / (lam - 1)) :
    lam * (1 - β) * η * L - ρ < (1 + lam * (1 - β)) * ρ / Real.log lam := by
  have h1β : 0 < 1 - β := by linarith
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hll : Real.log lam < lam - 1 := Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
  have hnum : 0 < (1 + lam * (1 - β)) * ρ := by
    have : 0 < lam * (1 - β) := by nlinarith
    positivity
  calc lam * (1 - β) * η * L - ρ < (1 + lam * (1 - β)) * ρ / (lam - 1) := h
    _ < (1 + lam * (1 - β)) * ρ / Real.log lam := div_lt_div_of_pos_left hnum hlog hll

/-- Acemoglu, Proposition 14.4 and Exercise 14.16, MS pp. 519, 559: **the printed condition
(14.27) is not sufficient**. With `λ = 2`, `β = 1/2` (so the drastic condition (14.5)
`λ ≥ (1−β)^{−(1−β)/β} = 2` holds), `η = 1`, `L = 17/5`, `ρ = 1`: (14.27) as printed,
`0 < λ(1−β)ηL − ρ < (1 + λ(1−β)ρ)/ln λ` (with `ρ = 1` the same as the intended
`(1 + λ(1−β))ρ/ln λ`), holds, `L_R* = 6/5 ∈ (0, L)` satisfies free entry,
but `(λ − 1)ηL_R* = 6/5 > ρ`, so expected wealth `E[V(q_t)]` grows faster than `e^{ρt}`
and the transversality condition fails (`aghionHowitt_tvc_iff`). -/
theorem proposition_14_4_printed_false :
    (0 < (2 : ℝ) * (1 - 1 / 2) * 1 * (17 / 5) - 1 ∧
      (2 : ℝ) * (1 - 1 / 2) * 1 * (17 / 5) - 1 < (1 + 2 * (1 - 1 / 2) * 1) / Real.log 2) ∧
    aghionHowitt_LRstar 2 (1 / 2) 1 (17 / 5) 1 = 6 / 5 ∧
    (2 : ℝ) * (1 - 1 / 2) * 1 * (17 / 5 - 6 / 5) / (1 + 1 * (6 / 5)) = 1 ∧
    ¬ Tendsto (fun t => Real.exp (-1 * t) *
        ((1 : ℝ) * Real.exp ((2 - 1) * (1 * (6 / 5)) * t))) atTop (𝓝 0) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_, by norm_num, ?_⟩
  · have h := Real.log_two_lt_d9
    rw [lt_div_iff₀ (Real.log_pos one_lt_two)]
    nlinarith
  · unfold aghionHowitt_LRstar; norm_num
  · rw [aghionHowitt_tvc_iff one_pos]
    norm_num

end AghionHowittProposition

section AghionHowittExercises

/-- Acemoglu, Exercise 14.15, MS p. 558: **flat spells**. The time to the next innovation is
exponential with rate `z = ηL_R* > 0`: its mean `∫₀^∞ t·ze^{−zt}dt` is `1/z`; the probability
of no innovation in `(s, s + t]` is `e^{−zt}` whatever `s` (memorylessness), so output is
constant for spells of average length `1/(ηL_R*)`. -/
theorem exercise_14_15 {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi (0 : ℝ), t * (z * Real.exp (-(z * t))) = 1 / z ∧
      ∀ s t : ℝ, Real.exp (-(z * (s + t))) / Real.exp (-(z * s)) = Real.exp (-(z * t)) := by
  refine ⟨?_, fun s t => ?_⟩
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hz
    have hG : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      simp
    rw [show (2 : ℝ) - 1 = 1 by norm_num, hG] at h
    simp only [Real.rpow_one] at h
    have e : (fun t => t * (z * Real.exp (-(z * t)))) = fun t => z * (t * Real.exp (-(z * t))) := by
      funext t; ring
    rw [e, integral_const_mul, h, Real.rpow_two]
    field_simp
  · rw [← Real.exp_sub]; ring_nf

/-- Acemoglu, Exercise 14.13, MS p. 557: with `Y = (1−β)⁻¹(∫qx^{1−β})L_E^β`, the monopolist on
a line of quality `q` faces `p(x) = qL_E^βx^{−β}`; profit `qL_E^βx^{1−β} − (1−β)x` is maximised at
`x = q^{1/β}L_E` and equals `βq^{1/β}L_E`. From AKMM `eq_13_33`, `eq_13_34` with `A = q`. -/
theorem exercise_14_13_profit {β q LE x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hLE : 0 < LE) (hx : 0 ≤ x) :
    q * LE ^ β * x ^ (1 - β) - (1 - β) * x ≤
        q * LE ^ β * (q ^ (1 / β) * LE) ^ (1 - β) - (1 - β) * (q ^ (1 / β) * LE) ∧
      (1 - β) / (1 - β) * (q ^ (1 / β) * LE) - (1 - β) * (q ^ (1 / β) * LE) =
        β * q ^ (1 / β) * LE := by
  have h1β : 0 < 1 - β := by linarith
  have hX : romerXMon q β (1 - β) LE = q ^ (1 / β) * LE := by
    unfold romerXMon romerX
    rw [mul_div_assoc, div_self h1β.ne', mul_one]
  have h := eq_13_33 (A := q) (φ := β) (ψ := 1 - β) (Ly := LE) hq hβ0 hβ1 h1β hLE hx
  rw [hX] at h
  refine ⟨h.1, ?_⟩
  rw [div_self h1β.ne']
  ring

/-- Acemoglu, Exercise 14.13(1), MS p. 557: **research only on the leading line**. Suppose
the value of a new machine on line `ν` is `c·(λq_ν)^{1/β}` with a common `c > 0` (profits
`βq^{1/β}L_E` are strictly increasing in `q`), and free entry holds on every line: the flow
benefit of a researcher `ηc(λq_ν)^{1/β}` is at most the wage `w`, with equality on lines with
research. Then research on line `ν` implies `q_ν ≥ q_ν'` for all `ν'`. -/
theorem exercise_14_13_1 {ι : Type*} {β η c lam w : ℝ} {q LR : ι → ℝ} (hβ0 : 0 < β)
    (hη : 0 < η) (hc : 0 < c) (hlam : 0 < lam) (hq : ∀ ν, 0 < q ν)
    (hfe : ∀ ν, η * (c * (lam * q ν) ^ (1 / β)) ≤ w)
    (hfe_eq : ∀ ν, 0 < LR ν → η * (c * (lam * q ν) ^ (1 / β)) = w) :
    ∀ ν, 0 < LR ν → ∀ ν', q ν' ≤ q ν := by
  intro ν hν ν'
  by_contra hlt
  have hlt := not_le.mp hlt
  have hmono : (lam * q ν) ^ (1 / β) < (lam * q ν') ^ (1 / β) :=
    Real.rpow_lt_rpow (by have := hq ν; positivity) (by nlinarith) (by positivity)
  have h1 := hfe ν'
  have h2 := hfe_eq ν hν
  have : η * (c * (lam * q ν) ^ (1 / β)) < η * (c * (lam * q ν') ^ (1 / β)) := by
    have := mul_lt_mul_of_pos_left hmono hc
    exact mul_lt_mul_of_pos_left this hη
  linarith

end AghionHowittExercises

end Acemoglu.Schumpeterian
