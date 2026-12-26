/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolowData.Convergence

/-!
# Growth accounting (Acemoglu §3.1, Exercises 3.1, 3.2, 3.8)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Chapter 3, MS pp. 87–90 and
Exercises 3.1, 3.2, 3.8, MS pp. 126–127. Partial derivatives of a production function are the
values of its Fréchet derivative `D` on the coordinate vectors (`F_K = D(1,0,0)` etc.).

* (3.1): `equation_3_1` (chain rule: `Ẏ/Y = (F_A A/Y)(Ȧ/A) + (F_K K/Y)(K̇/K) + (F_L L/Y)(L̇/L)`).
* (3.2): `equation_3_2` (with `R = F_K`, `w = F_L`: `x = g − α_K g_K − α_L g_L`).
* Labour-augmenting case, MS p. 88: `equation_3_2_harrod` (`Y = F̃(K, A L)`: `x = α_L Ȧ/A` and
  `Ȧ/A = (g − α_K g_K − α_L g_L)/α_L`).
* Exercise 3.1 (discrete-time TFP with beginning- or end-of-period shares, Hicks-neutral
  `F = A L f(K/L)`): `exercise_3_1_bias_begin`, `exercise_3_1_bias_end` (the error `x̂ − x`
  depends only on the capital–labour ratios), `exercise_3_1_same_proportions` (no error if
  `K/L` is unchanged), `exercise_3_1_cobbDouglas` (no error for Cobb–Douglas),
  `exercise_3_1_ratio` (if the error is nonzero, `x̂/x` takes every value `≠ 1`), and the concrete
  technology `f(k) = k^{1/2} + k^{1/4}` (`exercise_3_1_technology`, an `IntensiveTechnology`,
  intensive form of `A(K^{1/2}L^{1/2} + K^{1/4}L^{3/4})`) with both errors nonzero:
  `exercise_3_1`; every ratio `x̂/x ≠ 1` is attained with either date's shares:
  `exercise_3_1_arbitrary`.
* Exercise 3.2: `exercise_3_2` (workers paid `βY`: the measured residual errs by
  `(α_L − β)(g_L − g_K)`), `exercise_3_2_cobbDouglas` (a Cobb–Douglas instance with nonzero bias).
* Exercise 3.8: `exercise_3_8` (`Y = F(K, H, A L)`:
  `x = α_L Ȧ/A = g − α_K g_K − α_H g_H − α_L g_L`).
-/

open Set Filter Topology

namespace Acemoglu.SolowData

section GrowthAccounting

theorem growthAcct_clm_apply3 (D : ℝ × ℝ × ℝ →L[ℝ] ℝ) (a b c : ℝ) :
    D (a, b, c) = a * D (1, 0, 0) + b * D (0, 1, 0) + c * D (0, 0, 1) := by
  have : ((a, b, c) : ℝ × ℝ × ℝ) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := by
    ext <;> simp
  rw [this, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

theorem growthAcct_clm_apply2 (D : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    D (a, b) = a * D (1, 0) + b * D (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Acemoglu (3.1), MS p. 88: differentiating `Y = F(K, L, A)` in time,
`Ẏ/Y = (F_A A/Y)(Ȧ/A) + (F_K K/Y)(K̇/K) + (F_L L/Y)(L̇/L)`. -/
theorem equation_3_1 {F : ℝ → ℝ → ℝ → ℝ} {D : ℝ × ℝ × ℝ →L[ℝ] ℝ} {K L A : ℝ → ℝ}
    {Kd Ld Ad t : ℝ} (hF : HasFDerivAt (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) D (K t, L t, A t))
    (hK : HasDerivAt K Kd t) (hL : HasDerivAt L Ld t) (hA : HasDerivAt A Ad t)
    (hK0 : K t ≠ 0) (hL0 : L t ≠ 0) (hA0 : A t ≠ 0) :
    ∃ Yd, HasDerivAt (fun u => F (K u) (L u) (A u)) Yd t ∧
      Yd / F (K t) (L t) (A t) =
        D (0, 0, 1) * A t / F (K t) (L t) (A t) * (Ad / A t) +
        D (1, 0, 0) * K t / F (K t) (L t) (A t) * (Kd / K t) +
        D (0, 1, 0) * L t / F (K t) (L t) (A t) * (Ld / L t) := by
  have hp : HasDerivAt (fun u => (K u, L u, A u)) (Kd, Ld, Ad) t := hK.prodMk (hL.prodMk hA)
  have hc := hF.comp_hasDerivAt t hp
  refine ⟨_, hc, ?_⟩
  rw [growthAcct_clm_apply3 D Kd Ld]
  field_simp
  ring

/-- Acemoglu (3.2), MS p. 88: with competitive factor prices `R = F_K`, `w = F_L`, shares
`α_K = R K/Y`, `α_L = w L/Y` and growth rates `g = Ẏ/Y`, `g_K`, `g_L`, the technology
contribution `x = (F_A A/Y)(Ȧ/A)` is `x = g − α_K g_K − α_L g_L`. -/
theorem equation_3_2 {F : ℝ → ℝ → ℝ → ℝ} {D : ℝ × ℝ × ℝ →L[ℝ] ℝ} {K L A : ℝ → ℝ}
    {Kd Ld Ad t R w : ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) D (K t, L t, A t))
    (hK : HasDerivAt K Kd t) (hL : HasDerivAt L Ld t) (hA : HasDerivAt A Ad t)
    (hK0 : K t ≠ 0) (hL0 : L t ≠ 0) (hA0 : A t ≠ 0) (hR : R = D (1, 0, 0)) (hw : w = D (0, 1, 0)) :
    ∃ Yd, HasDerivAt (fun u => F (K u) (L u) (A u)) Yd t ∧
      D (0, 0, 1) * A t / F (K t) (L t) (A t) * (Ad / A t) =
        Yd / F (K t) (L t) (A t) - R * K t / F (K t) (L t) (A t) * (Kd / K t) -
          w * L t / F (K t) (L t) (A t) * (Ld / L t) := by
  obtain ⟨Yd, hYd, heq⟩ := equation_3_1 hF hK hL hA hK0 hL0 hA0
  refine ⟨Yd, hYd, ?_⟩
  rw [heq, hR, hw]
  ring

/-- Acemoglu, MS p. 88, labour-augmenting case: if `Y = F̃(K, A L)` (derivative `D` of `F̃` at
`(K, A L)`), `R = F̃_1` and `w = ∂Y/∂L = A F̃_2`, then the technology contribution
`x = (∂Y/∂A · A/Y)(Ȧ/A) = (L F̃_2 A/Y)(Ȧ/A)` equals `α_L Ȧ/A`, and
`Ȧ/A = (g − α_K g_K − α_L g_L)/α_L`. -/
theorem equation_3_2_harrod {Ft : ℝ → ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} {K L A : ℝ → ℝ}
    {Kd Ld Ad t R w : ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ => Ft p.1 p.2) D (K t, A t * L t))
    (hK : HasDerivAt K Kd t) (hL : HasDerivAt L Ld t) (hA : HasDerivAt A Ad t)
    (hK0 : K t ≠ 0) (hL0 : L t ≠ 0) (hA0 : A t ≠ 0) (hY0 : Ft (K t) (A t * L t) ≠ 0)
    (hD : D (0, 1) ≠ 0) (hR : R = D (1, 0)) (hw : w = A t * D (0, 1)) :
    ∃ Yd, HasDerivAt (fun u => Ft (K u) (A u * L u)) Yd t ∧
      L t * D (0, 1) * A t / Ft (K t) (A t * L t) * (Ad / A t) =
        w * L t / Ft (K t) (A t * L t) * (Ad / A t) ∧
      Ad / A t = (Yd / Ft (K t) (A t * L t) - R * K t / Ft (K t) (A t * L t) * (Kd / K t) -
          w * L t / Ft (K t) (A t * L t) * (Ld / L t)) / (w * L t / Ft (K t) (A t * L t)) := by
  have hp : HasDerivAt (fun u => (K u, A u * L u)) (Kd, Ad * L t + A t * Ld) t :=
    hK.prodMk (hA.mul hL)
  have hc := hF.comp_hasDerivAt t hp
  refine ⟨_, hc, by rw [hw]; ring, ?_⟩
  rw [growthAcct_clm_apply2 D Kd, hR, hw]
  field_simp
  ring

/-! ### Exercise 3.1 -/

/-- The growth-accounting residual between two dates with factor shares `(α_K, 1 − α_K)`:
`x̂ = log(Y₁/Y₀) − α_K log(K₁/K₀) − (1 − α_K) log(L₁/L₀)`. -/
noncomputable def growthAcctResidual (Y0 Y1 K0 K1 L0 L1 αK : ℝ) : ℝ :=
  Real.log (Y1 / Y0) - αK * Real.log (K1 / K0) - (1 - αK) * Real.log (L1 / L0)

/-- The residual error with Hicks-neutral `F = A L f(K/L)` and the capital share `ε_f(k_i)` of
date `i` (competitive shares under constant returns, `equation_2_14`): `x̂ − log(A₁/A₀)` equals
`log(f(k₁)/f(k₀)) − ε_f(k_i) log(k₁/k₀)`. -/
theorem growthAcct_residual_error {f : ℝ → ℝ} {K0 K1 L0 L1 A0 A1 e : ℝ} (hK0 : 0 < K0)
    (hK1 : 0 < K1) (hL0 : 0 < L0) (hL1 : 0 < L1) (hA0 : 0 < A0) (hA1 : 0 < A1)
    (hf0 : 0 < f (K0 / L0)) (hf1 : 0 < f (K1 / L1)) :
    growthAcctResidual (A0 * L0 * f (K0 / L0)) (A1 * L1 * f (K1 / L1)) K0 K1 L0 L1 e -
        Real.log (A1 / A0) =
      Real.log (f (K1 / L1) / f (K0 / L0)) - e * Real.log ((K1 / L1) / (K0 / L0)) := by
  unfold growthAcctResidual
  simp (disch := positivity) only [Real.log_div, Real.log_mul]
  ring

/-- Acemoglu, Exercise 3.1, MS p. 126, beginning-date shares: the error of `x̂` is
`log(f(k₁)/f(k₀)) − ε_f(k₀) log(k₁/k₀)`. -/
theorem exercise_3_1_bias_begin {f : ℝ → ℝ} {K0 K1 L0 L1 A0 A1 : ℝ} (hK0 : 0 < K0)
    (hK1 : 0 < K1) (hL0 : 0 < L0) (hL1 : 0 < L1) (hA0 : 0 < A0) (hA1 : 0 < A1)
    (hf0 : 0 < f (K0 / L0)) (hf1 : 0 < f (K1 / L1)) :
    growthAcctResidual (A0 * L0 * f (K0 / L0)) (A1 * L1 * f (K1 / L1)) K0 K1 L0 L1
        (solowConvElasticity f (K0 / L0)) - Real.log (A1 / A0) =
      Real.log (f (K1 / L1) / f (K0 / L0)) -
        solowConvElasticity f (K0 / L0) * Real.log ((K1 / L1) / (K0 / L0)) :=
  growthAcct_residual_error hK0 hK1 hL0 hL1 hA0 hA1 hf0 hf1

/-- Acemoglu, Exercise 3.1, end-date shares: the error is
`log(f(k₁)/f(k₀)) − ε_f(k₁) log(k₁/k₀)`. -/
theorem exercise_3_1_bias_end {f : ℝ → ℝ} {K0 K1 L0 L1 A0 A1 : ℝ} (hK0 : 0 < K0)
    (hK1 : 0 < K1) (hL0 : 0 < L0) (hL1 : 0 < L1) (hA0 : 0 < A0) (hA1 : 0 < A1)
    (hf0 : 0 < f (K0 / L0)) (hf1 : 0 < f (K1 / L1)) :
    growthAcctResidual (A0 * L0 * f (K0 / L0)) (A1 * L1 * f (K1 / L1)) K0 K1 L0 L1
        (solowConvElasticity f (K1 / L1)) - Real.log (A1 / A0) =
      Real.log (f (K1 / L1) / f (K0 / L0)) -
        solowConvElasticity f (K1 / L1) * Real.log ((K1 / L1) / (K0 / L0)) :=
  growthAcct_residual_error hK0 hK1 hL0 hL1 hA0 hA1 hf0 hf1

/-- Acemoglu, Exercise 3.1 ("importance of differences in factor proportions"): if the
capital–labour ratio is the same at both dates, `x̂` is exact with either date's shares. -/
theorem exercise_3_1_same_proportions {f : ℝ → ℝ} {K0 K1 L0 L1 A0 A1 e : ℝ} (hK0 : 0 < K0)
    (hK1 : 0 < K1) (hL0 : 0 < L0) (hL1 : 0 < L1) (hA0 : 0 < A0) (hA1 : 0 < A1)
    (hf0 : 0 < f (K0 / L0)) (hk : K1 / L1 = K0 / L0) :
    growthAcctResidual (A0 * L0 * f (K0 / L0)) (A1 * L1 * f (K1 / L1)) K0 K1 L0 L1 e =
      Real.log (A1 / A0) := by
  have h := growthAcct_residual_error (e := e) hK0 hK1 hL0 hL1 hA0 hA1 hf0 (by rw [hk]; exact hf0)
  rw [hk, div_self hf0.ne', div_self (by positivity), Real.log_one] at h
  rw [hk]
  linarith

/-- Acemoglu, Exercise 3.1: with Cobb–Douglas `f(k) = k^α` the share is constant and `x̂` is exact
whatever the factor proportions, so the result needs a non-Cobb–Douglas technology. -/
theorem exercise_3_1_cobbDouglas {α K0 K1 L0 L1 A0 A1 : ℝ} (hK0 : 0 < K0)
    (hK1 : 0 < K1) (hL0 : 0 < L0) (hL1 : 0 < L1) (hA0 : 0 < A0) (hA1 : 0 < A1) :
    growthAcctResidual (A0 * L0 * (K0 / L0) ^ α) (A1 * L1 * (K1 / L1) ^ α) K0 K1 L0 L1 α =
      Real.log (A1 / A0) := by
  have h := growthAcct_residual_error (f := fun x => x ^ α) (e := α) hK0 hK1 hL0 hL1 hA0 hA1
    (by positivity) (by positivity)
  rw [← Real.div_rpow (by positivity) (by positivity), Real.log_rpow (by positivity),
    sub_self] at h
  linarith

/-- Acemoglu, Exercise 3.1: if the error `B` of the residual at given factor ratios is nonzero,
then by choosing the change in technology, `x̂/x` can be made equal to any `r ≠ 1` (arbitrarily
large, arbitrarily small, or negative). Here `x = log(A₁/A₀)` and `x̂ = x + B`. -/
theorem exercise_3_1_ratio {B : ℝ} (hB : B ≠ 0) {r : ℝ} (hr : r ≠ 1) :
    ∃ A1 : ℝ, 0 < A1 ∧ Real.log A1 ≠ 0 ∧ (Real.log A1 + B) / Real.log A1 = r := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  refine ⟨Real.exp (B / (r - 1)), Real.exp_pos _, ?_, ?_⟩ <;> rw [Real.log_exp]
  · exact div_ne_zero hB hr'
  · field_simp
    ring

theorem growthAcct_ex31_hasDerivAt {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ))
      (1 / 2 * k ^ (-(1 / 2) : ℝ) + 1 / 4 * k ^ (-(3 / 4) : ℝ)) k := by
  have h1 := Real.hasDerivAt_rpow_const (x := k) (p := 1 / 2) (Or.inl hk.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := k) (p := 1 / 4) (Or.inl hk.ne')
  convert h1.add h2 using 2 <;> norm_num

/-- The technology `f(k) = k^{1/2} + k^{1/4}` (intensive form of
`F = A(K^{1/2} L^{1/2} + K^{1/4} L^{3/4})`) is an intensive neoclassical technology. -/
theorem exercise_3_1_technology :
    Acemoglu.Solow.IntensiveTechnology (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) := by
  have hd : ∀ k : ℝ, 0 < k → HasDerivAt (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ))
      (1 / 2 * k ^ (-(1 / 2) : ℝ) + 1 / 4 * k ^ (-(3 / 4) : ℝ)) k :=
    fun k hk => growthAcct_ex31_hasDerivAt hk
  have hderiv : ∀ k : ℝ, 0 < k → deriv (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) k =
      1 / 2 * k ^ (-(1 / 2) : ℝ) + 1 / 4 * k ^ (-(3 / 4) : ℝ) := fun k hk => (hd k hk).deriv
  refine ⟨((Real.continuous_rpow_const (by norm_num)).add
      (Real.continuous_rpow_const (by norm_num))).continuousOn, by norm_num,
    fun k hk => (hd k hk).differentiableAt,
    (Real.strictConcaveOn_rpow (p := 1 / 2) (by norm_num) (by norm_num)).add
      (Real.strictConcaveOn_rpow (p := 1 / 4) (by norm_num) (by norm_num)),
    fun k hk => by rw [hderiv k hk]; positivity, ?_, ?_⟩
  · have h1 := (tendsto_rpow_neg_nhdsGT_zero (y := -(1 / 2)) (by norm_num)).const_mul_atTop
      (show (0 : ℝ) < 1 / 2 by norm_num)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [hderiv k hk]
    have : 0 < k ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos hk _
    linarith
  · have h := ((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).const_mul (1 / 2)).add
      ((tendsto_rpow_neg_atTop (y := 3 / 4) (by norm_num)).const_mul (1 / 4))
    rw [mul_zero, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [hderiv k hk]

theorem growthAcct_ex31_values :
    (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 1 = 2 ∧
      (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 16 = 6 ∧
      solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 1 = 3 / 8 ∧
      solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 16 = 5 / 12 := by
  have h16 : (16 : ℝ) = 2 ^ (4 : ℝ) := by norm_num
  have p1 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have p2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have p3 : (16 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), p1]; norm_num
  have p4 : (16 : ℝ) ^ (-(3 / 4) : ℝ) = 1 / 8 := by
    rw [h16, ← Real.rpow_mul (by norm_num)]; norm_num
  have hd : ∀ k : ℝ, 0 < k → deriv (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) k =
      1 / 2 * k ^ (-(1 / 2) : ℝ) + 1 / 4 * k ^ (-(3 / 4) : ℝ) :=
    fun k hk => (growthAcct_ex31_hasDerivAt hk).deriv
  refine ⟨by norm_num, by simp only; rw [p1, p2]; norm_num, ?_, ?_⟩
  · unfold solowConvElasticity
    rw [hd 1 one_pos]
    norm_num
  · unfold solowConvElasticity
    rw [hd 16 (by norm_num), p3, p4]
    beta_reduce
    rw [p1, p2]
    norm_num

/-- Acemoglu, Exercise 3.1, MS p. 126: there is a technology satisfying Assumptions 1–2
(`exercise_3_1_technology`) for which, between `k₀ = 1` and `k₁ = 16`, the residual error is
nonzero with beginning-date shares (`log 3 − (3/8) log 16`) and with end-date shares
(`log 3 − (5/12) log 16`); hence by `exercise_3_1_ratio` `x̂/x` can be made arbitrarily large or
small in both cases. -/
theorem exercise_3_1 :
    Real.log ((fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 16 /
        (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 1) -
        solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 1 *
          Real.log (16 / 1) ≠ 0 ∧
      Real.log ((fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 16 /
        (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 1) -
        solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) 16 *
          Real.log (16 / 1) ≠ 0 := by
  obtain ⟨v1, v16, e1, e16⟩ := growthAcct_ex31_values
  rw [v1, v16, e1, e16, show (6 : ℝ) / 2 = 3 by norm_num, show (16 : ℝ) / 1 = 2 ^ 4 by norm_num,
    Real.log_pow]
  have key : ∀ a b : ℕ, (a : ℝ) * Real.log 3 = b * Real.log 2 → (3 : ℝ) ^ a = 2 ^ b := by
    intro a b h
    have hl : Real.log ((3 : ℝ) ^ a) = Real.log ((2 : ℝ) ^ b) := by
      rw [Real.log_pow, Real.log_pow]; exact h
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hl
  constructor
  · intro h
    have := key 2 3 (by push_cast; linarith)
    norm_num at this
  · intro h
    have := key 3 5 (by push_cast; linarith)
    norm_num at this

/-- Acemoglu, Exercise 3.1, MS p. 126, conclusion: for `F = A(K^{1/2}L^{1/2} + K^{1/4}L^{3/4})`,
`K₀ = L₀ = L₁ = A₀ = 1`, `K₁ = 16`, every ratio `r ≠ 1` is attained as `x̂/x` for a suitable
`A₁`, both with beginning-date and with end-date factor shares. -/
theorem exercise_3_1_arbitrary {r : ℝ} (hr : r ≠ 1) :
    (∃ A1 : ℝ, 0 < A1 ∧ Real.log (A1 / 1) ≠ 0 ∧
      growthAcctResidual (1 * 1 * (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (1 / 1))
        (A1 * 1 * (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (16 / 1)) 1 16 1 1
        (solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (1 / 1)) /
          Real.log (A1 / 1) = r) ∧
    (∃ A1 : ℝ, 0 < A1 ∧ Real.log (A1 / 1) ≠ 0 ∧
      growthAcctResidual (1 * 1 * (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (1 / 1))
        (A1 * 1 * (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (16 / 1)) 1 16 1 1
        (solowConvElasticity (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (16 / 1)) /
          Real.log (A1 / 1) = r) := by
  obtain ⟨hB1, hB2⟩ := exercise_3_1
  have hf1 : 0 < (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (1 / 1) := by
    simp only; positivity
  have hf16 : 0 < (fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (16 / 1) := by
    simp only; positivity
  constructor
  · obtain ⟨A1, hA1, hx, hr'⟩ := exercise_3_1_ratio hB1 hr
    refine ⟨A1, hA1, by rwa [div_one], ?_⟩
    have hb := exercise_3_1_bias_begin 
      (f := fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (K0 := 1) (K1 := 16)
      (L0 := 1) (L1 := 1) (A0 := 1) one_pos (by norm_num) one_pos one_pos one_pos hA1 hf1 hf16
    simp only [div_one] at hb hr' ⊢
    rw [← hr']
    congr 1
    linarith
  · obtain ⟨A1, hA1, hx, hr'⟩ := exercise_3_1_ratio hB2 hr
    refine ⟨A1, hA1, by rwa [div_one], ?_⟩
    have hb := exercise_3_1_bias_end 
      (f := fun k : ℝ => k ^ (1 / 2 : ℝ) + k ^ (1 / 4 : ℝ)) (K0 := 1) (K1 := 16)
      (L0 := 1) (L1 := 1) (A0 := 1) one_pos (by norm_num) one_pos one_pos one_pos hA1 hf1 hf16
    simp only [div_one] at hb hr' ⊢
    rw [← hr']
    congr 1
    linarith

/-! ### Exercise 3.2 -/

/-- Acemoglu, Exercise 3.2, MS p. 127: if workers are paid a share `β` of output (Exercise 2.13(2))
the measured factor shares are `(1 − β, β)`; with true competitive-equivalent shares
`α_K + α_L = 1` (Euler) and (3.1) `g = x + α_K g_K + α_L g_L`, the measured residual
`x̂ = g − (1 − β) g_K − β g_L` errs by `(α_L − β)(g_L − g_K)`. -/
theorem exercise_3_2 {g gK gL x αK αL β : ℝ} (h31 : g = x + αK * gK + αL * gL)
    (heuler : αK + αL = 1) :
    (g - (1 - β) * gK - β * gL) - x = (αL - β) * (gL - gK) := by
  rw [h31]
  linear_combination (gK) * heuler

/-- A Cobb–Douglas instance of Exercise 3.2: with `F = K^{1/3} L^{2/3}` the true shares are
`1/3, 2/3` (Ch 2's `example_2_2_shares`); with `β = 1/2`, `g_K = 0.03`, `g_L = 0.01` the measured
residual is biased by `−1/300 ≠ 0`. -/
theorem exercise_3_2_cobbDouglas {K L g x : ℝ} (hK : 0 < K) (hL : 0 < L)
    (h31 : g = x + deriv (fun K' => K' ^ (1 / 3 : ℝ) * L ^ (1 - 1 / 3 : ℝ)) K * K /
        (K ^ (1 / 3 : ℝ) * L ^ (1 - 1 / 3 : ℝ)) * 0.03 +
      deriv (fun L' => K ^ (1 / 3 : ℝ) * L' ^ (1 - 1 / 3 : ℝ)) L * L /
        (K ^ (1 / 3 : ℝ) * L ^ (1 - 1 / 3 : ℝ)) * 0.01) :
    (g - (1 - 1 / 2) * 0.03 - 1 / 2 * 0.01) - x = -1 / 300 := by
  obtain ⟨h1, h2⟩ := Acemoglu.Solow.example_2_2_shares (α := 1 / 3) (by norm_num) (by norm_num)
    hK hL
  rw [h1, h2] at h31
  rw [exercise_3_2 (αK := 1 / 3) (αL := 1 - 1 / 3) h31 (by norm_num)]
  norm_num

/-! ### Exercise 3.8 -/

/-- Acemoglu, Exercise 3.8, MS p. 127: growth accounting for the augmented model
`Y = F(K, H, A L)` (3.13). With `R = F_1`, `w_H = F_2`, `w = ∂Y/∂L = A F_3`, shares
`α_K = RK/Y`, `α_H = w_H H/Y`, `α_L = wL/Y`, the technology contribution is `x = α_L Ȧ/A` and
`x = g − α_K g_K − α_H g_H − α_L g_L`. -/
theorem exercise_3_8 {F : ℝ → ℝ → ℝ → ℝ} {D : ℝ × ℝ × ℝ →L[ℝ] ℝ} {K H L A : ℝ → ℝ}
    {Kd Hd Ld Ad t R wH w : ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) D (K t, H t, A t * L t))
    (hK : HasDerivAt K Kd t) (hH : HasDerivAt H Hd t) (hL : HasDerivAt L Ld t)
    (hA : HasDerivAt A Ad t) (hK0 : K t ≠ 0) (hH0 : H t ≠ 0) (hL0 : L t ≠ 0) (hA0 : A t ≠ 0)
    (hR : R = D (1, 0, 0)) (hwH : wH = D (0, 1, 0)) (hw : w = A t * D (0, 0, 1)) :
    ∃ Yd, HasDerivAt (fun u => F (K u) (H u) (A u * L u)) Yd t ∧
      L t * D (0, 0, 1) * A t / F (K t) (H t) (A t * L t) * (Ad / A t) =
        Yd / F (K t) (H t) (A t * L t) - R * K t / F (K t) (H t) (A t * L t) * (Kd / K t) -
          wH * H t / F (K t) (H t) (A t * L t) * (Hd / H t) -
          w * L t / F (K t) (H t) (A t * L t) * (Ld / L t) := by
  have hp : HasDerivAt (fun u => (K u, H u, A u * L u)) (Kd, Hd, Ad * L t + A t * Ld) t :=
    hK.prodMk (hH.prodMk (hA.mul hL))
  have hc := hF.comp_hasDerivAt t hp
  refine ⟨_, hc, ?_⟩
  rw [growthAcct_clm_apply3 D Kd Hd, hR, hwH, hw]
  field_simp
  ring

end GrowthAccounting

end Acemoglu.SolowData
