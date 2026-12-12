/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import Solow1956
import AKMMSolow
import AcemogluSolow.ScalarStability

/-!
# Cobb–Douglas dynamics, the elasticity of substitution and CES (Acemoglu §2.5)

Acemoglu, *Introduction to Modern Economic Growth*, §2.5, MS pp. 60–64, and Exercises 2.9, 2.16,
2.17.

* Example 2.2: steady state `example_2_2_steady_state`, `example_2_2_steady_state_eq`, its
  comparative statics `example_2_2_comparative`; corrected
  closed form `example_2_2` / `example_2_2_solution` and the misprint `example_2_2_printed_false`
  (`sA/δ` for `sA/(n+δ)`); `k*` increasing in `α` iff `sA > n + δ`: `example_2_2_alpha`,
  `example_2_2_alpha_printed_false`; convergence rate `(1-α)(n+δ)`: `example_2_2_gap`; constant
  shares `example_2_2_shares`.
* (2.36): `equation_2_36` (definition of `σ`), `equation_2_36_power`, Cobb–Douglas `σ = 1`:
  `equation_2_36_cobbDouglas`.
* Example 2.3 (CES (2.37), `cesProduction`): marginal products `ces_hasDerivAt_K`,
  `ces_hasDerivAt_L`; `σ` is the elasticity: `example_2_3_sigma`; limits `σ → 1` (Cobb–Douglas)
  `example_2_3_limit_one`, `σ → ∞` (linear) `example_2_3_limit_top`, `σ → 0` (Leontief
  `min(A_K K, A_L L)`) `example_2_3_limit_zero`; the printed Leontief limit with weights is false:
  `example_2_3_leontief_printed_false`.
* Exercise 2.9: `exercise_2_9`. Exercise 2.16: `exercise_2_16_1`, `exercise_2_16_3`,
  `exercise_2_16_4`. Exercise 2.17: corrected `exercise_2_17`, `exercise_2_17_printed_false`.
-/

namespace Acemoglu.Solow

open Filter Topology Set
open Solow1956.SolowSwan.CobbDouglas

section CobbDouglasDynamics

/-- Acemoglu, Example 2.2, MS p. 62: with `f(k) = A k^α` the unique positive steady state of
`k̇ = s A k^α - (n + δ) k` is `k* = (sA/(n + δ))^{1/(1-α)}`. Reuses EconomicGrowth
`existsUnique_positive_steadyState` (with `b = sA`, `m = n + δ`). -/
theorem example_2_2_steady_state {s A n δ α : ℝ} (hs : 0 < s) (hA : 0 < A) (hm : 0 < n + δ)
    (hα : α < 1) :
    ∃! k : ℝ, 0 < k ∧ s * A * k ^ α - (n + δ) * k = 0 := by
  have := existsUnique_positive_steadyState (mul_pos hs hA) hm hα
  simpa [rate] using this

theorem example_2_2_steady_state_eq (s A n δ α : ℝ) :
    steadyState (s * A) (n + δ) α = (s * A / (n + δ)) ^ (1 / (1 - α)) := by
  rw [steadyState, one_div]

/-- Acemoglu, Example 2.2, MS p. 62: `k* = (sA/(n+δ))^{1/(1-α)}` is increasing in `s` and `A` and
decreasing in `n` and `δ`. Reuses EconomicGrowth `steadyState_strictMono_investment` and
`steadyState_strictAnti_dilution`. -/
theorem example_2_2_comparative {s A n δ α : ℝ} (hs : 0 < s) (hA : 0 < A) (hm : 0 < n + δ)
    (hα : α < 1) :
    (∀ s', s < s' → steadyState (s * A) (n + δ) α < steadyState (s' * A) (n + δ) α) ∧
      (∀ A', A < A' → steadyState (s * A) (n + δ) α < steadyState (s * A') (n + δ) α) ∧
      (∀ n', n < n' → steadyState (s * A) (n' + δ) α < steadyState (s * A) (n + δ) α) ∧
      (∀ δ', δ < δ' → steadyState (s * A) (n + δ') α < steadyState (s * A) (n + δ) α) := by
  have hb := mul_pos hs hA
  refine ⟨fun s' hs' => steadyState_strictMono_investment hb
      (mul_lt_mul_of_pos_right hs' hA) hm hα,
    fun A' hA' => steadyState_strictMono_investment hb (mul_lt_mul_of_pos_left hA' hs) hm hα,
    fun n' hn' => steadyState_strictAnti_dilution hb hm (by linarith) hα,
    fun δ' hδ' => steadyState_strictAnti_dilution hb hm (by linarith) hα⟩

/-- Acemoglu, Example 2.2, MS p. 62, closed form (corrected): every positive solution of
`k̇ = s A k^α - (n + δ) k` is
`k(t) = [sA/(n+δ) + (k(0)^{1-α} - sA/(n+δ)) e^{-(1-α)(n+δ)t}]^{1/(1-α)}`. The book prints `sA/δ`
in place of the second `sA/(n+δ)` (`example_2_2_printed_false`). Reuses EconomicGrowth
`solution_eq_path`. -/
theorem example_2_2 {s A n δ α : ℝ} (hm : 0 < n + δ) (hα : α < 1) {k : ℝ → ℝ}
    (hk : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * A * k t ^ α - (n + δ) * k t) t) {t : ℝ} (ht : 0 ≤ t) :
    k t = (s * A / (n + δ) + (k 0 ^ (1 - α) - s * A / (n + δ)) *
      Real.exp (-((1 - α) * (n + δ)) * t)) ^ (1 / (1 - α)) := by
  rw [solution_eq_path hm hα ht hk (fun u hu => hd u hu), path, transformedPath, one_div]

/-- The corrected closed form of Example 2.2 exists: from any `k(0) > 0` it is a positive
solution and converges to `k*`. Reuses EconomicGrowth `positive_dynamics`. -/
theorem example_2_2_solution {s A n δ α k0 : ℝ} (hs : 0 < s) (hA : 0 < A) (hm : 0 < n + δ)
    (hα0 : 0 < α) (hα : α < 1) (hk0 : 0 < k0) :
    path (s * A) (n + δ) α k0 0 = k0 ∧
      (∀ t, 0 ≤ t → 0 < path (s * A) (n + δ) α k0 t ∧
        HasDerivAt (path (s * A) (n + δ) α k0)
          (s * A * path (s * A) (n + δ) α k0 t ^ α - (n + δ) * path (s * A) (n + δ) α k0 t) t) ∧
      Tendsto (path (s * A) (n + δ) α k0) atTop (𝓝 ((s * A / (n + δ)) ^ (1 / (1 - α)))) := by
  obtain ⟨⟨h0, hpos⟩, hlim, _⟩ := positive_dynamics (mul_pos hs hA) hm hα0 hα hk0
  refine ⟨h0, fun t ht => hpos t ht, ?_⟩
  rw [← example_2_2_steady_state_eq]
  exact hlim

/-- Acemoglu, Example 2.2, MS p. 62: the printed closed form
`k(t) = [sA/(n+δ) + (k(0)^{1-α} - sA/δ) e^{-(1-α)(n+δ)t}]^{1/(1-α)}` is false: with `s = A = 1`,
`α = 1/2`, `n = δ = 1`, `k(0) = 1`, the actual solution starts at `1` but the printed formula gives
`1/4` at `t = 0`. -/
theorem example_2_2_printed_false :
    ¬ ∀ (s A n δ α : ℝ) (k : ℝ → ℝ), 0 < s → 0 < A → 0 < n → 0 < δ → 0 < α → α < 1 →
      (∀ t, 0 ≤ t → 0 < k t) →
      (∀ t, 0 ≤ t → HasDerivAt k (s * A * k t ^ α - (n + δ) * k t) t) →
      ∀ t, 0 ≤ t → k t = (s * A / (n + δ) + (k 0 ^ (1 - α) - s * A / δ) *
        Real.exp (-((1 - α) * (n + δ)) * t)) ^ (1 / (1 - α)) := by
  intro h
  obtain ⟨h0, hpos, _⟩ := example_2_2_solution (s := 1) (A := 1) (n := 1) (δ := 1) (α := 1 / 2)
    (k0 := 1) one_pos one_pos (by norm_num) (by norm_num) (by norm_num) one_pos
  have := h 1 1 1 1 (1 / 2) _ one_pos one_pos one_pos one_pos (by norm_num) (by norm_num)
    (fun t ht => (hpos t ht).1) (fun t ht => (hpos t ht).2) 0 le_rfl
  rw [h0] at this
  norm_num at this

/-- Acemoglu, Example 2.2, MS p. 62 (corrected): `k*(α) = (sA/(n+δ))^{1/(1-α)}` is strictly
increasing in `α ∈ (0, 1)` when `sA > n + δ`, and strictly decreasing when `sA < n + δ`. -/
theorem example_2_2_alpha {s A n δ : ℝ} (hm : 0 < n + δ) :
    (n + δ < s * A → StrictMonoOn (fun α : ℝ => (s * A / (n + δ)) ^ (1 / (1 - α))) (Iio 1)) ∧
      (0 < s * A → s * A < n + δ →
        StrictAntiOn (fun α : ℝ => (s * A / (n + δ)) ^ (1 / (1 - α))) (Iio 1)) := by
  have hexp : ∀ a b : ℝ, a < 1 → b < 1 → a < b → 1 / (1 - a) < 1 / (1 - b) := by
    intro a b _ hb hab
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  constructor
  · intro hgt a ha b hb hab
    have hr : 1 < s * A / (n + δ) := (one_lt_div hm).mpr hgt
    exact Real.rpow_lt_rpow_of_exponent_lt hr (hexp a b (mem_Iio.mp ha) (mem_Iio.mp hb) hab)
  · intro hpos hlt a ha b hb hab
    have hr0 : 0 < s * A / (n + δ) := div_pos hpos hm
    have hr1 : s * A / (n + δ) < 1 := (div_lt_one hm).mpr hlt
    exact Real.rpow_lt_rpow_of_exponent_gt hr0 hr1
      (hexp a b (mem_Iio.mp ha) (mem_Iio.mp hb) hab)

/-- Acemoglu, Example 2.2, MS p. 62: the printed claim "`k*` is increasing in `α`" fails without
`sA > n + δ`: for `s = A = 1`, `n + δ = 2`, `k*(1/2) < k*(1/4)`. -/
theorem example_2_2_alpha_printed_false :
    ¬ ∀ s A n δ : ℝ, 0 < s → 0 < A → 0 < n + δ →
      StrictMonoOn (fun α : ℝ => (s * A / (n + δ)) ^ (1 / (1 - α))) (Ioo 0 1) := by
  intro h
  have hmono := h 1 1 1 1 one_pos one_pos (by norm_num)
  have hanti := (example_2_2_alpha (s := 1) (A := 1) (n := 1) (δ := 1) (by norm_num)).2
    (by norm_num) (by norm_num)
  have h1 := hmono (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (by norm_num)
  have h2 := hanti (show (1 / 4 : ℝ) ∈ Iio (1 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) ∈ Iio (1 : ℝ) by norm_num) (by norm_num)
  linarith

/-- Acemoglu, Example 2.2, MS p. 62: in the transformed variable `x = k^{1-α}` the gap to the
steady state closes at the exponential rate `(1 - α)(n + δ)`:
`x(t) - x* = (x(0) - x*) e^{-(1-α)(n+δ)t}`. Reuses EconomicGrowth `path_power_gap`. -/
theorem example_2_2_gap {s A n δ α : ℝ} (hs : 0 < s) (hA : 0 < A) (hm : 0 < n + δ)
    (hα : α < 1) {k : ℝ → ℝ} (hk : ∀ t, 0 ≤ t → 0 < k t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt k (s * A * k t ^ α - (n + δ) * k t) t) {t : ℝ} (ht : 0 ≤ t) :
    k t ^ (1 - α) - s * A / (n + δ) =
      (k 0 ^ (1 - α) - s * A / (n + δ)) * Real.exp (-((1 - α) * (n + δ)) * t) := by
  have h := path_power_gap (mul_pos hs hA) hm hα (hk 0 le_rfl) ht
  rw [steadyState_power (mul_pos hs hA) hm hα] at h
  rw [solution_eq_path hm hα ht hk (fun u hu => hd u hu)]
  exact h

/-- Acemoglu, Example 2.2, MS p. 62: with Cobb–Douglas technology and competitive factor markets
the factor shares are constant: `F_K K / Y = α` and `F_L L / Y = 1 - α` (here in effective-labour
form). Reuses AKMM `solow_cobbDouglas_shares`. -/
theorem example_2_2_shares {α K L : ℝ} (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K) (hL : 0 < L) :
    deriv (fun K' => K' ^ α * L ^ (1 - α)) K * K / (K ^ α * L ^ (1 - α)) = α ∧
      deriv (fun L' => K ^ α * L' ^ (1 - α)) L * L / (K ^ α * L ^ (1 - α)) = 1 - α :=
  AKMM.Solow.solow_cobbDouglas_shares hα hα1 hK hL

end CobbDouglasDynamics

section ElasticityCES

/-- Acemoglu, (2.36), MS p. 61: the elasticity of substitution
`σ = -[∂ ln(F_K/F_L) / ∂ ln(K/L)]⁻¹`, for a homothetic `F` whose ratio of marginal products is
`ratio (K/L)`. -/
noncomputable def equation_2_36 (ratio : ℝ → ℝ) (κ : ℝ) : ℝ :=
  -(deriv (fun u => Real.log (ratio (Real.exp u))) (Real.log κ))⁻¹

/-- If `F_K/F_L = c κ^e` then `σ = -1/e`. -/
theorem equation_2_36_power {c e κ : ℝ} (hc : 0 < c) :
    equation_2_36 (fun κ => c * κ ^ e) κ = -e⁻¹ := by
  have hfun : (fun u => Real.log (c * Real.exp u ^ e)) = fun u => Real.log c + e * u := by
    funext u
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos (Real.exp_pos u) e).ne',
      Real.log_rpow (Real.exp_pos u), Real.log_exp]
  have hd : deriv (fun u => Real.log c + e * u) (Real.log κ) = e := by
    have h := (((hasDerivAt_id (Real.log κ)).const_mul e).const_add (Real.log c)).deriv
    simp only [id, mul_one] at h
    exact h
  simp only [equation_2_36]
  rw [hfun, hd]

/-- Marginal products of `F(K, L) = A K^α L^{1-α}`. -/
theorem cobbDouglas_hasDerivAt_K {A α K L : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K => A * K ^ α * L ^ (1 - α)) (A * (α * K ^ (α - 1)) * L ^ (1 - α)) K :=
  ((Real.hasDerivAt_rpow_const (Or.inl hK.ne')).const_mul A).mul_const _

theorem cobbDouglas_hasDerivAt_L {A α K L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun L => A * K ^ α * L ^ (1 - α)) (A * K ^ α * ((1 - α) * L ^ (1 - α - 1))) L :=
  (Real.hasDerivAt_rpow_const (Or.inl hL.ne')).const_mul _

/-- Acemoglu, (2.36) and Example 2.2, MS p. 61: for Cobb–Douglas `F_K/F_L = (α/(1-α)) (K/L)⁻¹`,
hence `σ = 1`. -/
theorem equation_2_36_cobbDouglas {A α K L : ℝ} (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1)
    (hK : 0 < K) (hL : 0 < L) :
    deriv (fun K => A * K ^ α * L ^ (1 - α)) K / deriv (fun L => A * K ^ α * L ^ (1 - α)) L =
      α / (1 - α) * (K / L) ^ (-1 : ℝ) ∧
      equation_2_36 (fun κ => α / (1 - α) * κ ^ (-1 : ℝ)) (K / L) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [(cobbDouglas_hasDerivAt_K (A := A) (α := α) (L := L) hK).deriv,
      (cobbDouglas_hasDerivAt_L (A := A) (α := α) (K := K) hL).deriv]
    have h1 : K ^ (α - 1) = K ^ α / K := Real.rpow_sub_one hK.ne' α
    have h2 : L ^ (1 - α - 1) = L ^ (1 - α) / L := Real.rpow_sub_one hL.ne' (1 - α)
    have h3 : (K / L) ^ (-1 : ℝ) = L / K := by rw [Real.rpow_neg_one, inv_div]
    have hKa : 0 < K ^ α := Real.rpow_pos_of_pos hK α
    have hLa : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL (1 - α)
    have h1a : (1 - α) ≠ 0 := by linarith
    rw [h1, h2, h3]
    field_simp
  · rw [equation_2_36_power (div_pos hα (by linarith))]
    norm_num

/-- Acemoglu, (2.37), MS p. 63: the CES production function
`F = A_H [γ (A_K K)^{(σ-1)/σ} + (1-γ) (A_L L)^{(σ-1)/σ}]^{σ/(σ-1)}`. -/
noncomputable def cesProduction (AH AK AL γ σ K L : ℝ) : ℝ :=
  AH * (γ * (AK * K) ^ ((σ - 1) / σ) + (1 - γ) * (AL * L) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

theorem ces_exponent_inv {σ : ℝ} : σ / (σ - 1) = ((σ - 1) / σ)⁻¹ := (inv_div _ _).symm

/-- The CES aggregate inside the brackets is positive. -/
theorem ces_inner_pos {AK AL γ r K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hK : 0 < K) (hL : 0 < L) :
    0 < γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r := by
  have := Real.rpow_pos_of_pos (mul_pos hAK hK) r
  have := Real.rpow_pos_of_pos (mul_pos hAL hL) r
  have : 0 < 1 - γ := by linarith
  positivity

/-- The marginal product of capital of the CES function:
`F_K = A_H γ A_K (A_K K)^{r-1} B^{q-1}` with `r = (σ-1)/σ`, `q = σ/(σ-1)`. -/
theorem ces_hasDerivAt_K {AH AK AL γ σ K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun K => cesProduction AH AK AL γ σ K L)
      (AH * γ * AK * (AK * K) ^ ((σ - 1) / σ - 1) *
        (γ * (AK * K) ^ ((σ - 1) / σ) + (1 - γ) * (AL * L) ^ ((σ - 1) / σ)) ^
          (σ / (σ - 1) - 1)) K := by
  set r := (σ - 1) / σ
  have hB := ces_inner_pos (r := r) hAK hAL hγ hγ1 hK hL
  have hin : HasDerivAt (fun K => γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r)
      (γ * (AK * r * (AK * K) ^ (r - 1))) K := by
    have h1 := ((hasDerivAt_id K).const_mul AK).rpow_const (p := r)
      (Or.inl (mul_pos hAK hK).ne')
    simp only [id, mul_one] at h1
    exact (h1.const_mul γ).add_const _
  have hout := (hin.rpow_const (p := σ / (σ - 1)) (Or.inl hB.ne')).const_mul AH
  refine hout.congr_deriv ?_
  have hrq : r * (σ / (σ - 1)) = 1 := by
    have : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
    simp only [r]
    field_simp
  calc AH * (γ * (AK * r * (AK * K) ^ (r - 1)) * (σ / (σ - 1)) *
        (γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r) ^ (σ / (σ - 1) - 1))
      = AH * γ * AK * (AK * K) ^ (r - 1) * (r * (σ / (σ - 1))) *
        (γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r) ^ (σ / (σ - 1) - 1) := by ring
    _ = _ := by rw [hrq, mul_one]

/-- The marginal product of labour of the CES function. -/
theorem ces_hasDerivAt_L {AH AK AL γ σ K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun L => cesProduction AH AK AL γ σ K L)
      (AH * (1 - γ) * AL * (AL * L) ^ ((σ - 1) / σ - 1) *
        (γ * (AK * K) ^ ((σ - 1) / σ) + (1 - γ) * (AL * L) ^ ((σ - 1) / σ)) ^
          (σ / (σ - 1) - 1)) L := by
  set r := (σ - 1) / σ
  have hB := ces_inner_pos (r := r) hAK hAL hγ hγ1 hK hL
  have hin : HasDerivAt (fun L => γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r)
      ((1 - γ) * (AL * r * (AL * L) ^ (r - 1))) L := by
    have h1 := ((hasDerivAt_id L).const_mul AL).rpow_const (p := r)
      (Or.inl (mul_pos hAL hL).ne')
    simp only [id, mul_one] at h1
    exact (h1.const_mul (1 - γ)).const_add _
  have hout := (hin.rpow_const (p := σ / (σ - 1)) (Or.inl hB.ne')).const_mul AH
  refine hout.congr_deriv ?_
  have hrq : r * (σ / (σ - 1)) = 1 := by
    have : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
    simp only [r]
    field_simp
  calc AH * ((1 - γ) * (AL * r * (AL * L) ^ (r - 1)) * (σ / (σ - 1)) *
        (γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r) ^ (σ / (σ - 1) - 1))
      = AH * (1 - γ) * AL * (AL * L) ^ (r - 1) * (r * (σ / (σ - 1))) *
        (γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r) ^ (σ / (σ - 1) - 1) := by ring
    _ = _ := by rw [hrq, mul_one]

/-- Acemoglu, Example 2.3, MS p. 63: for CES, `F_K/F_L = c (K/L)^{-1/σ}` with
`c = γ A_K A_K^{-1/σ} / ((1-γ) A_L A_L^{-1/σ})`, so by (2.36) the elasticity of substitution is the
constant `σ`. -/
theorem example_2_3_sigma {AH AK AL γ σ K L : ℝ} (hAH : 0 < AH) (hAK : 0 < AK) (hAL : 0 < AL)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hK : 0 < K) (hL : 0 < L) :
    deriv (fun K => cesProduction AH AK AL γ σ K L) K /
        deriv (fun L => cesProduction AH AK AL γ σ K L) L =
      γ * AK * AK ^ ((σ - 1) / σ - 1) / ((1 - γ) * AL * AL ^ ((σ - 1) / σ - 1)) *
        (K / L) ^ ((σ - 1) / σ - 1) ∧
      equation_2_36 (fun κ => γ * AK * AK ^ ((σ - 1) / σ - 1) /
        ((1 - γ) * AL * AL ^ ((σ - 1) / σ - 1)) * κ ^ ((σ - 1) / σ - 1)) (K / L) = σ := by
  set r := (σ - 1) / σ with hr
  clear_value r
  have hc : 0 < γ * AK * AK ^ (r - 1) / ((1 - γ) * AL * AL ^ (r - 1)) := by
    have := Real.rpow_pos_of_pos hAK (r - 1)
    have := Real.rpow_pos_of_pos hAL (r - 1)
    have : 0 < 1 - γ := by linarith
    positivity
  refine ⟨?_, ?_⟩
  · rw [(ces_hasDerivAt_K (AH := AH) hAK hAL hγ hγ1 hσ hσ1 hK hL).deriv,
      (ces_hasDerivAt_L (AH := AH) hAK hAL hγ hγ1 hσ hσ1 hK hL).deriv, ← hr]
    have hB := ces_inner_pos (r := r) hAK hAL hγ hγ1 hK hL
    have hBq := Real.rpow_pos_of_pos hB (σ / (σ - 1) - 1)
    set Bq := (γ * (AK * K) ^ r + (1 - γ) * (AL * L) ^ r) ^ (σ / (σ - 1) - 1)
    clear_value Bq
    rw [Real.mul_rpow (z := r - 1) hAK.le hK.le, Real.mul_rpow (z := r - 1) hAL.le hL.le,
      Real.div_rpow hK.le hL.le]
    have := Real.rpow_pos_of_pos hAK (r - 1)
    have := Real.rpow_pos_of_pos hAL (r - 1)
    have := Real.rpow_pos_of_pos hK (r - 1)
    have := Real.rpow_pos_of_pos hL (r - 1)
    have : (1 - γ) ≠ 0 := by linarith
    field_simp
  · rw [equation_2_36_power hc]
    have : r - 1 = -σ⁻¹ := by
      rw [hr]
      field_simp
      ring
    rw [this, neg_inv, neg_neg, inv_inv]

/-- The CES aggregator `G_t(X, Y) = (γ X^t + (1-γ) Y^t)^{1/t}` (so that
`F = A_H G_{(σ-1)/σ}(A_K K, A_L L)`). -/
noncomputable def cesMean (γ X Y t : ℝ) : ℝ := (γ * X ^ t + (1 - γ) * Y ^ t) ^ t⁻¹

theorem cesProduction_eq_cesMean (AH AK AL γ σ K L : ℝ) :
    cesProduction AH AK AL γ σ K L = AH * cesMean γ (AK * K) (AL * L) ((σ - 1) / σ) := by
  rw [cesProduction, cesMean, ces_exponent_inv]

/-- `G_t → X^γ Y^{1-γ}` as `t → 0`. -/
theorem cesMean_tendsto_zero {γ X Y : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hX : 0 < X) (hY : 0 < Y) :
    Tendsto (cesMean γ X Y) (𝓝[≠] 0) (𝓝 (X ^ γ * Y ^ (1 - γ))) := by
  set a := Real.log X
  set b := Real.log Y
  set g := fun t => γ * Real.exp (a * t) + (1 - γ) * Real.exp (b * t) with hg
  have hgpos : ∀ t, 0 < g t := fun t => by
    have : 0 < 1 - γ := by linarith
    positivity
  have hg0 : g 0 = 1 := by simp [g]
  have hgd : HasDerivAt g (γ * a + (1 - γ) * b) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul a).exp.const_mul γ).add
      (((hasDerivAt_id (0 : ℝ)).const_mul b).exp.const_mul (1 - γ))
    refine h1.congr_deriv ?_
    simp
  have hhd : HasDerivAt (fun t => Real.log (g t)) (γ * a + (1 - γ) * b) 0 := by
    have := hgd.log (by rw [hg0]; exact one_ne_zero)
    rwa [hg0, div_one] at this
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hhd
  simp only [zero_add, hg0, Real.log_one, sub_zero, smul_eq_mul] at hslope
  have hexp := (Real.continuous_exp.tendsto _).comp hslope
  have hlim : Real.exp (γ * a + (1 - γ) * b) = X ^ γ * Y ^ (1 - γ) := by
    rw [Real.exp_add, Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hY, mul_comm γ,
      mul_comm (1 - γ)]
  rw [← hlim]
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, cesMean]
  have e : γ * X ^ t + (1 - γ) * Y ^ t = g t := by
    simp only [g, a, b, Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hY]
  rw [e, Real.rpow_def_of_pos (hgpos t), mul_comm]

/-- Acemoglu, Example 2.3, MS p. 63: as `σ → 1` the CES function converges to the Cobb–Douglas
function `A_H (A_K K)^γ (A_L L)^{1-γ}`. -/
theorem example_2_3_limit_one {AH AK AL γ K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hK : 0 < K) (hL : 0 < L) :
    Tendsto (fun σ => cesProduction AH AK AL γ σ K L) (𝓝[≠] 1)
      (𝓝 (AH * ((AK * K) ^ γ * (AL * L) ^ (1 - γ)))) := by
  have hr : Tendsto (fun σ : ℝ => (σ - 1) / σ) (𝓝[≠] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : ContinuousAt (fun σ : ℝ => (σ - 1) / σ) 1 :=
        (continuousAt_id.sub continuousAt_const).div continuousAt_id one_ne_zero
      have h := this.tendsto
      simp only [sub_self, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with σ h1 h2
      exact div_ne_zero (sub_ne_zero.mpr h1) (ne_of_gt h2)
  have := ((cesMean_tendsto_zero hγ hγ1 (mul_pos hAK hK) (mul_pos hAL hL)).comp hr).const_mul AH
  refine this.congr fun σ => ?_
  simp [cesProduction_eq_cesMean]

/-- Acemoglu, Example 2.3, MS p. 63: as `σ → ∞` the CES function becomes linear,
`A_H (γ A_K K + (1-γ) A_L L)`. -/
theorem example_2_3_limit_top {AH AK AL γ K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hK : 0 < K) (hL : 0 < L) :
    Tendsto (fun σ => cesProduction AH AK AL γ σ K L) atTop
      (𝓝 (AH * (γ * (AK * K) + (1 - γ) * (AL * L)))) := by
  have hr : Tendsto (fun σ : ℝ => (σ - 1) / σ) atTop (𝓝 1) := by
    have h : Tendsto (fun σ : ℝ => 1 - σ⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    field_simp
  have hX := (tendsto_const_nhds (x := AK * K)).rpow hr (Or.inl (mul_pos hAK hK).ne')
  have hY := (tendsto_const_nhds (x := AL * L)).rpow hr (Or.inl (mul_pos hAL hL).ne')
  have hB := (hX.const_mul γ).add (hY.const_mul (1 - γ))
  rw [Real.rpow_one, Real.rpow_one] at hB
  have hq : Tendsto (fun σ : ℝ => ((σ - 1) / σ)⁻¹) atTop (𝓝 1) := by
    have := hr.inv₀ one_ne_zero
    rwa [inv_one] at this
  have hpos : γ * (AK * K) + (1 - γ) * (AL * L) ≠ 0 := by
    have := mul_pos hAK hK
    have := mul_pos hAL hL
    have : 0 < 1 - γ := by linarith
    positivity
  have := (hB.rpow hq (Or.inl hpos)).const_mul AH
  rw [Real.rpow_one] at this
  refine this.congr fun σ => ?_
  simp [cesProduction_eq_cesMean, cesMean]

/-- `G_t → min(X, Y)` as `t → -∞`. -/
theorem cesMean_tendsto_atBot {γ X Y : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hX : 0 < X)
    (hY : 0 < Y) : Tendsto (cesMean γ X Y) atBot (𝓝 (min X Y)) := by
  set m := min X Y with hm
  have hmpos : 0 < m := lt_min hX hY
  set c := min γ (1 - γ) with hc
  have hcpos : 0 < c := lt_min hγ (by linarith)
  have hupper : Tendsto (fun t : ℝ => c ^ t⁻¹ * m) atBot (𝓝 m) := by
    have h := (tendsto_const_nhds (x := c)).rpow tendsto_inv_atBot_zero (Or.inl hcpos.ne')
    rw [Real.rpow_zero] at h
    simpa using h.mul_const m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    have hB : γ * X ^ t + (1 - γ) * Y ^ t ≤ m ^ t := by
      have h1 : X ^ t ≤ m ^ t := Real.rpow_le_rpow_of_nonpos hmpos (min_le_left X Y) ht.le
      have h2 : Y ^ t ≤ m ^ t := Real.rpow_le_rpow_of_nonpos hmpos (min_le_right X Y) ht.le
      have : 0 < 1 - γ := by linarith
      nlinarith
    have hBpos : 0 < γ * X ^ t + (1 - γ) * Y ^ t := by
      have := Real.rpow_pos_of_pos hX t
      have := Real.rpow_pos_of_pos hY t
      have : 0 < 1 - γ := by linarith
      positivity
    have := Real.rpow_le_rpow_of_nonpos hBpos hB (inv_nonpos.mpr ht.le)
    rwa [Real.rpow_rpow_inv hmpos.le ht.ne] at this
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    have hmt : 0 < m ^ t := Real.rpow_pos_of_pos hmpos t
    have hB : c * m ^ t ≤ γ * X ^ t + (1 - γ) * Y ^ t := by
      have hXt := Real.rpow_pos_of_pos hX t
      have hYt := Real.rpow_pos_of_pos hY t
      have h1γ : 0 < 1 - γ := by linarith
      rcases min_choice X Y with h | h
      · rw [hm, h]
        have := mul_le_mul_of_nonneg_right (min_le_left γ (1 - γ)) hXt.le
        nlinarith
      · rw [hm, h]
        have := mul_le_mul_of_nonneg_right (min_le_right γ (1 - γ)) hYt.le
        nlinarith
    have hcm : 0 < c * m ^ t := mul_pos hcpos hmt
    have := Real.rpow_le_rpow_of_nonpos hcm hB (inv_nonpos.mpr ht.le)
    rw [Real.mul_rpow hcpos.le hmt.le, Real.rpow_rpow_inv hmpos.le ht.ne] at this
    exact this

/-- Acemoglu, Example 2.3, MS p. 63 (corrected): as `σ → 0` the CES function converges to the
Leontief function `A_H min(A_K K, A_L L)`; the distribution weights `γ, 1-γ` disappear in the
limit. -/
theorem example_2_3_limit_zero {AH AK AL γ K L : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hK : 0 < K) (hL : 0 < L) :
    Tendsto (fun σ => cesProduction AH AK AL γ σ K L) (𝓝[>] 0)
      (𝓝 (AH * min (AK * K) (AL * L))) := by
  have hr : Tendsto (fun σ : ℝ => (σ - 1) / σ) (𝓝[>] 0) atBot := by
    have h : Tendsto (fun σ : ℝ => 1 + -σ⁻¹) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have : σ ≠ 0 := ne_of_gt hσ
    field_simp
    ring
  have := ((cesMean_tendsto_atBot hγ hγ1 (mul_pos hAK hK) (mul_pos hAL hL)).comp hr).const_mul AH
  refine this.congr fun σ => ?_
  simp [cesProduction_eq_cesMean]

/-- Acemoglu, Example 2.3, MS p. 63: the printed Leontief limit
`A_H min(γ A_K K, (1-γ) A_L L)` is false: with all productivities, inputs and `A_H` equal to `1` and
`γ = 1/2`, the CES function equals `1` for every `σ`, while the printed limit is `1/2`. -/
theorem example_2_3_leontief_printed_false :
    ¬ ∀ AH AK AL γ K L : ℝ, 0 < AH → 0 < AK → 0 < AL → 0 < γ → γ < 1 → 0 < K → 0 < L →
      Tendsto (fun σ => cesProduction AH AK AL γ σ K L) (𝓝[>] 0)
        (𝓝 (AH * min (γ * AK * K) ((1 - γ) * AL * L))) := by
  intro h
  have h1 := h 1 1 1 (1 / 2) 1 1 one_pos one_pos one_pos (by norm_num) (by norm_num) one_pos
    one_pos
  have hconst : (fun σ => cesProduction 1 1 1 (1 / 2) σ 1 1) = fun _ => 1 := by
    funext σ
    simp only [cesProduction, mul_one, Real.one_rpow, one_mul]
    norm_num
  rw [hconst] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

end ElasticityCES

section CESExercises

/-- Acemoglu, Exercise 2.9, MS p. 81: with constant returns, `y = f(k)`, competitive wage
`w = f(k) - k f'(k)` (whose derivative is `-k f''(k)`), the elasticity of output per worker with
respect to the wage, `ε_{y,w} = (dy/dw)(w/y) = (f'(k)/(-k f''(k))) (w/y)`, equals the elasticity of
substitution `σ` of (2.36) (with `F_K/F_L = f'(k)/(f(k) - k f'(k))`). -/
theorem exercise_2_9 {f f' : ℝ → ℝ} {k f2 : ℝ} (hk : 0 < k)
    (hf : ∀ κ, 0 < κ → HasDerivAt f (f' κ) κ) (hf' : HasDerivAt f' f2 k) (hy : 0 < f k)
    (hmp : 0 < f' k) (hw : 0 < f k - k * f' k) (hf2 : f2 ≠ 0) :
    HasDerivAt (fun κ => f κ - κ * f' κ) (-(k * f2)) k ∧
      equation_2_36 (fun κ => f' κ / (f κ - κ * f' κ)) k =
        f' k / (-(k * f2)) * ((f k - k * f' k) / f k) := by
  have hwd : HasDerivAt (fun κ => f κ - κ * f' κ) (-(k * f2)) k := by
    refine ((hf k hk).sub ((hasDerivAt_id k).mul hf')).congr_deriv ?_
    simp only [id, one_mul]
    ring
  refine ⟨hwd, ?_⟩
  set w := f k - k * f' k with hwdef
  have hρ : HasDerivAt (fun κ => f' κ / (f κ - κ * f' κ))
      ((f2 * w - f' k * (-(k * f2))) / w ^ 2) k := hf'.div hwd hw.ne'
  have hρk : HasDerivAt (fun κ => f' κ / (f κ - κ * f' κ))
      ((f2 * w - f' k * (-(k * f2))) / w ^ 2) (Real.exp (Real.log k)) := by
    rw [Real.exp_log hk]
    exact hρ
  have hρe := hρk.comp (Real.log k) (Real.hasDerivAt_exp (Real.log k))
  have hpos : f' k / w ≠ 0 := (div_pos hmp hw).ne'
  have hlog := hρe.log (by simp only [Function.comp_apply, Real.exp_log hk]; exact hpos)
  simp only [equation_2_36]
  rw [show (fun u => Real.log (f' (Real.exp u) / (f (Real.exp u) - Real.exp u * f' (Real.exp u))))
    = fun u => Real.log (((fun κ => f' κ / (f κ - κ * f' κ)) ∘ Real.exp) u) from rfl, hlog.deriv]
  simp only [Function.comp_apply, Real.exp_log hk]
  have hk0 := hk.ne'
  have hw0 := hw.ne'
  have hmp0 := hmp.ne'
  have hy0 := hy.ne'
  have hfw : f k = w + k * f' k := by rw [hwdef]; ring
  rw [← hwdef]
  field_simp
  rw [hfw]
  have h3 : w + k * f' k ≠ 0 := by rw [← hfw]; exact hy0
  field_simp
  rw [sub_neg_eq_add, div_self h3]

/-- Bounds on the CES marginal product: `γ X^{r-1} (γ X^r + c)^{q-1}` against `γ^q`, `rq = 1`. -/
theorem ces_mp_bound {γ c X r q : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) (hX : 0 < X) (hrq : r * q = 1) :
    (0 ≤ q - 1 → γ ^ q ≤ γ * X ^ (r - 1) * (γ * X ^ r + c) ^ (q - 1)) ∧
      (q - 1 ≤ 0 → γ * X ^ (r - 1) * (γ * X ^ r + c) ^ (q - 1) ≤ γ ^ q) := by
  have hXr : 0 < X ^ r := Real.rpow_pos_of_pos hX r
  have hγX : 0 < γ * X ^ r := mul_pos hγ hXr
  have hkey : γ * X ^ (r - 1) * (γ * X ^ r) ^ (q - 1) = γ ^ q := by
    rw [Real.mul_rpow hγ.le hXr.le, ← Real.rpow_mul hX.le, Real.rpow_sub_one hγ.ne' q]
    have h1 : X ^ (r - 1) * X ^ (r * (q - 1)) = 1 := by
      rw [← Real.rpow_add hX]
      have : r - 1 + r * (q - 1) = 0 := by linear_combination hrq
      rw [this, Real.rpow_zero]
    calc γ * X ^ (r - 1) * (γ ^ q / γ * X ^ (r * (q - 1)))
        = γ ^ q * (X ^ (r - 1) * X ^ (r * (q - 1))) := by field_simp
      _ = γ ^ q := by rw [h1, mul_one]
  have hpre : 0 ≤ γ * X ^ (r - 1) := mul_nonneg hγ.le (Real.rpow_pos_of_pos hX _).le
  constructor
  · intro hq
    have := Real.rpow_le_rpow hγX.le (le_add_of_nonneg_right hc) hq
    calc γ ^ q = γ * X ^ (r - 1) * (γ * X ^ r) ^ (q - 1) := hkey.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this hpre
  · intro hq
    have := Real.rpow_le_rpow_of_nonpos hγX (le_add_of_nonneg_right hc) hq
    calc γ * X ^ (r - 1) * (γ * X ^ r + c) ^ (q - 1)
        ≤ γ * X ^ (r - 1) * (γ * X ^ r) ^ (q - 1) := mul_le_mul_of_nonneg_left this hpre
      _ = γ ^ q := hkey

theorem ces_rq {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) : (σ - 1) / σ * (σ / (σ - 1)) = 1 := by
  have : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  field_simp

/-- Acemoglu, Exercise 2.16(1), MS p. 84: the CES function (with `L = 1`) violates Assumption 2
unless `σ = 1`: for `σ > 1` the marginal product of capital is bounded below by
`A_H A_K γ^{σ/(σ-1)} > 0`, so it does not tend to `0` as `k → ∞`; for `σ < 1` it is bounded above
by the same constant, so it does not tend to `∞` as `k → 0`. -/
theorem exercise_2_16_1 {AH AK AL γ σ : ℝ} (hAH : 0 < AH) (hAK : 0 < AK) (hAL : 0 < AL)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hσ : 0 < σ) :
    (1 < σ → (∀ k, 0 < k → AH * AK * γ ^ (σ / (σ - 1)) ≤
        deriv (fun K => cesProduction AH AK AL γ σ K 1) k) ∧
      ¬ Tendsto (fun k => deriv (fun K => cesProduction AH AK AL γ σ K 1) k) atTop (𝓝 0)) ∧
    (σ < 1 → (∀ k, 0 < k → deriv (fun K => cesProduction AH AK AL γ σ K 1) k ≤
        AH * AK * γ ^ (σ / (σ - 1))) ∧
      ¬ Tendsto (fun k => deriv (fun K => cesProduction AH AK AL γ σ K 1) k) (𝓝[>] 0)
        atTop) := by
  have hb : 0 < AH * AK * γ ^ (σ / (σ - 1)) := by
    have := Real.rpow_pos_of_pos hγ (σ / (σ - 1))
    positivity
  have hc : 0 ≤ (1 - γ) * (AL * 1) ^ ((σ - 1) / σ) := by
    have := Real.rpow_pos_of_pos (mul_pos hAL one_pos) ((σ - 1) / σ)
    have : 0 < 1 - γ := by linarith
    positivity
  have hform : ∀ k, 0 < k → σ ≠ 1 → deriv (fun K => cesProduction AH AK AL γ σ K 1) k =
      AH * AK * (γ * (AK * k) ^ ((σ - 1) / σ - 1) * (γ * (AK * k) ^ ((σ - 1) / σ) +
        (1 - γ) * (AL * 1) ^ ((σ - 1) / σ)) ^ (σ / (σ - 1) - 1)) := by
    intro k hk hσ1
    rw [(ces_hasDerivAt_K (AH := AH) hAK hAL hγ hγ1 hσ hσ1 hk one_pos).deriv]
    ring
  constructor
  · intro hσ1
    have hq : 0 ≤ σ / (σ - 1) - 1 := by
      rw [div_sub_one (by linarith : σ - 1 ≠ 0)]
      exact div_nonneg (by linarith) (by linarith)
    have hlow : ∀ k, 0 < k → AH * AK * γ ^ (σ / (σ - 1)) ≤
        deriv (fun K => cesProduction AH AK AL γ σ K 1) k := by
      intro k hk
      rw [hform k hk hσ1.ne']
      have := (ces_mp_bound hγ hc (mul_pos hAK hk) (ces_rq hσ hσ1.ne')).1 hq
      exact mul_le_mul_of_nonneg_left this (by positivity)
    refine ⟨hlow, fun hlim => ?_⟩
    obtain ⟨k, hk, hk2⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hlim.eventually (gt_mem_nhds (half_pos hb)))).exists
    have := hlow k hk
    linarith
  · intro hσ1
    have hq : σ / (σ - 1) - 1 ≤ 0 := by
      rw [div_sub_one (by linarith : σ - 1 ≠ 0)]
      exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hup : ∀ k, 0 < k → deriv (fun K => cesProduction AH AK AL γ σ K 1) k ≤
        AH * AK * γ ^ (σ / (σ - 1)) := by
      intro k hk
      rw [hform k hk hσ1.ne]
      have := (ces_mp_bound hγ hc (mul_pos hAK hk) (ces_rq hσ hσ1.ne)).2 hq
      exact mul_le_mul_of_nonneg_left this (by positivity)
    refine ⟨hup, fun hlim => ?_⟩
    have hz : ∀ᶠ k : ℝ in 𝓝[>] (0 : ℝ), 0 < k := self_mem_nhdsWithin
    obtain ⟨k, hk, hk2⟩ := (hz.and
      (hlim.eventually_gt_atTop (AH * AK * γ ^ (σ / (σ - 1))))).exists
    have := hup k hk
    linarith

/-- Acemoglu, Exercise 2.16(3), MS p. 84: for `σ > 1` the CES function satisfies
`f(k) ≥ A_H γ^{σ/(σ-1)} A_K k`, so if `s A_H γ^{σ/(σ-1)} A_K > n + δ` every positive solution of
`k̇ = s f(k) - (n + δ) k` grows at least exponentially, as in the AK model (sustained growth). -/
theorem exercise_2_16_3 {AH AK AL γ σ s n δ : ℝ} (hAH : 0 < AH) (hAK : 0 < AK) (hAL : 0 < AL)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hσ : 1 < σ) (hs : 0 < s)
    (hg : n + δ < s * (AH * γ ^ (σ / (σ - 1)) * AK)) :
    (∀ k, 0 < k → AH * γ ^ (σ / (σ - 1)) * AK * k ≤ cesProduction AH AK AL γ σ k 1) ∧
      ∀ k : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < k t) →
        (∀ t, 0 ≤ t → HasDerivAt k (s * cesProduction AH AK AL γ σ (k t) 1 - (n + δ) * k t) t) →
        (∀ t, 0 ≤ t →
          k 0 * Real.exp ((s * (AH * γ ^ (σ / (σ - 1)) * AK) - (n + δ)) * t) ≤ k t) ∧
        Tendsto k atTop atTop := by
  set c := AH * γ ^ (σ / (σ - 1)) * AK with hcdef
  have hq : 0 < σ / (σ - 1) := div_pos (by linarith) (by linarith)
  have hlow : ∀ k, 0 < k → c * k ≤ cesProduction AH AK AL γ σ k 1 := by
    intro k hk
    have hX := Real.rpow_pos_of_pos (mul_pos hAK hk) ((σ - 1) / σ)
    have hY := Real.rpow_pos_of_pos (mul_pos hAL one_pos) ((σ - 1) / σ)
    have h1γ : 0 < 1 - γ := by linarith
    have hle : γ * (AK * k) ^ ((σ - 1) / σ) ≤
        γ * (AK * k) ^ ((σ - 1) / σ) + (1 - γ) * (AL * 1) ^ ((σ - 1) / σ) := by
      nlinarith
    have := Real.rpow_le_rpow (by positivity) hle hq.le
    rw [Real.mul_rpow hγ.le hX.le, ces_exponent_inv,
      Real.rpow_rpow_inv (mul_pos hAK hk).le (by
        have : σ ≠ 0 := by linarith
        exact div_ne_zero (by linarith) this), ← ces_exponent_inv] at this
    rw [cesProduction, hcdef]
    have := mul_le_mul_of_nonneg_left this hAH.le
    linarith
  refine ⟨hlow, fun k hkpos hd => ?_⟩
  set g := s * c - (n + δ) with hgdef
  have hgpos : 0 < g := by linarith
  have hmono : MonotoneOn (fun t => k t * Real.exp ((-g) * t)) (Ici 0) := by
    refine scalarStab_monotoneOn (V' := fun t => (s * cesProduction AH AK AL γ σ (k t) 1 -
      (n + δ) * k t) * Real.exp ((-g) * t) + k t * (-(g) * Real.exp ((-g) * t)))
      (fun t ht => ?_) (fun t ht => ?_)
    · have h1 := ((hasDerivAt_id t).const_mul (-g)).exp
      refine ((hd t ht).mul h1).congr_deriv ?_
      simp only [id, mul_one]
      ring
    · have hk := hkpos t ht.le
      have h1 := hlow (k t) hk
      have he := Real.exp_pos ((-g) * t)
      have : g * k t ≤ s * cesProduction AH AK AL γ σ (k t) 1 - (n + δ) * k t := by
        have := mul_le_mul_of_nonneg_left h1 hs.le
        rw [hgdef]
        nlinarith
      nlinarith
  have hbound : ∀ t, 0 ≤ t → k 0 * Real.exp (g * t) ≤ k t := by
    intro t ht
    have := hmono self_mem_Ici (mem_Ici.mpr ht) ht
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    have he : Real.exp ((-g) * t) * Real.exp (g * t) = 1 := by
      rw [← Real.exp_add, show (-g) * t + g * t = 0 by ring, Real.exp_zero]
    calc k 0 * Real.exp (g * t) ≤ k t * Real.exp ((-g) * t) * Real.exp (g * t) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = k t := by rw [mul_assoc, he, mul_one]
  refine ⟨hbound, ?_⟩
  have h1 : Tendsto (fun t => k 0 * Real.exp (g * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hgpos)).const_mul_atTop
      (hkpos 0 le_rfl)
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, hbound⟩) h1

/-- Acemoglu, Exercise 2.16(4), MS p. 84: with the Leontief technology (in the exercise's form)
`f(k) = min(γ A_K k, (1-γ) A_L)`, a steady state with full employment and no idle capital
(`γ A_K k = (1-γ) A_L` and `s f(k) = (n + δ) k`) exists iff the knife-edge condition
`s γ A_K = n + δ` holds. -/
theorem exercise_2_16_4 {AK AL γ s n δ : ℝ} (hAK : 0 < AK) (hAL : 0 < AL) (hγ : 0 < γ)
    (hγ1 : γ < 1) :
    (∃ k, 0 < k ∧ γ * AK * k = (1 - γ) * AL ∧
      s * min (γ * AK * k) ((1 - γ) * AL) = (n + δ) * k) ↔ s * (γ * AK) = n + δ := by
  constructor
  · rintro ⟨k, hk, hfull, hss⟩
    rw [hfull, min_self, ← hfull] at hss
    have : (s * (γ * AK) - (n + δ)) * k = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · intro h
    have hγAK : 0 < γ * AK := mul_pos hγ hAK
    refine ⟨(1 - γ) * AL / (γ * AK), div_pos (mul_pos (by linarith) hAL) hγAK, ?_, ?_⟩
    · field_simp
    · have e : γ * AK * ((1 - γ) * AL / (γ * AK)) = (1 - γ) * AL := by field_simp
      rw [e, min_self, ← h]
      field_simp

/-- The function `y(k) = [α^{1/σ} + c₀ k^{(σ-1)/σ}]^{σ/(σ-1)}` of Exercise 2.17. -/
noncomputable def acmsSolution (α σ c0 k : ℝ) : ℝ :=
  (α ^ (1 / σ) + c0 * k ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- Its derivative `y'(k) = c₀ k^{(σ-1)/σ - 1} [α^{1/σ} + c₀ k^{(σ-1)/σ}]^{σ/(σ-1) - 1}`. -/
noncomputable def acmsDeriv (α σ c0 k : ℝ) : ℝ :=
  c0 * k ^ ((σ - 1) / σ - 1) * (α ^ (1 / σ) + c0 * k ^ ((σ - 1) / σ)) ^ (σ / (σ - 1) - 1)

/-- Acemoglu, Exercise 2.17(1), MS p. 84 (corrected): `y(k) = [α^{1/σ} + c₀ k^{(σ-1)/σ}]^{σ/(σ-1)}`
has derivative `acmsDeriv` and satisfies `y = α⁻¹ w^σ` with `w = y - k y'` (the wage). So it
solves the ODE `y = α⁻¹ (y - k y')^{σ}`, i.e. the ACMS relation `y = c w^{σ}` with a positive
exponent, not the printed `y = α (y - k y')^{-σ}` (`exercise_2_17_printed_false`). -/
theorem exercise_2_17 {α σ c0 k : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hc0 : 0 ≤ c0)
    (hk : 0 < k) :
    HasDerivAt (acmsSolution α σ c0) (acmsDeriv α σ c0 k) k ∧
      acmsSolution α σ c0 k = α⁻¹ * (acmsSolution α σ c0 k - k * acmsDeriv α σ c0 k) ^ σ := by
  set r := (σ - 1) / σ with hr
  set q := σ / (σ - 1) with hq
  set a := α ^ (1 / σ) with ha
  have hapos : 0 < a := Real.rpow_pos_of_pos hα _
  have hkr : 0 < k ^ r := Real.rpow_pos_of_pos hk r
  set B := a + c0 * k ^ r with hB
  have hBpos : 0 < B := by positivity
  have hrq : r * q = 1 := ces_rq hσ hσ1
  constructor
  · have hin : HasDerivAt (fun κ => a + c0 * κ ^ r) (c0 * (r * k ^ (r - 1))) k :=
      ((Real.hasDerivAt_rpow_const (Or.inl hk.ne')).const_mul c0).const_add a
    have hout := hin.rpow_const (p := q) (Or.inl hBpos.ne')
    refine hout.congr_deriv ?_
    simp only [acmsDeriv, ← hr, ← hq, ← ha, ← hB]
    calc c0 * (r * k ^ (r - 1)) * q * B ^ (q - 1)
        = c0 * k ^ (r - 1) * B ^ (q - 1) * (r * q) := by ring
      _ = _ := by rw [hrq, mul_one]
  · simp only [acmsSolution, acmsDeriv, ← hr, ← hq, ← ha, ← hB]
    have hkk : k * k ^ (r - 1) = k ^ r := by
      rw [Real.rpow_sub_one hk.ne']
      field_simp
    have hBB : B ^ q = B * B ^ (q - 1) := by
      rw [Real.rpow_sub_one hBpos.ne']
      field_simp
    have hw : B ^ q - k * (c0 * k ^ (r - 1) * B ^ (q - 1)) = a * B ^ (q - 1) := by
      rw [hBB]
      have : k * (c0 * k ^ (r - 1) * B ^ (q - 1)) = c0 * (k * k ^ (r - 1)) * B ^ (q - 1) := by
        ring
      rw [this, hkk, hB]
      ring
    rw [hw, Real.mul_rpow hapos.le (Real.rpow_pos_of_pos hBpos _).le, ← Real.rpow_mul hBpos.le,
      ha, ← Real.rpow_mul hα.le]
    have h1 : 1 / σ * σ = 1 := by field_simp
    have h2 : (q - 1) * σ = q := by
      rw [hq]
      have : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
      field_simp
      ring
    rw [h1, h2, Real.rpow_one, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]

/-- Acemoglu, Exercise 2.17(1), MS p. 84: the printed claim that
`y(k) = [α^{1/σ} + c₀ k^{(σ-1)/σ}]^{σ/(σ-1)}` solves `y = α (y - k y')^{-σ}` is false: at
`α = c₀ = k = 1`, `σ = 2`, `y = 4`, `y' = 2`, so `α (y - k y')^{-σ} = 1/4 ≠ 4`. -/
theorem exercise_2_17_printed_false :
    ¬ ∀ α σ c0 k : ℝ, 0 < α → 0 < σ → σ ≠ 1 → 0 ≤ c0 → 0 < k →
      acmsSolution α σ c0 k = α * (acmsSolution α σ c0 k - k * acmsDeriv α σ c0 k) ^ (-σ) := by
  intro h
  have h1 := h 1 2 1 1 one_pos two_pos (by norm_num) zero_le_one one_pos
  have e1 : acmsSolution 1 2 1 1 = 4 := by
    simp only [acmsSolution, Real.one_rpow, mul_one]
    norm_num
  have e2 : acmsDeriv 1 2 1 1 = 2 := by
    simp only [acmsDeriv, Real.one_rpow, mul_one, one_mul]
    norm_num
  rw [e1, e2] at h1
  norm_num at h1

end CESExercises

end Acemoglu.Solow
