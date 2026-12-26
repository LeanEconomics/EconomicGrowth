/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Solow1956.Growth.GeneralSolowApplications
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# A reduced-form model of development and structural change (Acemoglu §21.7, Exercise 21.19)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 21, Section 21.7 (MS pp. 907–912) and
Exercise 21.19 (MS p. 923). Output `y = f(k, x)` (21.65) depends on capital `k` and a social
variable `x`; `ẋ = g(k, x)` (21.66) with `g_k > 0 > g_x`; `k̇ = s f(k, x) - δ k` (21.67).

* `section_21_7_average_product`: strict concavity in `k` and `f(0, x) ≥ 0` give
  `f_k(k, x) < f(k, x)/k` (MS p. 909); without `f(0, x) ≥ 0` this fails:
  `section_21_7_average_product_printed_false` (`f = √k - 1`; survey error 10).
* `exercise_21_19_1`: the `k̇ = 0` locus is upward sloping when `f_x > 0` (implicit slope
  `(δ - s f_k)/(s f_x) > 0`); `section_21_7_xdot_locus_slope`: the `ẋ = 0` locus has slope
  `-g_k/g_x > 0`. (Exercise 21.19(1) cites (21.66) for the `k̇ = 0` locus; it is (21.67).)
* Local stability. `unifiedTrap_local_stability`: a planar steady state whose Jacobian has negative
  trace and positive determinant is locally asymptotically stable (proved with the quadratic
  Lyapunov function `V = det·|y|² + |Jy|²`, no eigenvalue theory; helper
  `unifiedTrap_lyapunov_decay`). `exercise_21_19_2`: at a steady state with
  `s f_x g_k < (δ - s f_k)(-g_x)` ("`f_x` small") the system is locally stable.
* `exercise_21_19_3_unique`: if along the `ẋ = 0` locus `x = φ(k)`,
  `f_x φ' < f/k - f_k` (a bound on `f_x`), there is at most one steady state.
* Global stability. `section_21_7_global_stability_fx_zero` (Figure 21.10): with `f_x ≡ 0`, `g`
  uniformly mean-reverting and Lipschitz in `k`, every path with `k(0) > 0` converges to the
  unique steady state (reuses Solow–Swan `every_path_converges`; helper
  `unifiedTrap_forced_decay`). The general case (Figure 21.12, Exercise 21.19(3) second part)
  needs the convergence theory of planar cooperative systems, not in Mathlib: it is stated as
  `unifiedTrap_CooperativeConvergence` and deferred (programme decision 6); its proved instance is
  the `f_x ≡ 0` theorem (`unifiedTrap_cooperativeConvergence_fx_zero`).
* `exercise_21_19_4`: `f(k, x) = √k (1 + x)`, `g = k - x`, `s = 1`, `δ = 5/2` has the two steady
  states `(1/4, 1/4)` (locally stable) and `(4, 4)` (a saddle, negative determinant).
-/

namespace Acemoglu.DevelopmentTraps

open Set Filter Topology

section UnifiedTrap

/-- Acemoglu, §21.7, MS p. 909 (and Exercise 21.19(1)): if `f(·, x)` is strictly concave on
`[0, ∞)`, differentiable at `k > 0`, and `f(0, x) ≥ 0`, then `f_k(k, x) < f(k, x)/k`. -/
theorem section_21_7_average_product {φ : ℝ → ℝ} (hc : StrictConcaveOn ℝ (Ici 0) φ)
    (h0 : 0 ≤ φ 0) {k : ℝ} (hk : 0 < k) (hd : DifferentiableAt ℝ φ k) :
    deriv φ k < φ k / k := by
  have := hc.deriv_lt_slope (x := 0) (y := k) (mem_Ici.mpr le_rfl) (le_of_lt hk) hk hd
  rw [slope_def_field, sub_zero] at this
  calc deriv φ k < (φ k - φ 0) / k := this
    _ ≤ φ k / k := div_le_div_of_nonneg_right (by linarith) hk.le

theorem unifiedTrap_sqrt_sub_one_concave :
    StrictConcaveOn ℝ (Ici 0) (fun k : ℝ => Real.sqrt k - 1) := by
  refine ⟨convex_Ici 0, fun a ha b hb hab p q hp hq hpq => ?_⟩
  have := Real.strictConcaveOn_sqrt.2 ha hb hab hp hq hpq
  simp only [smul_eq_mul] at this ⊢
  nlinarith

/-- Acemoglu, §21.7, MS p. 909: "by the strict concavity of `f(k, x)` in `k`,
`f(k, x)/k > f_k(k, x)` for all `k` and `x`" is false without `f(0, x) ≥ 0`: `f(k, x) = √k - 1`
is strictly concave and increasing, yet at `k = 1` its average product `0` is below its marginal
product `1/2`. -/
theorem section_21_7_average_product_printed_false :
    StrictConcaveOn ℝ (Ici 0) (fun k : ℝ => Real.sqrt k - 1) ∧
      StrictMonoOn (fun k : ℝ => Real.sqrt k - 1) (Ici 0) ∧
      ¬ (deriv (fun k : ℝ => Real.sqrt k - 1) 1 < (Real.sqrt 1 - 1) / 1) := by
  refine ⟨unifiedTrap_sqrt_sub_one_concave, fun a ha b _ hab => ?_, ?_⟩
  · simp only
    linarith [Real.sqrt_lt_sqrt (mem_Ici.mp ha) hab]
  · have hd : HasDerivAt (fun k : ℝ => Real.sqrt k - 1) (1 / (2 * Real.sqrt 1)) 1 :=
      (Real.hasDerivAt_sqrt one_ne_zero).sub_const 1
    rw [hd.deriv, Real.sqrt_one]
    norm_num

/-- The value of a continuous linear map `ℝ × ℝ → ℝ` in terms of its partial derivatives. -/
theorem unifiedTrap_clm_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u w : ℝ) :
    L (u, w) = L (1, 0) * u + L (0, 1) * w := by
  have : ((u, w) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Differentiating `F(k, ψ(k)) = 0` along a curve: `F_k + F_x ψ' = 0`. -/
theorem unifiedTrap_implicit_slope {F : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {ψ : ℝ → ℝ}
    {k0 ψ' : ℝ} (hF : HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2) L (k0, ψ k0))
    (hψ : HasDerivAt ψ ψ' k0) (hzero : ∀ᶠ k in 𝓝 k0, F k (ψ k) = 0) :
    L (1, 0) + L (0, 1) * ψ' = 0 := by
  have hpath : HasDerivAt (fun k => (k, ψ k)) ((1 : ℝ), ψ') k0 := (hasDerivAt_id k0).prodMk hψ
  have hcomp := hF.comp_hasDerivAt k0 hpath
  have h0 : HasDerivAt ((fun p : ℝ × ℝ => F p.1 p.2) ∘ fun k => (k, ψ k)) 0 k0 := by
    apply (hasDerivAt_const k0 (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hzero] with k hk
    simp only [Function.comp, hk]
  have := hcomp.unique h0
  rw [unifiedTrap_clm_apply, mul_one] at this
  linarith

/-- Acemoglu, Exercise 21.19(1), MS p. 923 (and §21.7, MS p. 909): along a differentiable
parametrisation `x = ψ(k)` of the `k̇ = 0` locus `s f(k, ψ k) = δ k` near `k₀ > 0`, with `f(·, x)`
strictly concave, `f(0, x) ≥ 0` and `f_x > 0`, the slope is `ψ' = (δ - s f_k)/(s f_x) > 0`. -/
theorem exercise_21_19_1 {f : ℝ → ℝ → ℝ} {s δ : ℝ} (hs : 0 < s) {L : ℝ × ℝ →L[ℝ] ℝ}
    {ψ : ℝ → ℝ} {k0 ψ' : ℝ} (hk0 : 0 < k0)
    (hf : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) L (k0, ψ k0))
    (hconc : StrictConcaveOn ℝ (Ici 0) (fun k => f k (ψ k0))) (hf0 : 0 ≤ f 0 (ψ k0))
    (hdk : HasDerivAt (fun k => f k (ψ k0)) (L (1, 0)) k0) (hfx : 0 < L (0, 1))
    (hψ : HasDerivAt ψ ψ' k0) (hlocus : ∀ᶠ k in 𝓝 k0, s * f k (ψ k) - δ * k = 0) :
    ψ' = (δ - s * L (1, 0)) / (s * L (0, 1)) ∧ 0 < ψ' := by
  have hF : HasFDerivAt (fun p : ℝ × ℝ => s * f p.1 p.2 - δ * p.1)
      (s • L - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (k0, ψ k0) :=
    (hf.const_smul s).sub ((hasFDerivAt_fst).const_smul δ)
  have himp := unifiedTrap_implicit_slope (F := fun k x => s * f k x - δ * k) hF hψ hlocus
  have e1 : (s • L - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) = s * L (1, 0) - δ := by simp
  have e2 : (s • L - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) = s * L (0, 1) := by simp
  rw [e1, e2] at himp
  have hsfx : 0 < s * L (0, 1) := mul_pos hs hfx
  have hψeq : ψ' = (δ - s * L (1, 0)) / (s * L (0, 1)) := by
    rw [eq_div_iff hsfx.ne']; linarith
  refine ⟨hψeq, ?_⟩
  have hap := section_21_7_average_product hconc hf0 hk0 hdk.differentiableAt
  rw [hdk.deriv] at hap
  have hlocus0 : s * f k0 (ψ k0) - δ * k0 = 0 := hlocus.self_of_nhds
  have hδ : s * L (1, 0) < δ := by
    have h1 : s * L (1, 0) < s * (f k0 (ψ k0) / k0) := mul_lt_mul_of_pos_left hap hs
    have h2 : s * (f k0 (ψ k0) / k0) = δ := by field_simp; linarith
    linarith
  rw [hψeq]
  exact div_pos (by linarith) hsfx

/-- Acemoglu, §21.7, MS p. 909: along a differentiable parametrisation `x = φ(k)` of the `ẋ = 0`
locus, `φ' = -g_k/g_x`, positive when `g_k > 0 > g_x`. -/
theorem section_21_7_xdot_locus_slope {g : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {φ : ℝ → ℝ}
    {k0 φ' : ℝ} (hg : HasFDerivAt (fun p : ℝ × ℝ => g p.1 p.2) L (k0, φ k0))
    (hgk : 0 < L (1, 0)) (hgx : L (0, 1) < 0) (hφ : HasDerivAt φ φ' k0)
    (hlocus : ∀ᶠ k in 𝓝 k0, g k (φ k) = 0) :
    φ' = -L (1, 0) / L (0, 1) ∧ 0 < φ' := by
  have himp := unifiedTrap_implicit_slope hg hφ hlocus
  have hφeq : φ' = -L (1, 0) / L (0, 1) := by rw [eq_div_iff hgx.ne]; linarith
  exact ⟨hφeq, by rw [hφeq]; exact div_pos_of_neg_of_neg (by linarith) hgx⟩

/-- Lyapunov decay: if `V' ≤ -κ V` whenever `V < η`, and `0 ≤ V(0) < η`, then
`V(t) ≤ V(0) e^{-κt/2}` for `t ≥ 0`. (Adapted from the App. B stability argument.) -/
theorem unifiedTrap_lyapunov_decay {V V' : ℝ → ℝ} {η κ : ℝ} (hκ : 0 < κ)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V' t) t)
    (hdec : ∀ t, 0 ≤ t → V t < η → V' t ≤ -κ * V t) (hV0 : 0 ≤ V 0) (h0 : V 0 < η) :
    ∀ t, 0 ≤ t → V t ≤ V 0 * Real.exp (-(κ / 2) * t) := by
  have hbound : ∀ ε > 0, V 0 + ε < η → ∀ t, 0 ≤ t →
      V t ≤ (V 0 + ε) * Real.exp (-(κ / 2) * t) := by
    intro ε hε hεη t ht
    set c := V 0 + ε with hc
    have hcpos : 0 < c := by rw [hc]; linarith
    have hB : ∀ s, HasDerivAt (fun s => c * Real.exp (-(κ / 2) * s))
        (-(κ / 2) * (c * Real.exp (-(κ / 2) * s))) s := by
      intro s
      refine (((hasDerivAt_id s).const_mul (-(κ / 2))).exp.const_mul c).congr_deriv ?_
      simp only [id]
      ring
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
      (fun s hs => (hV s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hV s hs.1).hasDerivWithinAt) ?_ hB ?_ ⟨ht, le_rfl⟩
    · simp only [mul_zero, Real.exp_zero, mul_one, hc]
      linarith
    · intro s hs hEq
      have hBpos : 0 < c * Real.exp (-(κ / 2) * s) := mul_pos hcpos (Real.exp_pos _)
      have hBle : c * Real.exp (-(κ / 2) * s) ≤ c := by
        have : Real.exp (-(κ / 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        nlinarith
      have hk := hdec s hs.1 (by rw [hEq]; linarith)
      rw [hEq] at hk
      nlinarith
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε' := min ε ((η - V 0) / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by linarith)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'η : V 0 + ε' < η := by
    have := min_le_right ε ((η - V 0) / 2)
    linarith
  have h := hbound ε' hε'pos hε'η t ht
  have he : Real.exp (-(κ / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [Real.exp_pos (-(κ / 2) * t)]

theorem unifiedTrap_amgm {θ x y : ℝ} (hθ : 0 < θ) : 2 * x * y ≤ θ * x ^ 2 + y ^ 2 / θ := by
  have h : 0 ≤ (θ * x - y) ^ 2 := sq_nonneg _
  have : θ * (θ * x ^ 2 + y ^ 2 / θ - 2 * x * y) = (θ * x - y) ^ 2 := by field_simp; ring
  nlinarith

/-- The quadratic Lyapunov function `V = det(J)|y|² + |Jy|²` for `J = [[a, b], [c, d]]`. -/
def unifiedTrap_V (a b c d u w : ℝ) : ℝ :=
  (a * d - b * c) * (u * u + w * w) + (a * u + b * w) * (a * u + b * w) +
    (c * u + d * w) * (c * u + d * w)

/-- The derivative of `unifiedTrap_V` along a path with velocity `(u', w')`. -/
def unifiedTrap_dV (a b c d u w u' w' : ℝ) : ℝ :=
  2 * (a * d - b * c) * (u * u' + w * w') + 2 * (a * u + b * w) * (a * u' + b * w') +
    2 * (c * u + d * w) * (c * u' + d * w')

theorem unifiedTrap_V_bounds (a b c d u w : ℝ) :
    (a * d - b * c) * (u ^ 2 + w ^ 2) ≤ unifiedTrap_V a b c d u w ∧
      unifiedTrap_V a b c d u w ≤
        (a * d - b * c + (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) * (u ^ 2 + w ^ 2) := by
  unfold unifiedTrap_V
  constructor
  · nlinarith [mul_self_nonneg (a * u + b * w), mul_self_nonneg (c * u + d * w)]
  · nlinarith [sq_nonneg (a * w - b * u), sq_nonneg (c * w - d * u)]

theorem unifiedTrap_sos_lower (a b c d u w : ℝ) :
    (a * d - b * c) ^ 2 * (u ^ 2 + w ^ 2) ≤
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ((a * u + b * w) ^ 2 + (c * u + d * w) ^ 2) := by
  have h : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ((a * u + b * w) ^ 2 + (c * u + d * w) ^ 2) -
      (a * d - b * c) ^ 2 * (u ^ 2 + w ^ 2) =
      (a * (a * u + b * w) + c * (c * u + d * w)) ^ 2 +
        (b * (a * u + b * w) + d * (c * u + d * w)) ^ 2 := by ring
  exact sub_nonneg.mp (by rw [h]; positivity)

theorem unifiedTrap_cauchy (α β u w : ℝ) :
    (α * u + β * w) ^ 2 ≤ (α ^ 2 + β ^ 2) * (u ^ 2 + w ^ 2) := by
  have h : (α ^ 2 + β ^ 2) * (u ^ 2 + w ^ 2) - (α * u + β * w) ^ 2 = (α * w - β * u) ^ 2 := by ring
  exact sub_nonneg.mp (by rw [h]; positivity)

theorem unifiedTrap_dV_split (a b c d u w R1 R2 : ℝ) :
    unifiedTrap_dV a b c d u w (a * u + b * w + R1) (c * u + d * w + R2) =
      2 * (a + d) * ((a * u + b * w) ^ 2 + (c * u + d * w) ^ 2) +
        2 * (((a * d - b * c + a ^ 2 + c ^ 2) * u + (a * b + c * d) * w) * R1 +
          ((a * b + c * d) * u + (a * d - b * c + b ^ 2 + d ^ 2) * w) * R2) := by
  unfold unifiedTrap_dV; ring

/-- The key inequality: with negative trace and positive determinant there are `κ₀, ε > 0` such
that whenever the remainders satisfy `R_i² ≤ ε² |y|²`, the derivative of `V` along
`ẏ = J y + R` is at most `-κ₀ |y|²`. -/
theorem unifiedTrap_dV_bound {a b c d : ℝ} (htr : a + d < 0) (hdet : 0 < a * d - b * c) :
    ∃ κ0 > 0, ∃ ε > 0, ∀ u w R1 R2 : ℝ, R1 ^ 2 ≤ ε ^ 2 * (u ^ 2 + w ^ 2) →
      R2 ^ 2 ≤ ε ^ 2 * (u ^ 2 + w ^ 2) →
      unifiedTrap_dV a b c d u w (a * u + b * w + R1) (c * u + d * w + R2) ≤
        -κ0 * (u ^ 2 + w ^ 2) := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = a * d - b * c := ⟨_, rfl⟩
  obtain ⟨Fr, hFr⟩ : ∃ Fr, Fr = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := hΔ ▸ hdet
  have hFr0 : 0 < Fr := by rw [hFr]; nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  obtain ⟨κ0, hκ0⟩ : ∃ κ0, κ0 = -(a + d) * Δ ^ 2 / Fr := ⟨_, rfl⟩
  have hκ0pos : 0 < κ0 := by rw [hκ0]; exact div_pos (mul_pos (by linarith) (by positivity)) hFr0
  obtain ⟨α1, hα1⟩ : ∃ α1, α1 = Δ + a ^ 2 + c ^ 2 := ⟨_, rfl⟩
  obtain ⟨β1, hβ1⟩ : ∃ β1, β1 = a * b + c * d := ⟨_, rfl⟩
  obtain ⟨α2, hα2⟩ : ∃ α2, α2 = Δ + b ^ 2 + d ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = α1 ^ 2 + β1 ^ 2 + α2 ^ 2 := ⟨_, rfl⟩
  have hα1pos : 0 < α1 := by rw [hα1]; positivity
  have hKpos : 0 < K := by rw [hK]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = κ0 / (4 * K) := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hθK : θ * K = κ0 / 4 := by rw [hθ]; field_simp
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (θ * κ0 / 4) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; exact lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
  have hε2 : ε ≤ θ * κ0 / 4 := by rw [hε]; exact min_le_right _ _
  have hεsq : ε ^ 2 ≤ θ * κ0 / 4 := by nlinarith
  refine ⟨κ0, hκ0pos, ε, hεpos, fun u w R1 R2 h1 h2 => ?_⟩
  have hq0 : 0 ≤ u ^ 2 + w ^ 2 := by positivity
  rw [unifiedTrap_dV_split, ← hΔ, ← hβ1, show Δ + a ^ 2 + c ^ 2 = α1 by rw [hα1],
    show Δ + b ^ 2 + d ^ 2 = α2 by rw [hα2]]
  have hlowJ := unifiedTrap_sos_lower a b c d u w
  rw [← hΔ, ← hFr] at hlowJ
  have hP : Δ ^ 2 * (u ^ 2 + w ^ 2) / Fr ≤ (a * u + b * w) ^ 2 + (c * u + d * w) ^ 2 :=
    (div_le_iff₀ hFr0).mpr (by linarith [mul_comm ((a * u + b * w) ^ 2 + (c * u + d * w) ^ 2) Fr])
  have hlin : 2 * (a + d) * ((a * u + b * w) ^ 2 + (c * u + d * w) ^ 2) ≤
      -2 * κ0 * (u ^ 2 + w ^ 2) := by
    have h2' : -2 * κ0 * (u ^ 2 + w ^ 2) = 2 * (a + d) * (Δ ^ 2 * (u ^ 2 + w ^ 2) / Fr) := by
      rw [hκ0]; ring
    rw [h2']
    exact mul_le_mul_of_nonpos_left hP (by linarith)
  have hCu2 : (α1 * u + β1 * w) ^ 2 ≤ K * (u ^ 2 + w ^ 2) := by
    have := unifiedTrap_cauchy α1 β1 u w
    have : (α1 ^ 2 + β1 ^ 2) * (u ^ 2 + w ^ 2) ≤ K * (u ^ 2 + w ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith [sq_nonneg α2]) hq0
    linarith
  have hCw2 : (β1 * u + α2 * w) ^ 2 ≤ K * (u ^ 2 + w ^ 2) := by
    have := unifiedTrap_cauchy β1 α2 u w
    have : (β1 ^ 2 + α2 ^ 2) * (u ^ 2 + w ^ 2) ≤ K * (u ^ 2 + w ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith [sq_nonneg α1]) hq0
    linarith
  have hA1 := unifiedTrap_amgm (x := α1 * u + β1 * w) (y := R1) hθpos
  have hA2 := unifiedTrap_amgm (x := β1 * u + α2 * w) (y := R2) hθpos
  have hR : R1 ^ 2 / θ + R2 ^ 2 / θ ≤ κ0 / 2 * (u ^ 2 + w ^ 2) := by
    rw [← add_div, div_le_iff₀ hθpos]
    have h3 : ε ^ 2 * (u ^ 2 + w ^ 2) ≤ θ * κ0 / 4 * (u ^ 2 + w ^ 2) :=
      mul_le_mul_of_nonneg_right hεsq hq0
    have h4 : κ0 / 2 * (u ^ 2 + w ^ 2) * θ = 2 * (θ * κ0 / 4 * (u ^ 2 + w ^ 2)) := by ring
    linarith
  have e1 : θ * (α1 * u + β1 * w) ^ 2 ≤ θ * (K * (u ^ 2 + w ^ 2)) :=
    mul_le_mul_of_nonneg_left hCu2 hθpos.le
  have e2 : θ * (β1 * u + α2 * w) ^ 2 ≤ θ * (K * (u ^ 2 + w ^ 2)) :=
    mul_le_mul_of_nonneg_left hCw2 hθpos.le
  have e3 : θ * (K * (u ^ 2 + w ^ 2)) = κ0 / 4 * (u ^ 2 + w ^ 2) := by
    rw [← mul_assoc, hθK]
  linear_combination hlin + hA1 + hA2 + e1 + e2 + hR + 2 * e3

/-- Acemoglu, §21.7, MS p. 910 and Exercise 21.19(2), the stability theorem used there: let
`(k*, x*)` be a steady state of `k̇ = F(k, x)`, `ẋ = G(k, x)` with `F, G` differentiable at it and
Jacobian `J = [[a, b], [c, d]]` (`a = F_k`, `b = F_x`, `c = G_k`, `d = G_x`). If `a + d < 0` and
`ad - bc > 0`, the steady state is locally asymptotically stable: there is `η > 0` such that every
solution on `[0, ∞)` with `(k(0) - k*)² + (x(0) - x*)² < η` converges to `(k*, x*)`. -/
theorem unifiedTrap_local_stability {F G : ℝ → ℝ → ℝ} {ks xs : ℝ}
    {LF LG : ℝ × ℝ →L[ℝ] ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2) LF (ks, xs))
    (hG : HasFDerivAt (fun p : ℝ × ℝ => G p.1 p.2) LG (ks, xs))
    (hF0 : F ks xs = 0) (hG0 : G ks xs = 0)
    (htr : LF (1, 0) + LG (0, 1) < 0)
    (hdet : 0 < LF (1, 0) * LG (0, 1) - LF (0, 1) * LG (1, 0)) :
    ∃ η > 0, ∀ k x : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt k (F (k t) (x t)) t ∧ HasDerivAt x (G (k t) (x t)) t) →
      (k 0 - ks) ^ 2 + (x 0 - xs) ^ 2 < η →
      Tendsto k atTop (𝓝 ks) ∧ Tendsto x atTop (𝓝 xs) := by
  obtain ⟨κ0, hκ0, ε, hε, hbound⟩ := unifiedTrap_dV_bound htr hdet
  generalize ha : LF (1, 0) = a at htr hdet hbound
  generalize hb : LF (0, 1) = b at hdet hbound
  generalize hc : LG (1, 0) = c at hdet hbound
  generalize hd : LG (0, 1) = d at htr hdet hbound
  have hlF := hF.isLittleO
  have hlG := hG.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlF hlG
  obtain ⟨rF, hrF, hballF⟩ := Metric.eventually_nhds_iff.mp (hlF hε)
  obtain ⟨rG, hrG, hballG⟩ := Metric.eventually_nhds_iff.mp (hlG hε)
  have hrpos : 0 < min rF rG := lt_min hrF hrG
  -- remainder bound near the steady state
  have hrem : ∀ u w : ℝ, |u| < min rF rG → |w| < min rF rG →
      (F (ks + u) (xs + w) - (a * u + b * w)) ^ 2 ≤ ε ^ 2 * (u ^ 2 + w ^ 2) ∧
      (G (ks + u) (xs + w) - (c * u + d * w)) ^ 2 ≤ ε ^ 2 * (u ^ 2 + w ^ 2) := by
    intro u w hu hw
    have hdist : dist ((ks + u, xs + w) : ℝ × ℝ) (ks, xs) < min rF rG := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, add_sub_cancel_left]
      exact max_lt hu hw
    have hn : ‖((ks + u, xs + w) : ℝ × ℝ) - (ks, xs)‖ = max |u| |w| := by
      rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left, Prod.norm_mk,
        Real.norm_eq_abs, Real.norm_eq_abs]
    have hm2 : (max |u| |w|) ^ 2 ≤ u ^ 2 + w ^ 2 := by
      rcases le_total |u| |w| with h | h
      · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg u]
      · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg w]
    have h1 := hballF (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2 := hballG (lt_of_lt_of_le hdist (min_le_right _ _))
    simp only at h1 h2
    rw [hn, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left, hF0, sub_zero,
      unifiedTrap_clm_apply, Real.norm_eq_abs, ha, hb] at h1
    rw [hn, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left, hG0, sub_zero,
      unifiedTrap_clm_apply, Real.norm_eq_abs, hc, hd] at h2
    have hε2m : ε ^ 2 * (max |u| |w|) ^ 2 ≤ ε ^ 2 * (u ^ 2 + w ^ 2) :=
      mul_le_mul_of_nonneg_left hm2 (sq_nonneg ε)
    have e1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have e2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow] at e1 e2
    exact ⟨e1.trans hε2m, e2.trans hε2m⟩
  have hFr0 : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by positivity
  generalize hr : min rF rG = r at hrpos hrem
  generalize hΔ : a * d - b * c = Δ at hdet hbound
  generalize hFr : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = Fr at hFr0
  have hηpos : 0 < Δ * r ^ 2 := by positivity
  refine ⟨Δ * r ^ 2 / (Δ + Fr), div_pos hηpos (by linarith), fun k x hkx h0 => ?_⟩
  have hVd : ∀ t, 0 ≤ t → HasDerivAt (fun t => unifiedTrap_V a b c d (k t - ks) (x t - xs))
      (unifiedTrap_dV a b c d (k t - ks) (x t - xs) (F (k t) (x t)) (G (k t) (x t))) t := by
    intro t ht
    have hu := (hkx t ht).1.sub_const ks
    have hw := (hkx t ht).2.sub_const xs
    have h1 := ((hu.mul hu).add (hw.mul hw)).const_mul (a * d - b * c)
    have hJ1 := (hu.const_mul a).add (hw.const_mul b)
    have hJ2 := (hu.const_mul c).add (hw.const_mul d)
    refine ((h1.add (hJ1.mul hJ1)).add (hJ2.mul hJ2)).congr_deriv ?_
    unfold unifiedTrap_dV; simp only [Pi.add_apply]; ring
  have hdec : ∀ t, 0 ≤ t → unifiedTrap_V a b c d (k t - ks) (x t - xs) < Δ * r ^ 2 →
      unifiedTrap_dV a b c d (k t - ks) (x t - xs) (F (k t) (x t)) (G (k t) (x t)) ≤
        -(κ0 / (Δ + Fr)) * unifiedTrap_V a b c d (k t - ks) (x t - xs) := by
    intro t _ hVt
    obtain ⟨hlow, hup⟩ := unifiedTrap_V_bounds a b c d (k t - ks) (x t - xs)
    rw [hΔ] at hlow; rw [hΔ, hFr] at hup
    have hq : (k t - ks) ^ 2 + (x t - xs) ^ 2 < r ^ 2 := by
      by_contra hcon
      have : Δ * r ^ 2 ≤ Δ * ((k t - ks) ^ 2 + (x t - xs) ^ 2) :=
        mul_le_mul_of_nonneg_left (not_lt.mp hcon) hdet.le
      linarith
    have hu_lt : |k t - ks| < r :=
      abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x t - xs)]) hrpos.le
    have hw_lt : |x t - xs| < r :=
      abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (k t - ks)]) hrpos.le
    obtain ⟨hr1, hr2⟩ := hrem (k t - ks) (x t - xs) hu_lt hw_lt
    rw [add_sub_cancel, add_sub_cancel] at hr1 hr2
    have hb := hbound (k t - ks) (x t - xs) _ _ hr1 hr2
    rw [add_sub_cancel, add_sub_cancel] at hb
    have hq0 : 0 ≤ (k t - ks) ^ 2 + (x t - xs) ^ 2 := by positivity
    have hκV : κ0 / (Δ + Fr) * unifiedTrap_V a b c d (k t - ks) (x t - xs) ≤
        κ0 * ((k t - ks) ^ 2 + (x t - xs) ^ 2) := by
      calc κ0 / (Δ + Fr) * unifiedTrap_V a b c d (k t - ks) (x t - xs)
          ≤ κ0 / (Δ + Fr) * ((Δ + Fr) * ((k t - ks) ^ 2 + (x t - xs) ^ 2)) :=
            mul_le_mul_of_nonneg_left hup (div_pos hκ0 (by linarith)).le
        _ = κ0 * ((k t - ks) ^ 2 + (x t - xs) ^ 2) := by
            field_simp
    linarith
  obtain ⟨hlow0, hup0⟩ := unifiedTrap_V_bounds a b c d (k 0 - ks) (x 0 - xs)
  rw [hΔ] at hlow0; rw [hΔ, hFr] at hup0
  have hV0 : unifiedTrap_V a b c d (k 0 - ks) (x 0 - xs) < Δ * r ^ 2 := by
    rw [lt_div_iff₀ (by linarith)] at h0
    linarith
  have hV0nn : 0 ≤ unifiedTrap_V a b c d (k 0 - ks) (x 0 - xs) :=
    le_trans (by positivity) hlow0
  have hκ : 0 < κ0 / (Δ + Fr) := div_pos hκ0 (by linarith)
  have hdecay := unifiedTrap_lyapunov_decay hκ hVd hdec hV0nn hV0
  set V0 := unifiedTrap_V a b c d (k 0 - ks) (x 0 - xs)
  set κ := κ0 / (Δ + Fr)
  have hexp : Tendsto (fun t => V0 * Real.exp (-(κ / 2) * t) / Δ) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -(κ / 2) < 0 by linarith))).const_mul V0).div_const
      Δ
    simpa using this
  have hq : Tendsto (fun t => (k t - ks) ^ 2 + (x t - xs) ^ 2) atTop (𝓝 0) := by
    have hle : ∀ t, 0 ≤ t → (k t - ks) ^ 2 + (x t - xs) ^ 2 ≤ V0 * Real.exp (-(κ / 2) * t) / Δ := by
      intro t ht
      rw [le_div_iff₀ hdet, mul_comm]
      have hl := (unifiedTrap_V_bounds a b c d (k t - ks) (x t - xs)).1
      rw [hΔ] at hl
      exact hl.trans (hdecay t ht)
    exact squeeze_zero' (Eventually.of_forall fun t => by positivity)
      (eventually_atTop.mpr ⟨0, fun t ht => hle t ht⟩) hexp
  have hu2 : Tendsto (fun t => (k t - ks) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun t => sq_nonneg _) (fun t => by linarith [sq_nonneg (x t - xs)]) hq
  have hw2 : Tendsto (fun t => (x t - xs) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun t => sq_nonneg _) (fun t => by linarith [sq_nonneg (k t - ks)]) hq
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hu2.sqrt
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hw2.sqrt

/-- Acemoglu, Exercise 21.19(2), MS p. 923 (and §21.7, MS p. 910): at a steady state `(k*, x*)`,
`k* > 0`, of (21.66)–(21.67), with `f(·, x*)` strictly concave, `f(0, x*) ≥ 0`, `g_x < 0`, and
`f_x` small in the sense `s f_x g_k < (δ - s f_k)(-g_x)`, the Jacobian has negative trace and
positive determinant, so the steady state is locally asymptotically stable. -/
theorem exercise_21_19_2 {f g : ℝ → ℝ → ℝ} {s δ ks xs : ℝ} (hs : 0 < s) (hks : 0 < ks)
    {Lf Lg : ℝ × ℝ →L[ℝ] ℝ} (hf : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) Lf (ks, xs))
    (hg : HasFDerivAt (fun p : ℝ × ℝ => g p.1 p.2) Lg (ks, xs))
    (hconc : StrictConcaveOn ℝ (Ici 0) (fun k => f k xs)) (hf0 : 0 ≤ f 0 xs)
    (hdk : HasDerivAt (fun k => f k xs) (Lf (1, 0)) ks)
    (hkss : s * f ks xs - δ * ks = 0) (hxss : g ks xs = 0) (hgx : Lg (0, 1) < 0)
    (hsmall : s * Lf (0, 1) * Lg (1, 0) < (δ - s * Lf (1, 0)) * -Lg (0, 1)) :
    s * Lf (1, 0) - δ + Lg (0, 1) < 0 ∧
      0 < (s * Lf (1, 0) - δ) * Lg (0, 1) - s * Lf (0, 1) * Lg (1, 0) ∧
      ∃ η > 0, ∀ k x : ℝ → ℝ,
        (∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) (x t) - δ * k t) t ∧
          HasDerivAt x (g (k t) (x t)) t) →
        (k 0 - ks) ^ 2 + (x 0 - xs) ^ 2 < η →
        Tendsto k atTop (𝓝 ks) ∧ Tendsto x atTop (𝓝 xs) := by
  have hap := section_21_7_average_product hconc hf0 hks hdk.differentiableAt
  rw [hdk.deriv] at hap
  have hδ : s * Lf (1, 0) < δ := by
    have h1 : s * Lf (1, 0) < s * (f ks xs / ks) := mul_lt_mul_of_pos_left hap hs
    have h2 : s * (f ks xs / ks) = δ := by field_simp; linarith
    linarith
  have hF : HasFDerivAt (fun p : ℝ × ℝ => s * f p.1 p.2 - δ * p.1)
      (s • Lf - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (ks, xs) :=
    (hf.const_smul s).sub ((hasFDerivAt_fst).const_smul δ)
  have e1 : (s • Lf - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) = s * Lf (1, 0) - δ := by simp
  have e2 : (s • Lf - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) = s * Lf (0, 1) := by simp
  have htr : s * Lf (1, 0) - δ + Lg (0, 1) < 0 := by linarith
  have hdet : 0 < (s * Lf (1, 0) - δ) * Lg (0, 1) - s * Lf (0, 1) * Lg (1, 0) := by nlinarith
  refine ⟨htr, hdet, ?_⟩
  exact unifiedTrap_local_stability (F := fun k x => s * f k x - δ * k) hF hg hkss hxss
    (by rw [e1]; exact htr) (by rw [e1, e2]; exact hdet)

/-- Along the `ẋ = 0` locus `x = φ(k)`, `Φ(k) = f(k, φ(k))` has derivative `f_k + f_x φ'`. -/
theorem unifiedTrap_locus_deriv {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {k φ' : ℝ}
    (hf : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) L (k, φ k)) (hφ : HasDerivAt φ φ' k) :
    HasDerivAt (fun k => f k (φ k)) (L (1, 0) + L (0, 1) * φ') k := by
  have hpath : HasDerivAt (fun k => (k, φ k)) ((1 : ℝ), φ') k := (hasDerivAt_id k).prodMk hφ
  have := hf.comp_hasDerivAt k hpath
  rw [unifiedTrap_clm_apply, mul_one] at this
  exact this

/-- Acemoglu, Exercise 21.19(3), first part, MS p. 923: a bound on `f_x` giving a unique steady
state. Let `x = φ(k)` be the `ẋ = 0` locus (`g(k, x) = 0 ⟺ x = φ(k)` for `k > 0`). If at every
`k > 0`, `f_x φ'(k) < f(k, φ k)/k - f_k` (with `φ' = -g_k/g_x > 0` this bounds `f_x`), then there
is at most one steady state with `k > 0`. -/
theorem exercise_21_19_3_unique {f g : ℝ → ℝ → ℝ} {φ φ' : ℝ → ℝ} {Lf : ℝ → ℝ × ℝ →L[ℝ] ℝ}
    {s δ : ℝ} (hs : 0 < s)
    (hlocus : ∀ k, 0 < k → ∀ x, g k x = 0 ↔ x = φ k)
    (hf : ∀ k, 0 < k → HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) (Lf k) (k, φ k))
    (hφ : ∀ k, 0 < k → HasDerivAt φ (φ' k) k)
    (hbound : ∀ k, 0 < k → Lf k (0, 1) * φ' k < f k (φ k) / k - Lf k (1, 0))
    {k1 x1 k2 x2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2)
    (h1 : s * f k1 x1 - δ * k1 = 0) (hg1 : g k1 x1 = 0)
    (h2 : s * f k2 x2 - δ * k2 = 0) (hg2 : g k2 x2 = 0) : k1 = k2 ∧ x1 = x2 := by
  have hx1 := (hlocus k1 hk1 x1).mp hg1
  have hx2 := (hlocus k2 hk2 x2).mp hg2
  subst hx1 hx2
  -- `Φ(k)/k` is strictly decreasing on `(0, ∞)`
  have hΦ : ∀ k, 0 < k → HasDerivAt (fun k => f k (φ k) / k)
      (((Lf k (1, 0) + Lf k (0, 1) * φ' k) * k - f k (φ k) * 1) / k ^ 2) k :=
    fun k hk => (unifiedTrap_locus_deriv (hf k hk) (hφ k hk)).div (hasDerivAt_id k) hk.ne'
  have hanti : StrictAntiOn (fun k => f k (φ k) / k) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · intro k hk; exact (hΦ k hk).continuousAt.continuousWithinAt
    · intro k hk
      rw [interior_Ioi] at hk
      have hk' : 0 < k := hk
      rw [(hΦ k hk').deriv]
      apply div_neg_of_neg_of_pos _ (by positivity)
      have := hbound k hk'
      have h3 : (Lf k (0, 1) * φ' k) * k < (f k (φ k) / k - Lf k (1, 0)) * k :=
        mul_lt_mul_of_pos_right this hk'
      rw [sub_mul, div_mul_cancel₀ _ hk'.ne'] at h3
      linarith
  have hv1 : f k1 (φ k1) / k1 = δ / s := by field_simp; linarith
  have hv2 : f k2 (φ k2) / k2 = δ / s := by field_simp; linarith
  have hk : k1 = k2 := hanti.injOn hk1 hk2 (by rw [hv1, hv2])
  exact ⟨hk, by rw [hk]⟩

/-- If `V' ≤ -c V + β` with `c > 0`, `V ≥ 0` and `β(t) → 0`, then `V(t) → 0`. -/
theorem unifiedTrap_forced_decay {V V' β : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V' t) t) (hVnn : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hdec : ∀ t, 0 ≤ t → V' t ≤ -c * V t + β t) (hβ : Tendsto β atTop (𝓝 0)) :
    Tendsto V atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hβ (c * (ε / 3) / 2) (by positivity)
  set T := max T0 0 with hT
  have hT0' : 0 ≤ T := le_max_right _ _
  set A := V T + ε / 3 with hA
  have hApos : 0 < A := by have := hVnn T hT0'; rw [hA]; linarith
  have hcomp : ∀ t, T ≤ t → V t ≤ ε / 3 + A * Real.exp (-c * (t - T)) := by
    intro t ht
    have hB : ∀ s, HasDerivAt (fun s => ε / 3 + A * Real.exp (-c * (s - T)))
        (-c * (A * Real.exp (-c * (s - T)))) s := by
      intro s
      have := ((((hasDerivAt_id s).sub_const T).const_mul (-c)).exp.const_mul A).const_add (ε / 3)
      refine this.congr_deriv ?_
      simp only [id]
      ring
    refine image_le_of_deriv_right_lt_deriv_boundary (a := T) (b := t)
      (fun s hs => (hV s (hT0'.trans hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => (hV s (hT0'.trans hs.1)).hasDerivWithinAt) ?_ hB ?_ ⟨ht, le_rfl⟩
    · simp only [sub_self, mul_zero, Real.exp_zero, mul_one, hA]; linarith
    · intro s hs hEq
      have hβs := hT0 s (le_trans (le_max_left _ _) hs.1)
      rw [Real.dist_eq, sub_zero] at hβs
      have hβs' : β s < c * (ε / 3) / 2 := (abs_lt.mp hβs).2
      have := hdec s (hT0'.trans hs.1)
      rw [hEq] at this
      nlinarith
  have hexp : Tendsto (fun t => A * Real.exp (-c * (t - T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => -c * (t - T)) atTop atBot :=
      (tendsto_atTop_add_const_right _ (-T) tendsto_id).const_mul_atTop_of_neg (by linarith)
    have := (Real.tendsto_exp_atBot.comp h1).const_mul A
    simpa using this
  obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.mp hexp (ε / 3) (by positivity)
  refine ⟨max T T1, fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have h1 := hT1 t (le_trans (le_max_right _ _) ht)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  have h2 := hcomp t htT
  have h3 := hVnn t (hT0'.trans htT)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]
  linarith

/-- Acemoglu, §21.7, MS p. 909 (Figure 21.10): with `f_x ≡ 0` (`f(k, x) = F(k)`, a neoclassical
technology), `g` uniformly mean-reverting (`(g(k,x) - g(k,y))(x - y) ≤ -c (x-y)²`) and Lipschitz in
`k`, every path with `k(0) > 0` converges to the steady state `(k*, x*)`, `k*` the Solow steady
state and `g(k*, x*) = 0`. -/
theorem section_21_7_global_stability_fx_zero {F : ℝ → ℝ} (hF : Solow1956.Neoclassical.Technology F)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {g : ℝ → ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hmr : ∀ k x y, (g k x - g k y) * (x - y) ≤ -c * (x - y) ^ 2)
    (hlip : ∀ k k' x, |g k x - g k' x| ≤ L * |k - k'|) {xs : ℝ}
    (hss : g (Solow1956.Neoclassical.steadyCapital hF s δ) xs = 0) {k x : ℝ → ℝ}
    (hk0 : 0 < k 0) (hknn : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hpath : ∀ t, 0 ≤ t → HasDerivAt k (s * F (k t) - δ * k t) t ∧
      HasDerivAt x (g (k t) (x t)) t) :
    Tendsto k atTop (𝓝 (Solow1956.Neoclassical.steadyCapital hF s δ)) ∧
      Tendsto x atTop (𝓝 xs) := by
  set ks := Solow1956.Neoclassical.steadyCapital hF s δ
  have hk : Tendsto k atTop (𝓝 ks) :=
    Solow1956.Neoclassical.every_path_converges hF hs hδ hk0 hknn (fun t ht => (hpath t ht).1)
  refine ⟨hk, ?_⟩
  have hV : ∀ t, 0 ≤ t → HasDerivAt (fun t => (x t - xs) ^ 2)
      (2 * (x t - xs) * g (k t) (x t)) t := by
    intro t ht
    have := ((hpath t ht).2.sub_const xs).pow 2
    refine this.congr_deriv ?_
    simp
  have hdec : ∀ t, 0 ≤ t → 2 * (x t - xs) * g (k t) (x t) ≤
      -c * (x t - xs) ^ 2 + L ^ 2 * (k t - ks) ^ 2 / c := by
    intro t _
    have h1 := hmr (k t) (x t) xs
    have h2 := hlip (k t) ks xs
    rw [hss, sub_zero] at h2
    have h3 : 2 * (x t - xs) * g (k t) xs ≤ 2 * |x t - xs| * (L * |k t - ks|) := by
      have := neg_abs_le (g (k t) xs)
      have h4 : (x t - xs) * g (k t) xs ≤ |x t - xs| * |g (k t) xs| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg (x t - xs)]
    have h5 := unifiedTrap_amgm (x := |x t - xs|) (y := L * |k t - ks|) hc
    rw [sq_abs, mul_pow, sq_abs] at h5
    nlinarith
  have hβ : Tendsto (fun t => L ^ 2 * (k t - ks) ^ 2 / c) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => k t - ks) atTop (𝓝 0) := by
      have := hk.sub_const ks; rwa [sub_self] at this
    have := ((h1.pow 2).const_mul (L ^ 2)).div_const c
    simpa using this
  have hV0 := unifiedTrap_forced_decay hc hV (fun t _ => sq_nonneg _) hdec hβ
  have : Tendsto (fun t => |x t - xs|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hV0.sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using this

/-- The convergence theorem for planar cooperative systems on an open set `U` (Hirsch; Smith,
*Monotone Dynamical Systems*, 1995, Ch. 3), for one system: every solution on `[0, ∞)` whose orbit
stays in a compact subset of `U` converges to an equilibrium in `U`. -/
def unifiedTrap_CooperativeConvergenceFor (F G : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ k x : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt k (F (k t) (x t)) t ∧ HasDerivAt x (G (k t) (x t)) t) →
    (∃ C ⊆ U, IsCompact C ∧ ∀ t, 0 ≤ t → (k t, x t) ∈ C) →
    ∃ p ∈ U, F p.1 p.2 = 0 ∧ G p.1 p.2 = 0 ∧ Tendsto k atTop (𝓝 p.1) ∧ Tendsto x atTop (𝓝 p.2)

/-- The planar cooperative convergence theorem, as a statement: for `C¹` vector fields on an open
set `U` with `∂F/∂x ≥ 0` and `∂G/∂k ≥ 0` (cooperative), `unifiedTrap_CooperativeConvergenceFor`.
Not in Mathlib and not proved here (programme decision 6); used for Exercise 21.19(3). -/
def unifiedTrap_CooperativeConvergence : Prop :=
  ∀ (F G : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (LF LG : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ), IsOpen U →
    (∀ p ∈ U, HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2) (LF p) p ∧
      HasFDerivAt (fun q : ℝ × ℝ => G q.1 q.2) (LG p) p) →
    ContinuousOn LF U → ContinuousOn LG U →
    (∀ p ∈ U, 0 ≤ LF p (0, 1) ∧ 0 ≤ LG p (1, 0)) →
    unifiedTrap_CooperativeConvergenceFor F G U

/-- Proved instance of the deferred statement: the `f_x ≡ 0` systems of Figure 21.10 (a
cooperative system with `∂F/∂x = 0`) satisfy `unifiedTrap_CooperativeConvergenceFor` on
`U = (0, ∞) × ℝ`. -/
theorem unifiedTrap_cooperativeConvergence_fx_zero {F : ℝ → ℝ}
    (hF : Solow1956.Neoclassical.Technology F) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {g : ℝ → ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hmr : ∀ k x y, (g k x - g k y) * (x - y) ≤ -c * (x - y) ^ 2)
    (hlip : ∀ k k' x, |g k x - g k' x| ≤ L * |k - k'|) {xs : ℝ}
    (hss : g (Solow1956.Neoclassical.steadyCapital hF s δ) xs = 0) :
    unifiedTrap_CooperativeConvergenceFor (fun k _ => s * F k - δ * k) g (Ioi 0 ×ˢ univ) := by
  intro k x hpath ⟨C, hCU, _, hC⟩
  have hkpos : ∀ t, 0 ≤ t → 0 < k t := fun t ht => (hCU (hC t ht)).1
  obtain ⟨hk, hx⟩ := section_21_7_global_stability_fx_zero hF hs hδ hc hmr hlip hss
    (hkpos 0 le_rfl) (fun t ht => (hkpos t ht).le) hpath
  have hspec := Solow1956.Neoclassical.steadyCapital_spec hF hs hδ
  refine ⟨(Solow1956.Neoclassical.steadyCapital hF s δ, xs), ⟨hspec.1, trivial⟩, ?_, hss, hk, hx⟩
  have := hspec.2
  unfold Solow1956.Neoclassical.rate at this
  exact this

/-- Acemoglu, Exercise 21.19(3), second part, MS p. 923, and §21.7, MS p. 911 (Figure 21.12),
conditional on the deferred planar cooperative convergence theorem: if (21.66)–(21.67) is
cooperative on `U` (`f_x ≥ 0`, `g_k ≥ 0`, `C¹`) and `(k*, x*)` is its only steady state in `U`,
every solution whose orbit stays in a compact subset of `U` converges to `(k*, x*)`. -/
theorem exercise_21_19_3_global (hCC : unifiedTrap_CooperativeConvergence)
    {f g : ℝ → ℝ → ℝ} {s δ ks xs : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Lf Lg : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} (hs : 0 ≤ s)
    (hd : ∀ p ∈ U, HasFDerivAt (fun q : ℝ × ℝ => f q.1 q.2) (Lf p) p ∧
      HasFDerivAt (fun q : ℝ × ℝ => g q.1 q.2) (Lg p) p)
    (hcf : ContinuousOn Lf U) (hcg : ContinuousOn Lg U)
    (hcoop : ∀ p ∈ U, 0 ≤ Lf p (0, 1) ∧ 0 ≤ Lg p (1, 0))
    (huniq : ∀ p ∈ U, s * f p.1 p.2 - δ * p.1 = 0 → g p.1 p.2 = 0 → p = (ks, xs))
    {k x : ℝ → ℝ}
    (hpath : ∀ t, 0 ≤ t → HasDerivAt k (s * f (k t) (x t) - δ * k t) t ∧
      HasDerivAt x (g (k t) (x t)) t)
    (hbdd : ∃ C ⊆ U, IsCompact C ∧ ∀ t, 0 ≤ t → (k t, x t) ∈ C) :
    Tendsto k atTop (𝓝 ks) ∧ Tendsto x atTop (𝓝 xs) := by
  have hF : ∀ p ∈ U, HasFDerivAt (fun q : ℝ × ℝ => s * f q.1 q.2 - δ * q.1)
      (s • Lf p - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    fun p hp => ((hd p hp).1.const_smul s).sub ((hasFDerivAt_fst).const_smul δ)
  have hcont : ContinuousOn (fun p => s • Lf p - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) U :=
    (hcf.const_smul s).sub continuousOn_const
  obtain ⟨p, hpU, hp1, hp2, hk, hx⟩ := hCC (fun k x => s * f k x - δ * k) g U
    (fun p => s • Lf p - δ • ContinuousLinearMap.fst ℝ ℝ ℝ) Lg hU
    (fun p hp => ⟨hF p hp, (hd p hp).2⟩) hcont hcg
    (fun p hp => ⟨by simpa using mul_nonneg hs (hcoop p hp).1, (hcoop p hp).2⟩) k x hpath hbdd
  have := huniq p hpU hp1 hp2
  subst this
  exact ⟨hk, hx⟩

theorem unifiedTrap_example_F_deriv {k x : ℝ} (hk : 0 < k) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun p : ℝ × ℝ => Real.sqrt p.1 * (1 + p.2) - 5 / 2 * p.1) L (k, x) ∧
        L (1, 0) = (1 + x) / (2 * Real.sqrt k) - 5 / 2 ∧ L (0, 1) = Real.sqrt k := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => Real.sqrt p.1)
      ((1 / (2 * Real.sqrt k)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (k, x) :=
    (Real.hasDerivAt_sqrt hk.ne').comp_hasFDerivAt (k, x) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => 1 + p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (k, x) :=
    hasFDerivAt_snd.const_add 1
  have h3 := (h1.mul h2).sub (hasFDerivAt_fst.const_smul (5 / 2 : ℝ))
  refine ⟨_, h3, ?_, ?_⟩
  · simp; ring
  · simp

theorem unifiedTrap_example_G_deriv {k x : ℝ} :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.1 - p.2) L (k, x) ∧
      L (1, 0) = 1 ∧ L (0, 1) = -1 :=
  ⟨_, hasFDerivAt_fst.sub hasFDerivAt_snd, by simp, by simp⟩

/-- Acemoglu, Exercise 21.19(4), MS p. 923: a parameterised example with multiple steady states.
`f(k, x) = √k (1 + x)` (concave in `k`, increasing in `x`), `g(k, x) = k - x`, `s = 1`, `δ = 5/2`:
`(1/4, 1/4)` and `(4, 4)` are steady states; the low one has Jacobian trace `-9/4 < 0` and
determinant `3/4 > 0` and is locally asymptotically stable, the high one has determinant `-3/4`
(a saddle). Multiplicity needs a strong effect of `x` on output (`f_x = √k` large relative to
`(δ - f_k)(-g_x)/g_k` at the high steady state). -/
theorem exercise_21_19_4 :
    (Real.sqrt (1 / 4) * (1 + 1 / 4) - 5 / 2 * (1 / 4 : ℝ) = 0 ∧ (1 / 4 : ℝ) - 1 / 4 = 0) ∧
      (Real.sqrt 4 * (1 + 4) - 5 / 2 * (4 : ℝ) = 0 ∧ (4 : ℝ) - 4 = 0) ∧
      (∃ η > 0, ∀ k x : ℝ → ℝ,
        (∀ t, 0 ≤ t → HasDerivAt k (Real.sqrt (k t) * (1 + x t) - 5 / 2 * k t) t ∧
          HasDerivAt x (k t - x t) t) →
        (k 0 - 1 / 4) ^ 2 + (x 0 - 1 / 4) ^ 2 < η →
        Tendsto k atTop (𝓝 (1 / 4)) ∧ Tendsto x atTop (𝓝 (1 / 4))) ∧
      ((1 + 4) / (2 * Real.sqrt 4) - 5 / 2) * (-1 : ℝ) - Real.sqrt 4 * 1 < 0 := by
  have hs14 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine ⟨⟨by rw [hs14]; norm_num, by norm_num⟩, ⟨by rw [hs4]; norm_num, by norm_num⟩, ?_,
    by rw [hs4]; norm_num⟩
  obtain ⟨LF, hLF, hF1, hF2⟩ := unifiedTrap_example_F_deriv (x := 1 / 4) (k := 1 / 4) (by norm_num)
  obtain ⟨LG, hLG, hG1, hG2⟩ := unifiedTrap_example_G_deriv (k := (1 / 4 : ℝ)) (x := 1 / 4)
  rw [hs14] at hF1 hF2
  exact unifiedTrap_local_stability (F := fun k x => Real.sqrt k * (1 + x) - 5 / 2 * k)
    (G := fun k x => k - x) hLF hLG (by rw [hs14]; norm_num) (by norm_num)
    (by rw [hF1, hG2]; norm_num) (by rw [hF1, hF2, hG1, hG2]; norm_num)

end UnifiedTrap

end Acemoglu.DevelopmentTraps
