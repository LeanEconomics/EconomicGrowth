/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.CostateEnvelopeDiscounted
import AcemogluOptimalControl.CostateEnvelopeFiniteHorizon

/-! # Costate envelope: instances and counterexamples

Instances with the value function in closed form:
* `theorem_7_14_envelope_instance`: `F = x − y²/2`, `G = y`, `V = z + 1/2`;
* `costateEnvelope_log_instance`: `u = log c`, `k̇ = Ak − c`, `V = log(ρk)/ρ + (A − ρ)/ρ²`;
* `costateEnvelope_finiteHorizon_instance`: a free-endpoint problem on `[0, 1]`.

Hypotheses that cannot be dropped (each problem has a finite value and an optimal pair):
* concavity: `costateEnvelope_nonconcave_counterexample`;
* `g_y ≠ 0`: `costateEnvelope_uncontrollable_counterexample`;
* an interior control: `costateEnvelope_corner_counterexample`.
-/

namespace Acemoglu.OptimalControl

open MeasureTheory Filter Topology Set

section CostateEnvelopeInstances

/-- `∫_0^T e^{−ρt}(a + bt)dt → a/ρ + b/ρ²` for `ρ > 0`. -/
theorem costateEnvelope_integral_lin {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (a + b * t)) atTop
      (𝓝 (a / ρ + b / ρ ^ 2)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => -(Real.exp (-ρ * t) * (a / ρ + b / ρ ^ 2 + b / ρ * t)))
      (Real.exp (-ρ * t) * (a + b * t)) t := by
    intro t
    have h1 := ((hasDerivAt_id t).const_mul (-ρ)).exp
    have h2 := ((hasDerivAt_id t).const_mul (b / ρ)).const_add (a / ρ + b / ρ ^ 2)
    refine (h1.mul h2).neg.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hval : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (a + b * t) =
      a / ρ + b / ρ ^ 2 - Real.exp (-ρ * T) * (a / ρ + b / ρ ^ 2 + b / ρ * T) := by
    intro T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  have h0 : Tendsto (fun T : ℝ => Real.exp (-ρ * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have h1 : Tendsto (fun T : ℝ => Real.exp (-ρ * T) * T) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hρ)
    have h3 := h2.const_mul ρ⁻¹
    rw [mul_zero] at h3
    refine h3.congr fun T => ?_
    simp only [Function.comp_apply, id, pow_one, neg_mul]
    field_simp
  simp_rw [hval]
  have h4 := ((h0.mul_const (a / ρ + b / ρ ^ 2)).add (h1.const_mul (b / ρ))).const_sub
    (a / ρ + b / ρ ^ 2)
  simp only [zero_mul, mul_zero, add_zero, sub_zero] at h4
  refine h4.congr fun T => ?_
  ring

/-- **Instance of the theorems without constraints** (`theorem_7_14_envelope`,
`theorem_7_14_envelope_tvc`): `F = x − y²/2`, `G = y`, `ρ = 1`, `x₁ = 0`, from any `x₀`. The path
`x̂ = x₀ + t`, `ŷ = 1` with `μ = 1` satisfies every hypothesis: it is optimal, the value is finite,
(7.52) and (7.53) hold, `V(0, z) = z + 1/2` for every `z`, so `V_x = 1 = μ`, and
`e^{−t}μx̂ → 0`. -/
theorem theorem_7_14_envelope_instance (x0 : ℝ) :
    InfHorizonOptimal (discountedF 1 fun z v => z - v ^ 2 / 2)
        (autonomousG fun z v => 0 * z + 1 * v + 0) 0 x0 0 (fun t => x0 + t) (fun _ => 1) ∧
      CostateEnvelopeFiniteValue (fun _ => univ) (discountedF 1 fun z v => z - v ^ 2 / 2)
        (autonomousG fun z v => 0 * z + 1 * v + 0) 0 x0 0 ∧
      infHorizonValue (discountedF 1 fun z v => z - v ^ 2 / 2)
        (autonomousG fun z v => 0 * z + 1 * v + 0) 0 0 x0 = x0 + 1 / 2 ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun z => infHorizonValue (discountedF 1 fun z v => z - v ^ 2 / 2)
        (autonomousG fun z v => 0 * z + 1 * v + 0) 0 0 z) 1 (x0 + t)) ∧
      Tendsto (fun t => Real.exp (-1 * t) * 1 * (x0 + t - 0)) atTop (𝓝 0) := by
  have hC1 : variational_C1 (fun _ z v => z - v ^ 2 / 2) (fun _ _ _ => (1 : ℝ))
      (fun _ _ v => -v) := by
    refine ⟨fun t z v => ?_, fun t z v => ?_, by fun_prop, by fun_prop, by fun_prop⟩
    · simpa using (hasDerivAt_id z).sub_const (v ^ 2 / 2)
    · refine (((hasDerivAt_pow 2 v).div_const 2).const_sub z).congr_deriv ?_
      simp
  have hFc : ConcaveOn ℝ univ (fun q : ℝ × ℝ => q.1 - q.2 ^ 2 / 2) := by
    refine ⟨convex_univ, fun p _ q _ α β hα hβ hαβ => ?_⟩
    simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    have hβ' : β = 1 - α := by linarith
    subst hβ'
    nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (p.2 - q.2))]
  have hlim := costateEnvelope_integral_lin one_pos (x0 - 1 / 2) 1
  have hflow : (fun t => discountedF 1 (fun z v => z - v ^ 2 / 2) t (x0 + t) 1) =
      fun t => Real.exp (-1 * t) * (x0 - 1 / 2 + 1 * t) := by
    funext t
    simp only [discountedF]
    ring
  have hlim' : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      discountedF 1 (fun z v => z - v ^ 2 / 2) t (x0 + t) 1) atTop (𝓝 (x0 + 1 / 2)) := by
    simp_rw [hflow]
    convert hlim using 2
    ring
  have hadm : InfHorizonAdmissible (discountedF 1 fun z v => z - v ^ 2 / 2)
      (autonomousG fun z v => 0 * z + 1 * v + 0) 0 x0 0 (fun t => x0 + t) (fun _ => 1) := by
    refine InfHorizonAdmissible.of_continuous (by simp) (by fun_prop) (fun t _ => ?_)
      (by rw [hflow]; fun_prop) (by simp only [autonomousG]; fun_prop) (fun ε hε => ?_)
      ⟨_, hlim'⟩
    · refine ((hasDerivAt_id t).const_add x0).congr_deriv ?_
      simp [autonomousG]
    · filter_upwards [eventually_ge_atTop (-x0)] with t ht
      linarith
  have hR := costateEnvelope_affine_reduced (f := discountedF 1 fun z v => z - v ^ 2 / 2)
    (a := fun _ => 0) (b := fun _ => 1) (c := fun _ => 0) (I := univ) isOpen_univ
    (fun t => by
      simpa only [discountedF, smul_eq_mul, univ_prod_univ] using
        hFc.smul (Real.exp_pos (-1 * t)).le)
    (Continuous.continuousOn (by simp only [discountedF]; fun_prop)) continuous_const
    continuous_const continuous_const (fun _ => one_ne_zero)
  have hE := costateEnvelope_affine_extremal (J := Ici 0) (xh := fun t => x0 + t)
    (yh := fun _ => 1) (lam := fun t => Real.exp (-1 * t) * 1) hR continuous_const
    continuous_const continuous_const (fun _ => one_ne_zero) (by fun_prop) continuousOn_const
    (fun _ _ => mem_univ _) (fun t _ => by
      have := (variational_hasFDerivAt hC1 t (x0 + t) 1).const_mul (Real.exp (-1 * t))
      refine HasFDerivAt.congr_fderiv this
        (g' := (Real.exp (-1 * t) * 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (Real.exp (-1 * t) * -1) • ContinuousLinearMap.snd ℝ ℝ ℝ) ?_
      ext <;> simp) (by fun_prop) (by fun_prop) (fun t _ => by ring)
    (fun t _ => costateEnvelope_present_costate (μ := fun _ => 1)
      ((hasDerivAt_const t (1 : ℝ)).congr_deriv (by ring)))
  have hK : (fun _ : ℝ => (univ : Set ℝ) ×ˢ (univ : Set ℝ)) = fun _ => univ := by
    funext _
    exact univ_prod_univ
  rw [hK] at hR
  have hadm' := costateEnvelope_admissible_univ.2 hadm
  have h0 : Tendsto (fun t : ℝ => Real.exp (-1 * t) * 1 * (x0 + t - 0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-1 * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h3 := (h1.const_mul x0).add h2
    rw [mul_zero, add_zero] at h3
    refine h3.congr fun t => ?_
    rw [pow_one, neg_one_mul]
    ring
  have hexp : Tendsto (fun T : ℝ => Real.exp (-1 * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hbound : ∀ x : ℝ → ℝ, infHorizon_LimGe x 0 → ∀ ε > 0, ∀ᶠ t in atTop,
      Real.exp (-1 * t) * 1 * (x0 + t - x t) ≤ ε := by
    intro x hx ε hε
    have h2 := h0.add hexp
    rw [add_zero] at h2
    filter_upwards [hx 1 one_pos, h2.eventually (gt_mem_nhds hε)] with t h3 h4
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-1 * t)).le
    linarith
  have hbest : ∀ t : ℝ, 0 ≤ t → discountedF 1 (fun z v => z - v ^ 2 / 2) t (x0 + t)
      (((0 * (x0 + t) + 1 * 1 + 0) - 0 * (x0 + t) - 0) / 1) =
        discountedF 1 (fun z v => z - v ^ 2 / 2) t (x0 + t) 1 := fun t _ => by
    congr 1
    ring
  have hfin := costateEnvelope_finiteValue hR hE hadm' hbest fun x y _ hfl =>
    ⟨1, (hbound x hfl.limGe 1 one_pos).frequently⟩
  have hopt := costateEnvelope_sufficient hR hE hadm' hbest fun x y hxy ε hε =>
    (hbound x hxy.1.limGe ε hε).frequently
  have hopt' : InfHorizonOptimal (discountedF 1 fun z v => z - v ^ 2 / 2)
      (autonomousG fun z v => 0 * z + 1 * v + 0) 0 x0 0 (fun t => x0 + t) (fun _ => 1) :=
    costateEnvelope_optimal_univ.1 hopt
  refine ⟨hopt', hfin, ?_, ?_, h0⟩
  · rw [infHorizonValue_eq_of_optimal hopt']
    exact infHorizonPayoff_eq_of_tendsto hlim'
  · exact (theorem_7_14_envelope (μ := fun _ => 1) hC1 hFc one_ne_zero hopt' continuousOn_const
      hfin (fun t _ => by ring) fun t _ => (hasDerivAt_const t (1 : ℝ)).congr_deriv (by ring)).2.1

/-- **Log utility and linear technology**: `u = log c`, `k̇ = Ak − c`, `k, c > 0`, `ρ > 0`. From
`k₀ > 0` the path `k̂ = k₀e^{(A−ρ)t}`, `ĉ = ρk̂` is optimal, the value is finite, and
`V(k₀) = log(ρk₀)/ρ + (A − ρ)/ρ²`. The envelope theorem gives `V'(k̂(t)) = u'(ĉ(t)) = 1/(ρk̂(t))`,
which is the derivative of the closed form. -/
theorem costateEnvelope_log_instance {A ρ k0 : ℝ} (hρ : 0 < ρ) (hk0 : 0 < k0) :
    CostateEnvelopeOptimal (fun _ => Ioi 0 ×ˢ Ioi 0) (discountedF ρ fun _ c => Real.log c)
        (autonomousG fun k c => A * k - c) 0 k0 0 (fun t => k0 * Real.exp ((A - ρ) * t))
        (fun t => ρ * (k0 * Real.exp ((A - ρ) * t))) ∧
      CostateEnvelopeFiniteValue (fun _ => Ioi 0 ×ˢ Ioi 0) (discountedF ρ fun _ c => Real.log c)
        (autonomousG fun k c => A * k - c) 0 k0 0 ∧
      costateEnvelopeValue (fun _ => Ioi 0 ×ˢ Ioi 0) (discountedF ρ fun _ c => Real.log c)
        (autonomousG fun k c => A * k - c) 0 0 k0 = Real.log (ρ * k0) / ρ + (A - ρ) / ρ ^ 2 ∧
      ∀ t, 0 ≤ t → HasDerivAt (fun z => costateEnvelopeValue (fun _ => Ioi 0 ×ˢ Ioi 0)
        (discountedF ρ fun _ c => Real.log c) (autonomousG fun k c => A * k - c) 0 0 z)
        (ρ * (k0 * Real.exp ((A - ρ) * t)))⁻¹ (k0 * Real.exp ((A - ρ) * t)) := by
  set kh : ℝ → ℝ := fun t => k0 * Real.exp ((A - ρ) * t) with hkh
  have hkpos : ∀ t, 0 < kh t := fun t => by positivity
  have hcpos : ∀ t, 0 < ρ * kh t := fun t => mul_pos hρ (hkpos t)
  have hkd : ∀ t, HasDerivAt kh ((A - ρ) * kh t) t := fun t => by
    refine (((hasDerivAt_id t).const_mul (A - ρ)).exp.const_mul k0).congr_deriv ?_
    simp only [hkh, id]
    ring
  have hkc : Continuous kh := by simp only [hkh]; fun_prop
  have hlog : ∀ t, Real.log (ρ * kh t) = Real.log (ρ * k0) + (A - ρ) * t := fun t => by
    simp only [hkh]
    rw [← mul_assoc, Real.log_mul (mul_pos hρ hk0).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hflow : (fun t => discountedF ρ (fun _ c => Real.log c) t (kh t) (ρ * kh t)) =
      fun t => Real.exp (-ρ * t) * (Real.log (ρ * k0) + (A - ρ) * t) := by
    funext t
    simp only [discountedF, hlog]
  have hlim : Tendsto (fun T => ∫ t in (0 : ℝ)..T,
      discountedF ρ (fun _ c => Real.log c) t (kh t) (ρ * kh t)) atTop
      (𝓝 (Real.log (ρ * k0) / ρ + (A - ρ) / ρ ^ 2)) := by
    simp_rw [hflow]
    exact costateEnvelope_integral_lin hρ _ _
  have hadm : CostateEnvelopeAdmissible (fun _ => Ioi 0 ×ˢ Ioi 0)
      (discountedF ρ fun _ c => Real.log c) (autonomousG fun k c => A * k - c) 0 k0 0 kh
      (fun t => ρ * kh t) := by
    refine ⟨InfHorizonAdmissible.of_continuous (by simp [hkh]) hkc.continuousOn
      (fun t _ => (hkd t).congr_deriv (by simp only [autonomousG]; ring))
      (by rw [hflow]; fun_prop) (by simp only [autonomousG]; fun_prop)
      (fun ε hε => Eventually.of_forall fun t => by linarith [hkpos t]) ⟨_, hlim⟩,
      fun t _ => ⟨hkpos t, hcpos t⟩⟩
  have hφ : ConcaveOn ℝ (Ioi 0) (fun k => A * k) :=
    ⟨convex_Ioi 0, fun p _ q _ α β _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have hu : ConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hum : MonotoneOn Real.log (Ioi 0) := Real.strictMonoOn_log.monotoneOn
  have hφd : ∀ k ∈ Ioi (0 : ℝ), HasDerivAt (fun k => A * k) ((fun _ => A) k) k := fun k _ => by
    simpa using (hasDerivAt_id k).const_mul A
  have hud : ∀ c, 0 < c → HasDerivAt Real.log ((fun c => c⁻¹) c) c :=
    fun c hc => Real.hasDerivAt_log hc.ne'
  have hadj : ∀ t, 0 ≤ t → HasDerivAt (fun t => (ρ * kh t)⁻¹)
      (ρ * (ρ * kh t)⁻¹ - (ρ * kh t)⁻¹ * (fun _ => A) (kh t)) t := fun t _ => by
    refine (((hkd t).const_mul ρ).inv (hcpos t).ne').congr_deriv ?_
    have := (hkpos t).ne'
    field_simp
    ring
  have hR := costateEnvelope_growth_reduced (ρ := ρ) isOpen_Ioi hφ hu hum
  have hE := costateEnvelope_growth_extremal (ρ := ρ) (μ := fun t => (ρ * kh t)⁻¹) isOpen_Ioi hφ
    hu hum hkc.continuousOn (hkc.const_mul ρ).continuousOn (fun t _ => hkpos t)
    (fun t _ => hcpos t) hφd continuousOn_const hud (fun _ _ => rfl) hadj
  have hexp : Tendsto (fun T : ℝ => Real.exp (-ρ * T) * ρ⁻¹) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hρ))).mul_const ρ⁻¹
    simpa using this
  have hbound : ∀ x : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < x t) → ∀ ε > 0, ∀ᶠ t in atTop,
      Real.exp (-ρ * t) * (ρ * kh t)⁻¹ * (kh t - x t) ≤ ε := by
    intro x hx ε hε
    filter_upwards [hexp.eventually (gt_mem_nhds hε), eventually_ge_atTop 0] with t h1 h2
    have h3 : 0 ≤ Real.exp (-ρ * t) * (ρ * kh t)⁻¹ * x t :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_pos.2 (hcpos t)).le) (hx t h2).le
    have h4 : (ρ * kh t)⁻¹ * kh t = ρ⁻¹ := by
      have := (hkpos t).ne'
      field_simp
    have h5 : Real.exp (-ρ * t) * (ρ * kh t)⁻¹ * kh t = Real.exp (-ρ * t) * ρ⁻¹ := by
      rw [mul_assoc, h4]
    linarith
  have hbest : ∀ t : ℝ, 0 ≤ t → discountedF ρ (fun _ c => Real.log c) t (kh t)
      (A * kh t - (A * kh t - ρ * kh t)) =
        discountedF ρ (fun _ c => Real.log c) t (kh t) (ρ * kh t) := fun t _ => by
    rw [sub_sub_cancel]
  have hfin := costateEnvelope_finiteValue hR hE hadm hbest fun x y _ hfl =>
    ⟨1, (hbound x (fun t ht => (hfl.mem t ht).1) 1 one_pos).frequently⟩
  have hopt := costateEnvelope_sufficient hR hE hadm hbest fun x y hxy ε hε =>
    (hbound x (fun t ht => (hxy.2 t ht).1) ε hε).frequently
  refine ⟨hopt, hfin, ?_, ?_⟩
  · rw [costateEnvelopeValue_eq hopt]
    exact infHorizonPayoff_eq_of_tendsto hlim
  · exact (costateEnvelope_growth (μ := fun t => (ρ * kh t)⁻¹) isOpen_Ioi hφ hu hum hopt
      (hkc.const_mul ρ).continuousOn hfin hφd continuousOn_const hud (fun _ _ => rfl) hadj).1

/-- Finite-horizon instance (free endpoint): `f = x − y²/2`, `g = y` on `[0, 1]`, from `x(0) = 0`.
With `λ = 1 − t`, `ŷ = 1 − t`, `x̂ = t − t²/2`, the conclusion of `costateEnvelope_finiteHorizon`
is `V_x(T, x̂(T)) = 1 − T` for `T ∈ [0, 1)`. -/
theorem costateEnvelope_finiteHorizon_instance {T : ℝ} (h0 : 0 ≤ T) (h1 : T < 1) :
    HasDerivAt (fun z => costateEnvelopeFHValue (fun _ => univ) (fun _ x y => x - y ^ 2 / 2)
      (fun _ z v => 0 * z + 1 * v + 0) univ 1 T z) (1 - T) (T - T ^ 2 / 2) := by
  have hC1 : variational_C1 (fun _ z v => z - v ^ 2 / 2) (fun _ _ _ => (1 : ℝ))
      (fun _ _ v => -v) := by
    refine ⟨fun t z v => ?_, fun t z v => ?_, by fun_prop, by fun_prop, by fun_prop⟩
    · simpa using (hasDerivAt_id z).sub_const (v ^ 2 / 2)
    · refine (((hasDerivAt_pow 2 v).div_const 2).const_sub z).congr_deriv ?_
      simp
  have hFc : ConcaveOn ℝ univ (fun q : ℝ × ℝ => q.1 - q.2 ^ 2 / 2) := by
    refine ⟨convex_univ, fun p _ q _ α β hα hβ hαβ => ?_⟩
    simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    have hβ' : β = 1 - α := by linarith
    subst hβ'
    nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (p.2 - q.2))]
  have hR := costateEnvelope_affine_reduced (f := fun _ z v => z - v ^ 2 / 2)
    (a := fun _ => 0) (b := fun _ => 1) (c := fun _ => 0) (I := univ) isOpen_univ
    (fun t => by simpa only [univ_prod_univ] using hFc)
    (Continuous.continuousOn (by fun_prop)) continuous_const
    continuous_const continuous_const (fun _ => one_ne_zero)
  have hE := costateEnvelope_affine_extremal (J := Icc 0 1) (xh := fun t => t - t ^ 2 / 2)
    (yh := fun t => 1 - t) (lam := fun t => 1 - t) hR continuous_const
    continuous_const continuous_const (fun _ => one_ne_zero) (by fun_prop) (by fun_prop)
    (fun _ _ => mem_univ _) (fun t _ => variational_hasFDerivAt hC1 t (t - t ^ 2 / 2) (1 - t))
    (by fun_prop) (by fun_prop) (fun t _ => by ring)
    (fun t _ => ((hasDerivAt_id t).const_sub 1).congr_deriv (by ring))
  have hK : (fun _ : ℝ => (univ : Set ℝ) ×ˢ (univ : Set ℝ)) = fun _ => univ := by
    funext _
    exact univ_prod_univ
  rw [hK] at hR
  have hseg : CostateEnvelopeSegment (fun _ => univ) (fun _ x y => x - y ^ 2 / 2)
      (fun _ z v => 0 * z + 1 * v + 0) 0 1 (fun t => t - t ^ 2 / 2) (fun t => 1 - t) := by
    refine ⟨by fun_prop, ⟨∅, countable_empty, fun t _ _ => ?_⟩, fun _ _ => mem_univ _,
      Continuous.intervalIntegrable (by fun_prop) _ _,
      Continuous.intervalIntegrable (by fun_prop) _ _⟩
    refine ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
    simp
  exact (costateEnvelope_finiteHorizon (E := univ) hR hE hseg (mem_univ _)
    (fun t _ => by ring_nf) (fun e _ => by simp) h0 h1).2.2

end CostateEnvelopeInstances

section CostateEnvelopeCounterexamples

/-- The integral of a nonpositive function over `[0, T]` is nonpositive. -/
theorem costateEnvelope_integral_nonpos {h : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hh : ∀ t ∈ Icc 0 T, h t ≤ 0) : ∫ t in (0 : ℝ)..T, h t ≤ 0 := by
  have := intervalIntegral.integral_nonneg (μ := volume) hT fun t ht => neg_nonneg.2 (hh t ht)
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- If all truncated payoffs of admissible pairs are `≤ 0`, so are the payoffs, and the value is
finite. -/
theorem costateEnvelope_nonpos {K : ℝ → Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ → ℝ} {x0 x1 : ℝ}
    (h : ∀ x y, x 0 = x0 → CostateEnvelopeFlow K f g 0 x1 x y →
      ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, f t (x t) (y t) ≤ 0) :
    CostateEnvelopeFiniteValue K f g 0 x0 x1 ∧
      ∀ x y, CostateEnvelopeAdmissible K f g 0 x0 x1 x y → infHorizonPayoff f 0 x y ≤ 0 := by
  refine ⟨fun x y hx hfl hinf => ?_, fun x y hxy => ?_⟩
  · obtain ⟨T, h1, h2⟩ := ((hinf.eventually (eventually_gt_atTop 0)).and
      (eventually_ge_atTop 0)).exists
    exact absurd (h x y hx hfl T h2) (not_le.2 h1)
  · refine le_of_tendsto hxy.1.tendsto_payoff ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact h x y hxy.1.init (hxy.flow le_rfl) T hT

/-- A constant pair at a rest point with zero payoff flow is admissible with payoff `0`. -/
theorem costateEnvelope_const_zero {K : ℝ → Set (ℝ × ℝ)} {f g : ℝ → ℝ → ℝ → ℝ} {x1 m v : ℝ}
    (hK : ∀ t, (m, v) ∈ K t) (hf : ∀ t, f t m v = 0) (hg : ∀ t, g t m v = 0) (hm : x1 ≤ m) :
    CostateEnvelopeAdmissible K f g 0 m x1 (fun _ => m) (fun _ => v) ∧
      infHorizonPayoff f 0 (fun _ => m) (fun _ => v) = 0 := by
  have hlim : Tendsto (fun T => ∫ t in (0 : ℝ)..T, f t m v) atTop (𝓝 0) := by
    simp [hf]
  refine ⟨⟨InfHorizonAdmissible.of_continuous rfl continuousOn_const (fun t _ => ?_)
    (by simp only [hf]; fun_prop) (by simp only [hg]; fun_prop)
    (fun ε hε => Eventually.of_forall fun _ => by linarith) ⟨0, hlim⟩, fun t _ => hK t⟩,
    infHorizonPayoff_eq_of_tendsto hlim⟩
  rw [hg]
  exact hasDerivAt_const t m

/-- **Concavity is essential.** `F = x²/4 − y²`, `G = y`, `ρ = 1`, from `x₀ = 0` with `x₁ = 0`:
`x̂ = ŷ = 0` is optimal and the value is finite; `μ = 0` satisfies (7.52), (7.53) (indeed
`G_y = 1 ≠ 0` forces it). But `μ = 0` is not a supergradient of `V(0, ·)` at `0`: resting at
`x = 2` has payoff `1`. -/
theorem costateEnvelope_nonconcave_counterexample :
    InfHorizonOptimal (discountedF 1 fun x y => x ^ 2 / 4 - y ^ 2) (autonomousG fun _ y => y) 0 0 0
        (fun _ => 0) (fun _ => 0) ∧
      CostateEnvelopeFiniteValue (fun _ => univ) (discountedF 1 fun x y => x ^ 2 / 4 - y ^ 2)
        (autonomousG fun _ y => y) 0 0 0 ∧
      (∀ μ : ℝ → ℝ, (∀ t, 0 ≤ t → -(2 * (0 : ℝ)) + μ t * 1 = 0) → ∀ t, 0 ≤ t →
        μ t = 0 ∧ ¬ DiscountedValueSupergradient 1 (fun x y => x ^ 2 / 4 - y ^ 2)
          (fun _ y => y) 0 0 (μ t)) := by
  set f := discountedF 1 fun x y => x ^ 2 / 4 - y ^ 2 with hf
  set g := autonomousG fun _ y => y with hg
  have hbd : ∀ x y, x 0 = 0 → CostateEnvelopeFlow (fun _ => univ) f g 0 0 x y →
      ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, f t (x t) (y t) ≤ 0 := by
    intro x y hx hfl T hT
    obtain ⟨S, hS, hd⟩ := hfl.deriv
    have hxc : ContinuousOn x (Icc 0 T) := hfl.cont.mono Icc_subset_Ici_self
    have hmc : ContinuousOn (fun t => Real.exp (-1 * t) * x t) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact ContinuousOn.mul (by fun_prop) hxc
    have hmi : IntervalIntegrable (fun t => Real.exp (-1 * t) * (x t ^ 2 / 2) -
        Real.exp (-1 * t) * x t * g t (x t) (y t)) volume 0 T := by
      refine ContinuousOn.intervalIntegrable_of_Icc hT ?_ |>.sub
        ((hfl.intg T hT).continuousOn_mul hmc)
      exact ContinuousOn.mul (by fun_prop) ((hxc.pow 2).div_const 2)
    have hI := integral_eq_of_hasDerivAt_off_countable_of_le
      (fun t => -(Real.exp (-1 * t) * (x t ^ 2 / 2))) _ hT hS
      (ContinuousOn.mul (by fun_prop) ((hxc.pow 2).div_const 2)).neg (fun t ht => by
        have h1 := hd t ht.1.1 ht.2
        have h2 := ((hasDerivAt_id t).const_mul (-1)).exp
        refine (h2.mul ((h1.pow 2).div_const 2)).neg.congr_deriv ?_
        simp only [id, Pi.pow_apply]
        push_cast
        ring) hmi
    have hle : ∫ t in (0 : ℝ)..T, f t (x t) (y t) ≤ ∫ t in (0 : ℝ)..T,
        (Real.exp (-1 * t) * (x t ^ 2 / 2) - Real.exp (-1 * t) * x t * g t (x t) (y t)) := by
      refine intervalIntegral.integral_mono_on hT (hfl.intf T hT) hmi fun t _ => ?_
      simp only [hf, hg, discountedF, autonomousG]
      nlinarith [mul_nonneg (Real.exp_pos (-1 * t)).le (sq_nonneg (y t - x t / 2))]
    rw [hI, hx] at hle
    have : 0 ≤ Real.exp (-1 * T) * (x T ^ 2 / 2) := by positivity
    linarith
  obtain ⟨hfin, hle⟩ := costateEnvelope_nonpos hbd
  obtain ⟨hadm, hpay⟩ := costateEnvelope_const_zero (K := fun _ => univ) (f := f) (g := g)
    (x1 := 0) (m := 0) (v := 0) (fun _ => mem_univ _) (fun t => by simp [hf, discountedF])
    (fun t => rfl) le_rfl
  have hopt : InfHorizonOptimal f g 0 0 0 (fun _ => 0) (fun _ => 0) :=
    ⟨hadm.1, fun x y hxy => by
      rw [hpay]
      exact hle x y (costateEnvelope_admissible_univ.2 hxy)⟩
  refine ⟨hopt, hfin, fun μ hμ t ht => ?_⟩
  have h0 : μ t = 0 := by linarith [hμ t ht]
  refine ⟨h0, fun hs => ?_⟩
  have hrest := costateEnvelope_rest_admissible (K0 := univ) (ρ := 1) (x1 := 0)
    (F := fun x y => x ^ 2 / 4 - y ^ 2) (G := fun _ y => y) one_pos (m := 2) (y0 := 0) rfl
    (by norm_num) (mem_univ _)
  have h1 := hs 2 _ _ hrest.1
  have h2 : infHorizonPayoff (discountedF 1 fun x y => x ^ 2 / 4 - y ^ 2) 0 (fun _ => 2)
      (fun _ => 0) = 1 := by
    have := tvcNecessity_discount_const_tendsto one_pos ((2 : ℝ) ^ 2 / 4 - 0 ^ 2)
    rw [show ((2 : ℝ) ^ 2 / 4 - 0 ^ 2) / 1 = 1 by norm_num] at this
    exact infHorizonPayoff_eq_of_tendsto this
  rw [h2, infHorizonValue_eq_of_optimal hopt, hpay, h0] at h1
  norm_num at h1

/-- **`g_y ≠ 0` is essential.** `f = −y²`, `g = 0`, `x₁ = 0`, from `x₀ = 1`: a concave problem with
finite value and optimal pair `x̂ = 1`, `ŷ = 0`. The constant costate `λ = 1` satisfies
`f_y + λg_y = 0`, `λ̇ = −(f_x + λg_x)` and the maximum condition, but it is not a supergradient of
`V(0, ·)` at `1` (where `V(0, z) = 0` for all `z ≥ 0`). -/
theorem costateEnvelope_uncontrollable_counterexample :
    InfHorizonOptimal (fun _ _ y => -y ^ 2) (fun _ _ _ => 0) 0 1 0 (fun _ => 1) (fun _ => 0) ∧
      CostateEnvelopeFiniteValue (fun _ => univ) (fun _ _ y => -y ^ 2) (fun _ _ _ => 0) 0 1 0 ∧
      ConcaveOn ℝ univ (fun q : ℝ × ℝ => -q.2 ^ 2) ∧
      (∀ v : ℝ, -v ^ 2 + 1 * 0 ≤ -(0 : ℝ) ^ 2 + 1 * 0) ∧
      ¬ InfHorizonValueSupergradient (fun _ _ y => -y ^ 2) (fun _ _ _ => 0) 0 0 1 1 := by
  obtain ⟨hfin, hle⟩ := costateEnvelope_nonpos (K := fun _ => univ) (f := fun _ _ y => -y ^ 2)
    (g := fun _ _ _ => 0) (x0 := 1) (x1 := 0) fun x y _ hfl T hT =>
      costateEnvelope_integral_nonpos hT fun t _ => by nlinarith [sq_nonneg (y t)]
  have hc : ∀ m : ℝ, 0 ≤ m → _ := fun m hm =>
    costateEnvelope_const_zero (K := fun _ => univ) (f := fun _ _ y => -y ^ 2)
      (g := fun _ _ _ => 0) (x1 := 0) (m := m) (v := 0) (fun _ => mem_univ _)
      (fun t => by norm_num) (fun t => rfl) hm
  have hopt : InfHorizonOptimal (fun _ _ y => -y ^ 2) (fun _ _ _ => 0) 0 1 0 (fun _ => 1)
      (fun _ => 0) := ⟨(hc 1 zero_le_one).1.1, fun x y hxy => by
    rw [(hc 1 zero_le_one).2]
    exact hle x y (costateEnvelope_admissible_univ.2 hxy)⟩
  refine ⟨hopt, hfin, ⟨convex_univ, fun p _ q _ α β hα hβ hαβ => ?_⟩, fun v => by
    nlinarith [sq_nonneg v], fun hs => ?_⟩
  · simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd]
    have hβ' : β = 1 - α := by linarith
    subst hβ'
    nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (p.2 - q.2))]
  · have h1 := hs 0 _ _ (hc 0 le_rfl).1.1
    rw [(hc 0 le_rfl).2, infHorizonValue_eq_of_optimal hopt, (hc 1 zero_le_one).2] at h1
    norm_num at h1

/-- **An interior control is essential.** `f = −y`, `g = y`, `y ∈ [0, 1]`, `x₁ = 0`, from `x₀ = 1`
(linear, so concave, with `g_y = 1`): `x̂ = 1`, `ŷ = 0` is optimal with a corner control and the
value is finite. The constant costate `λ = −1` satisfies `λ̇ = −(f_x + λg_x) = 0` and the maximum
condition over `[0, 1]`, but it is not a supergradient of `V(0, ·)` at `1` (where `V(0, z) = 0` for
all `z ≥ 0`): `f_y + λg_y = −2 < 0` does not pin `λ` down. -/
theorem costateEnvelope_corner_counterexample :
    CostateEnvelopeOptimal (fun _ => univ ×ˢ Icc 0 1) (fun _ _ y => -y) (fun _ _ y => y) 0 1 0
        (fun _ => 1) (fun _ => 0) ∧
      CostateEnvelopeFiniteValue (fun _ => univ ×ˢ Icc 0 1) (fun _ _ y => -y) (fun _ _ y => y)
        0 1 0 ∧
      (∀ v ∈ Icc (0 : ℝ) 1, -v + -1 * v ≤ -0 + -1 * 0) ∧
      ¬ CostateEnvelopeSupergradient (fun _ => univ ×ˢ Icc 0 1) (fun _ _ y => -y)
        (fun _ _ y => y) 0 0 1 (-1) := by
  obtain ⟨hfin, hle⟩ := costateEnvelope_nonpos (K := fun _ => univ ×ˢ Icc 0 1)
    (f := fun _ _ y => -y) (g := fun _ _ y => y) (x0 := 1) (x1 := 0) fun x y _ hfl T hT =>
      costateEnvelope_integral_nonpos hT fun t ht => neg_nonpos.2 (hfl.mem t ht.1).2.1
  have hc : ∀ m : ℝ, 0 ≤ m → _ := fun m hm =>
    costateEnvelope_const_zero (K := fun _ => univ ×ˢ Icc (0 : ℝ) 1) (f := fun _ _ y => -y)
      (g := fun _ _ y => y) (x1 := 0) (m := m) (v := 0)
      (fun _ => ⟨mem_univ _, le_rfl, zero_le_one⟩) (fun t => by norm_num) (fun t => rfl) hm
  have hopt : CostateEnvelopeOptimal (fun _ => univ ×ˢ Icc 0 1) (fun _ _ y => -y)
      (fun _ _ y => y) 0 1 0 (fun _ => 1) (fun _ => 0) :=
    ⟨(hc 1 zero_le_one).1, fun x y hxy => by
      rw [(hc 1 zero_le_one).2]
      exact hle x y hxy⟩
  refine ⟨hopt, hfin, fun v hv => by linarith [hv.1], fun hs => ?_⟩
  have h1 := hs 2 _ _ (hc 2 zero_le_two).1
  rw [(hc 2 zero_le_two).2, costateEnvelopeValue_eq hopt, (hc 1 zero_le_one).2] at h1
  norm_num at h1

end CostateEnvelopeCounterexamples

end Acemoglu.OptimalControl
