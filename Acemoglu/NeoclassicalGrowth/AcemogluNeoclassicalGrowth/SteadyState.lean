/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.SaddlePath

/-!
# The steady state and its comparative statics (Acemoglu §8.4)

Acemoglu, *Introduction to Modern Economic Growth*, §8.4, MS pp. 318–320, and Exercises 8.4–8.8.
EconomicGrowth's Cass library is in `(d, m)` notation; Acemoglu's model is
`(d, m) = (ρ − n, n + δ)`, so `d + m = ρ + δ`.

* `proposition_8_2`: the unique positive `k*` with `f'(k*) = ρ + δ` (8.21), independent of
  utility, `c* = f(k*) − (n + δ)k* > 0` (8.22); the constant path is a solution of the
  first-order system and satisfies the transversality condition; and every constant solution
  with positive capital and consumption is this one.
* `proposition_8_3`: all eight comparative-statics signs for `f = a f̃`, as derivatives
  (`steady_k`, `steady_c`): `∂k*/∂a > 0`, `∂k*/∂ρ < 0`, `∂k*/∂n = 0`, `∂k*/∂δ < 0`,
  `∂c*/∂a > 0`, `∂c*/∂ρ < 0`, `∂c*/∂n = −k* < 0`, `∂c*/∂δ < 0`. `steady_k_eq_cassSteady` links
  `steady_k` to EconomicGrowth's `cassSteady`.
* `equation_8_23`: the steady-state gross saving rate is `(n + δ)k*/f(k*)`;
  `equation_8_23_printed_false`: the printed `δk*/f(k*)` is wrong when `n ≠ 0`.
* Exercises 8.4 (discounting at `ρ`: `f'(k*) = ρ + n + δ`, `k*` strictly decreasing in `n`),
  8.5 (= Proposition 8.3), 8.7 (the saving rate is strictly decreasing in `ρ`; a fall in
  saving never raises `c*`), 8.8 (`k* < k_gold`, and `k_gold` maximises steady consumption).
-/

namespace Acemoglu.NeoclassicalGrowth

open Set Filter Topology RamseyCassKoopmans

/-- The steady state `(k*, c*)` with costate `e^{−dt}u'(c*)` solves the first-order system and
satisfies the transversality condition. -/
theorem steady_solution_const {f u : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f u d m) :
    AKMM.ContinuousTime.ramseyPhaseSolution f u d m (fun _ => cassSteady P)
      (fun _ => cassSteadyConsumption P)
      (fun t => Real.exp (-d * t) * deriv u (cassSteadyConsumption P)) ∧
    Tendsto (fun T => Real.exp (-d * T) * deriv u (cassSteadyConsumption P) *
      cassSteady P) atTop (𝓝 0) := by
  have hks := cassSteady_spec P
  have hcs := cassSteadyConsumption_pos P
  refine ⟨⟨fun _ _ => hcs, continuousOn_const, fun t _ => ?_, fun _ _ => rfl, fun t _ => ?_⟩, ?_⟩
  · have h := hasDerivAt_const t (cassSteady P)
    convert h using 1
    simp only [cassSteadyConsumption]
    ring
  · have h := ((hasDerivAt_id t).const_mul (-d)).exp.mul_const (deriv u (cassSteadyConsumption P))
    convert h using 1
    · funext s; simp
    · rw [hks.2]; simp only [id]; ring
  · have h := (saddle_exp_tendsto_zero (neg_lt_zero.mpr P.d_pos)).mul_const
      (deriv u (cassSteadyConsumption P) * cassSteady P)
    rw [zero_mul] at h
    refine h.congr fun T => ?_
    ring

/-- A constant solution of the first-order system with positive capital and consumption is the
steady state: `f'(k̄) = d + m` and `c̄ = f(k̄) − mk̄`. -/
theorem steady_constant_solution {f u : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f u d m)
    {kbar cbar : ℝ} {μ : ℝ → ℝ} (hk : 0 < kbar) (hc : 0 < cbar)
    (hsol : AKMM.ContinuousTime.ramseyPhaseSolution f u d m (fun _ => kbar) (fun _ => cbar) μ) :
    kbar = cassSteady P ∧ cbar = cassSteadyConsumption P := by
  obtain ⟨-, -, hkd, h9A1, h9A2⟩ := hsol
  have hu := P.U_prime_pos cbar hc
  -- on `t > 0` the costate is `e^{−dt}u'(c̄)`; compare derivatives at `t = 1`
  have hev : μ =ᶠ[𝓝 1] fun t => Real.exp (-d * t) * deriv u cbar := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with t ht
    exact h9A1 t ht.le
  have hexp : HasDerivAt (fun t => Real.exp (-d * t) * deriv u cbar)
      (Real.exp (-d * 1) * (-d) * deriv u cbar) 1 := by
    have := ((hasDerivAt_id (1 : ℝ)).const_mul (-d)).exp.mul_const (deriv u cbar)
    simpa [mul_comm] using this
  have h1 := (hexp.congr_of_eventuallyEq hev).unique (h9A2 1 zero_le_one)
  rw [h9A1 1 zero_le_one] at h1
  have he := Real.exp_pos (-d * 1)
  have hfk : deriv f kbar = d + m := by
    have := mul_pos he hu
    nlinarith
  have hkeq : kbar = cassSteady P :=
    ((P.existsUnique_steady).unique ⟨hk, hfk⟩ (cassSteady_spec P))
  refine ⟨hkeq, ?_⟩
  have h0 := (hkd 0 le_rfl).unique (hasDerivAt_const 0 kbar)
  simp only [cassSteadyConsumption, ← hkeq]
  linarith

/-- Acemoglu, Proposition 8.2, MS p. 319. Under Assumptions 1–3 and 4′ (`P`: the Cass
assumptions with `(d, m) = (ρ − n, n + δ)`): (8.21) has a unique positive solution `k*`; it is
the steady state of every economy with the same technology and parameters whatever its utility
`v`; (8.22) gives `c* = f(k*) − (n + δ)k* > 0`; the constant path `(k*, c*)` with
`μ = e^{−(ρ−n)t}u'(c*)` solves (8.24)–(8.25) and satisfies the transversality condition; and a
constant solution with `k̄, c̄ > 0` is this steady state. -/
theorem proposition_8_2 {f u v : ℝ → ℝ} {ρ n δ : ℝ} (P : CassPrimitives f u (ρ - n) (n + δ)) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = ρ + δ) ∧
    deriv f (cassSteady P) = ρ + δ ∧
    (∀ P' : CassPrimitives f v (ρ - n) (n + δ), cassSteady P' = cassSteady P) ∧
    0 < cassSteadyConsumption P ∧
    cassSteadyConsumption P = f (cassSteady P) - (n + δ) * cassSteady P ∧
    AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n) (n + δ) (fun _ => cassSteady P)
      (fun _ => cassSteadyConsumption P)
      (fun t => Real.exp (-(ρ - n) * t) * deriv u (cassSteadyConsumption P)) ∧
    Tendsto (fun T => Real.exp (-(ρ - n) * T) * deriv u (cassSteadyConsumption P) *
      cassSteady P) atTop (𝓝 0) ∧
    ∀ kbar cbar : ℝ, ∀ μ : ℝ → ℝ, 0 < kbar → 0 < cbar →
      AKMM.ContinuousTime.ramseyPhaseSolution f u (ρ - n) (n + δ) (fun _ => kbar)
        (fun _ => cbar) μ → kbar = cassSteady P ∧ cbar = cassSteadyConsumption P := by
  have hks := cassSteady_spec P
  have hrd : ρ - n + (n + δ) = ρ + δ := by ring
  obtain ⟨hsol, htvc⟩ := steady_solution_const P
  refine ⟨?_, by rw [hks.2, hrd], fun P' => cassSteady_eq P' hks.1 hks.2,
    cassSteadyConsumption_pos P, rfl, hsol, htvc,
    fun kbar cbar μ hk hc hs => steady_constant_solution P hk hc hs⟩
  have h := P.existsUnique_steady
  rwa [hrd] at h

variable {ft U : ℝ → ℝ} {d₀ m₀ : ℝ}

/-- Steady-state capital `k*(a, ρ, n, δ)` with technology `f = a f̃`: the unique `k > 0` with
`a f̃'(k) = ρ + δ`, i.e. `g((ρ + δ)/a)` for the inverse marginal product `g` of `f̃`. (`P` only
supplies the regularity of `f̃`; `n` does not enter.) -/
noncomputable def steady_k (P : CassPrimitives ft U d₀ m₀) (a ρ _n δ : ℝ) : ℝ :=
  marginalInverse P ((ρ + δ) / a)

/-- Steady-state consumption `c*(a, ρ, n, δ) = a f̃(k*) − (n + δ)k*` (8.22). -/
noncomputable def steady_c (P : CassPrimitives ft U d₀ m₀) (a ρ n δ : ℝ) : ℝ :=
  a * ft (steady_k P a ρ n δ) - (n + δ) * steady_k P a ρ n δ

/-- `steady_k` is EconomicGrowth's steady state of the economy `(a f̃, u, ρ − n, n + δ)`. -/
theorem steady_k_eq_cassSteady (P : CassPrimitives ft U d₀ m₀) {a ρ n δ : ℝ} (ha : 0 < a)
    {u : ℝ → ℝ} (Pa : CassPrimitives (fun k => a * ft k) u (ρ - n) (n + δ)) :
    steady_k P a ρ n δ = cassSteady Pa := by
  have hr : 0 < (ρ + δ) / a := by
    have := add_pos Pa.d_pos Pa.m_pos
    exact div_pos (by linarith) ha
  obtain ⟨hk, hkr⟩ := marginalInverse_spec P hr
  refine (cassSteady_eq Pa hk ?_).symm
  rw [deriv_const_mul a (P.f_diff _ hk), hkr]
  field_simp
  ring

/-- Acemoglu, Proposition 8.3, MS pp. 319–320 (Exercise 8.5). With `f = a f̃`, `a > 0`,
`ρ > n` (Assumption 4′), `ρ + δ > 0` and `f̃''(k*) < 0`, writing `D = (a f̃''(k*))⁻¹ < 0`:
`∂k*/∂a = −(ρ + δ)/(a² f̃''(k*)) > 0`, `∂k*/∂ρ = D < 0`, `∂k*/∂n = 0`, `∂k*/∂δ = D < 0`,
`∂c*/∂a = f̃(k*) + (ρ − n)∂k*/∂a > 0`, `∂c*/∂ρ = (ρ − n)D < 0`, `∂c*/∂n = −k* < 0`,
`∂c*/∂δ = (ρ − n)D − k* < 0`. -/
theorem proposition_8_3 (P : CassPrimitives ft U d₀ m₀) {a ρ n δ : ℝ} (ha : 0 < a)
    (hρn : n < ρ) (hρδ : 0 < ρ + δ)
    (hf2 : deriv (deriv ft) (steady_k P a ρ n δ) < 0) :
    let K := steady_k P a ρ n δ
    let D := (a * deriv (deriv ft) K)⁻¹
    let Ka := -(ρ + δ) / a ^ 2 * (deriv (deriv ft) K)⁻¹
    (HasDerivAt (fun x => steady_k P x ρ n δ) Ka a ∧ 0 < Ka) ∧
    (HasDerivAt (fun x => steady_k P a x n δ) D ρ ∧ D < 0) ∧
    HasDerivAt (fun x => steady_k P a ρ x δ) 0 n ∧
    (HasDerivAt (fun x => steady_k P a ρ n x) D δ ∧ D < 0) ∧
    (HasDerivAt (fun x => steady_c P x ρ n δ) (ft K + (ρ - n) * Ka) a ∧
      0 < ft K + (ρ - n) * Ka) ∧
    (HasDerivAt (fun x => steady_c P a x n δ) ((ρ - n) * D) ρ ∧ (ρ - n) * D < 0) ∧
    (HasDerivAt (fun x => steady_c P a ρ x δ) (-K) n ∧ -K < 0) ∧
    (HasDerivAt (fun x => steady_c P a ρ n x) ((ρ - n) * D - K) δ ∧ (ρ - n) * D - K < 0) := by
  intro K D Ka
  have hDdef : D = (a * deriv (deriv ft) K)⁻¹ := rfl
  have hKadef : Ka = -(ρ + δ) / a ^ 2 * (deriv (deriv ft) K)⁻¹ := rfl
  have hr : 0 < (ρ + δ) / a := div_pos hρδ ha
  obtain ⟨hK, hKr⟩ := marginalInverse_spec P hr
  have hKdef : K = marginalInverse P ((ρ + δ) / a) := rfl
  have hf2' : deriv (deriv ft) (marginalInverse P ((ρ + δ) / a)) < 0 := hf2
  have hg := marginalInverse_hasDerivAt P hr hf2'.ne
  rw [← hKdef] at hg hK hKr
  have hinvneg : (deriv (deriv ft) K)⁻¹ < 0 := inv_lt_zero.mpr hf2
  have hDneg : D < 0 := inv_lt_zero.mpr (mul_neg_of_pos_of_neg ha hf2)
  have hKa : 0 < Ka := by
    have : 0 < (ρ + δ) / a ^ 2 := div_pos hρδ (pow_pos ha 2)
    rw [hKadef, neg_div]
    nlinarith
  have hfK : HasDerivAt ft (deriv ft K) K := (P.f_diff K hK).hasDerivAt
  have hfpos : 0 < ft K := saddle_f_pos P hK
  -- the inner maps
  have hia : HasDerivAt (fun x => (ρ + δ) / x) (-(ρ + δ) / a ^ 2) a := by
    have := (hasDerivAt_inv ha.ne').const_mul (ρ + δ)
    convert this using 1 <;> [funext x; skip] <;> field_simp
  have hiρ : HasDerivAt (fun x => (x + δ) / a) (1 / a) ρ :=
    ((hasDerivAt_id ρ).add_const δ).div_const a
  have hiδ : HasDerivAt (fun x => (ρ + x) / a) (1 / a) δ :=
    ((hasDerivAt_id δ).const_add ρ).div_const a
  have hka : HasDerivAt (fun x => steady_k P x ρ n δ) Ka a := by
    have h : HasDerivAt (fun x => steady_k P x ρ n δ) _ a := hg.comp a hia
    exact h.congr_deriv (by rw [hKadef]; ring)
  have hkρ : HasDerivAt (fun x => steady_k P a x n δ) D ρ := by
    have h : HasDerivAt (fun x => steady_k P a x n δ) _ ρ := hg.comp ρ hiρ
    exact h.congr_deriv (by rw [hDdef, mul_inv]; ring)
  have hkδ : HasDerivAt (fun x => steady_k P a ρ n x) D δ := by
    have h : HasDerivAt (fun x => steady_k P a ρ n x) _ δ := hg.comp δ hiδ
    exact h.congr_deriv (by rw [hDdef, mul_inv]; ring)
  have hkn : HasDerivAt (fun x => steady_k P a ρ x δ) 0 n := hasDerivAt_const n _
  have hfr : a * deriv ft K = ρ + δ := by rw [hKr]; field_simp
  refine ⟨⟨hka, hKa⟩, ⟨hkρ, hDneg⟩, hkn, ⟨hkδ, hDneg⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, by linarith⟩,
    ⟨?_, ?_⟩⟩
  · have h := ((hasDerivAt_id a).mul (hfK.comp a hka)).sub (hka.const_mul (n + δ))
    convert h using 1
    · funext x; simp [steady_c]
    · have hKK : steady_k P a ρ n δ = K := rfl
      simp only [id, Function.comp_apply, hKK]
      linear_combination (-Ka) * hfr
  · have := mul_pos (sub_pos.mpr hρn) hKa
    linarith
  · have h := ((hfK.comp ρ hkρ).const_mul a).sub (hkρ.const_mul (n + δ))
    convert h using 1
    · funext x; simp [steady_c]
    · linear_combination (-D) * hfr
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr hρn) hDneg
  · have h := ((hfK.comp n hkn).const_mul a).sub (((hasDerivAt_id n).add_const δ).mul hkn)
    convert h using 1
    · funext x; simp [steady_c]
    · simp only [id]
      ring
  · have h := ((hfK.comp δ hkδ).const_mul a).sub (((hasDerivAt_id δ).const_add n).mul hkδ)
    convert h using 1
    · funext x; simp [steady_c]
    · simp only [id]
      linear_combination (-D) * hfr
  · have := mul_neg_of_pos_of_neg (sub_pos.mpr hρn) hDneg
    linarith

/-- Acemoglu, Exercise 8.5, MS p. 338: prove Proposition 8.3 (`proposition_8_3`). -/
theorem exercise_8_5 (P : CassPrimitives ft U d₀ m₀) {a ρ n δ : ℝ} (ha : 0 < a)
    (hρn : n < ρ) (hρδ : 0 < ρ + δ) (hf2 : deriv (deriv ft) (steady_k P a ρ n δ) < 0) :
    HasDerivAt (fun x => steady_k P a ρ x δ) 0 n ∧
      HasDerivAt (fun x => steady_c P a ρ x δ) (-steady_k P a ρ n δ) n ∧
      -steady_k P a ρ n δ < 0 :=
  let h := proposition_8_3 P ha hρn hρδ hf2
  ⟨h.2.2.1, h.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.1.2⟩

/-- Acemoglu, (8.23), MS p. 320, corrected: the steady-state gross saving rate
`(f(k*) − c*)/f(k*)` equals `(n + δ)k*/f(k*)` and lies in `(0, 1)`. -/
theorem equation_8_23 {f u : ℝ → ℝ} {ρ n δ : ℝ} (P : CassPrimitives f u (ρ - n) (n + δ)) :
    (f (cassSteady P) - cassSteadyConsumption P) / f (cassSteady P) =
      (n + δ) * cassSteady P / f (cassSteady P) ∧
    0 < (n + δ) * cassSteady P / f (cassSteady P) ∧
    (n + δ) * cassSteady P / f (cassSteady P) < 1 := by
  have hks := (cassSteady_spec P).1
  have hf := saddle_f_pos P hks
  have hcs := cassSteadyConsumption_pos P
  have hcs' : cassSteadyConsumption P = f (cassSteady P) - (n + δ) * cassSteady P := rfl
  refine ⟨by rw [hcs']; ring_nf, div_pos (mul_pos P.m_pos hks) hf, ?_⟩
  rw [div_lt_one hf]
  linarith

/-- Acemoglu, (8.23), MS p. 320, **as printed** (`s* = δk*/f(k*)`) is false with population
growth: for Cobb–Douglas `f(k) = k^{1/2}` with CRRA `θ = 2`, `ρ = 2`, `n = 1`, `δ = 1`, the
steady-state gross saving rate is `2k*/f(k*) ≠ k*/f(k*)`. -/
theorem equation_8_23_printed_false :
    ¬ ∀ (f u : ℝ → ℝ) (ρ n δ : ℝ) (P : CassPrimitives f u (ρ - n) (n + δ)),
      (f (cassSteady P) - cassSteadyConsumption P) / f (cassSteady P) =
        δ * cassSteady P / f (cassSteady P) := by
  intro h
  obtain ⟨P, -⟩ := proposition_8_4_hypotheses_cobbDouglas_crra (α := 1 / 2) (θ := 2)
    (ρ := 2) (n := 1) (δ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h1 := h _ _ _ _ _ P
  rw [(equation_8_23 P).1] at h1
  have hks := (cassSteady_spec P).1
  have hf := saddle_f_pos P hks
  rw [div_eq_div_iff hf.ne' hf.ne'] at h1
  nlinarith [mul_pos hks hf]

/-- Acemoglu, Exercise 8.4, MS p. 338: with discounting at `ρ` (not `ρ − n`) the economy is
Cass's with `(d, m) = (ρ, n + δ)`. The modified golden rule becomes `f'(k*) = ρ + n + δ`, so
`k*` is strictly decreasing in `n` (`∂k*/∂n = 1/f''(k*) < 0`); the transversality condition
becomes `e^{−ρt}u'(c)k → 0`; from every `k(0) > 0` the saddle path exists, is monotone and
converges (with `u'(∞) = 0`). -/
theorem exercise_8_4 {f u : ℝ → ℝ} {ρ n δ : ℝ} (P : CassPrimitives f u ρ (n + δ))
    (hu : Tendsto (deriv u) atTop (𝓝 0)) :
    deriv f (cassSteady P) = ρ + n + δ ∧
    (∀ {n' : ℝ}, n < n' → ∀ P' : CassPrimitives f u ρ (n' + δ),
      cassSteady P' < cassSteady P) ∧
    (deriv (deriv f) (cassSteady P) < 0 →
      HasDerivAt (fun x => marginalInverse P (ρ + (x + δ))) (deriv (deriv f) (cassSteady P))⁻¹ n ∧
        (deriv (deriv f) (cassSteady P))⁻¹ < 0) ∧
    ∀ k0 : ℝ, 0 < k0 → ∃ k c μ : ℝ → ℝ, k 0 = k0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution f u ρ (n + δ) k c μ ∧
      Tendsto (fun T => Real.exp (-ρ * T) * deriv u (c T) * k T) atTop (𝓝 0) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      saddle_CatchingUp f u ρ (n + δ) k0 c := by
  refine ⟨by rw [(cassSteady_spec P).2]; ring, fun hnn P' =>
    steady_strictAnti_dilution' P P' (by linarith), fun hf2 => ?_, fun k0 hk0 => ?_⟩
  · refine ⟨?_, (steady_hasDerivAt_discount P hf2).2⟩
    have h := steady_hasDerivAt_dilution P hf2
    exact (h.comp n ((hasDerivAt_id' n).add_const δ)).congr_deriv (mul_one _)
  · obtain ⟨k, c, μ, h0, hsol, hk, htvc, hlim, hclim, -, -, -, -, -⟩ := saddle_exists P hu hk0
    have hopt := saddle_catchingUp_of_solution P hsol hk htvc
    rw [h0] at hopt
    exact ⟨k, c, μ, h0, hsol, htvc, hlim, hclim, hopt⟩

/-- Output per unit of capital `f(k)/k` is strictly decreasing (strict concavity, `f(0) = 0`). -/
theorem steady_output_capital_strictAnti {f U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {k₁ k₂ : ℝ} (h1 : 0 < k₁) (h12 : k₁ < k₂) : f k₂ / k₂ < f k₁ / k₁ := by
  have h2 : 0 < k₂ := h1.trans h12
  have hs := P.f_conc.2 (mem_Ici.mpr h2.le) (mem_Ici.mpr le_rfl) (ne_of_gt h2)
    (div_pos h1 h2) (by rw [sub_pos, div_lt_one h2]; exact h12) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, P.f_zero] at hs
  have e : k₁ / k₂ * k₂ = k₁ := by field_simp
  rw [e] at hs
  rw [div_lt_div_iff₀ h2 h1]
  have := mul_lt_mul_of_pos_right hs h2
  have e2 : k₁ / k₂ * f k₂ * k₂ = f k₂ * k₁ := by field_simp
  linarith

/-- Acemoglu, Exercise 8.7, MS pp. 338–339 (with the corrected saving rate (8.23)): (1) the
steady-state saving rate `(n + δ)k*/f(k*)` is strictly decreasing in `ρ`; (2) a lower saving rate
(higher `ρ`) never raises steady-state consumption: `c*` is strictly decreasing in `ρ`. -/
theorem exercise_8_7 {f u : ℝ → ℝ} {ρ₁ ρ₂ n δ : ℝ} (P₁ : CassPrimitives f u (ρ₁ - n) (n + δ))
    (P₂ : CassPrimitives f u (ρ₂ - n) (n + δ)) (hρ : ρ₁ < ρ₂) :
    (n + δ) * cassSteady P₂ / f (cassSteady P₂) < (n + δ) * cassSteady P₁ / f (cassSteady P₁) ∧
      cassSteadyConsumption P₂ < cassSteadyConsumption P₁ := by
  obtain ⟨hk, hc⟩ := steady_strictAnti_discount P₁ P₂ (by linarith)
  refine ⟨?_, hc⟩
  have hk2 := (cassSteady_spec P₂).1
  have hf1 := saddle_f_pos P₁ (cassSteady_spec P₁).1
  have hf2 := saddle_f_pos P₁ hk2
  have hdec := steady_output_capital_strictAnti P₁ hk2 hk
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_lt_mul_of_pos_left ?_ P₁.m_pos
  rw [div_lt_div_iff₀ hf2 hf1]
  rw [div_lt_div_iff₀ (cassSteady_spec P₁).1 hk2] at hdec
  linarith

/-- Acemoglu, Exercise 8.8, MS p. 339: the golden-rule stock `k_gold` (`f'(k_gold) = n + δ`)
exists, uniquely maximises steady-state consumption `f(k) − (n + δ)k`, and the modified golden
rule `k*` (`f'(k*) = ρ + δ`) lies strictly to its left, because `ρ > n` (discounting). -/
theorem exercise_8_8 {f u : ℝ → ℝ} {ρ n δ : ℝ} (P : CassPrimitives f u (ρ - n) (n + δ)) :
    ∃ kgold : ℝ, 0 < kgold ∧ deriv f kgold = n + δ ∧ cassSteady P < kgold ∧
      ∀ k, 0 ≤ k → k ≠ kgold → f k - (n + δ) * k < f kgold - (n + δ) * kgold := by
  obtain ⟨kg, ⟨hkg, hkg'⟩, -⟩ := P.existsUnique_marginal P.m_pos
  have hks := cassSteady_spec P
  refine ⟨kg, hkg, hkg', stationary_capital_lt_golden_rule_of_strictConcave f _ kg (ρ - n)
    (n + δ) P.f_conc P.f_diff hks.1 hkg P.d_pos hks.2 hkg', fun k hk hne =>
    golden_rule_strictly_maximizes_consumption f kg k (n + δ) P.f_conc hkg hk hne
      (P.f_diff kg hkg) hkg'⟩

end Acemoglu.NeoclassicalGrowth
