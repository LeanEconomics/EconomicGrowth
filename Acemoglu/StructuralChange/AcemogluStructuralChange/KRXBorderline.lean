/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXBorderlineTechnology

/-!
# An equilibrium that violates the transversality condition

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 818–819. Household optimality
is catching-up optimality with a lim-inf no-Ponzi condition. When `ρ + εg = n + g` (no effective
discounting) and there is no steady state, it does not imply the transversality condition, even in
general equilibrium with (20.21).

* `krx_householdOptimal_of_reduced`: optimality in the one-good problem gives optimality in the
  three-good problem.
* `krx_equilibrium_of_detrended_household`: detrended solutions with an optimal household are
  equilibria (no transversality condition assumed).
* `krx_bl_household_optimal`: a plan whose discounted wealth oscillates between `0` and a positive
  level can be optimal.
* `krx_example5`, `krx_example5_equilibrium`: the economy and its equilibrium.
* `krx_maxPrinciple_general_false`: equilibrium does not imply `krx_MaxPrinciple` in general.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth

section KRXBorderline

/-- **Converse of `krx_householdOptimal_reduce`.** With constant prices, if `(a, Z)` is optimal in
the one-good problem with reduced utility, the Stone–Geary bundle at `Z` is optimal in the
three-good problem. -/
theorem krx_householdOptimal_of_reduced {θ ρ n ηA ηM ηS γA γS pA pS a0 : ℝ} {r w a Z : ℝ → ℝ}
    (hθ : θ ≠ 1) (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS)
    (hopt : HouseholdOptimal ρ n (stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS) r
      (fun t => w t - (pA * γA - pS * γS)) a0 a Z) :
    krx_HouseholdOptimal θ ρ n ηA ηM ηS γA γS r w (fun _ => pA) (fun _ => pS) a0 a
      (fun t => stoneGeary_demandA ηA ηM ηS γA pA (Z t))
      (fun t => stoneGeary_demandM ηA ηM ηS (Z t))
      (fun t => stoneGeary_demandS ηA ηM ηS γS pS (Z t)) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  set Δ := pA * γA - pS * γS with hΔ
  have h0 := hopt.1.init
  have hZ := hopt.1.cpos
  have hZc := hopt.1.ccont
  have ha := hopt.1.budget
  obtain ⟨hdA, hdM, hdS⟩ := stoneGeary_demand_continuousOn (ηA := ηA) (ηM := ηM) (ηS := ηS)
    (γA := γA) (γS := γS) (pA := fun _ => pA) (pS := fun _ => pS) continuousOn_const
    continuousOn_const hZc (fun _ _ => hpA.ne') (fun _ _ => hpS.ne') hs.ne'
  refine ⟨⟨h0, fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
      (hZ t ht)).1,
    fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS (hZ t ht)).2.1,
    fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS (hZ t ht)).2.2,
    hdA, hdM, hdS, fun t ht => ?_, hopt.1.npg⟩, ?_⟩
  · convert ha t ht using 1
    rw [stoneGeary_demand_expenditure hA hM hS hpA hpS]
    ring
  intro a' cA' cM' cS' hf ε hεpos
  set Z' : ℝ → ℝ := fun t => stoneGeary_supernumerary γA γS pA pS (cA' t) (cM' t) (cS' t)
    with hZ'
  have hZ'pos : ∀ t, 0 ≤ t → 0 < Z' t := fun t ht => by
    simp only [hZ', stoneGeary_supernumerary]
    have := mul_pos hpA (sub_pos.mpr (hf.cA_pos t ht))
    have := mul_pos hpS (hf.cS_pos t ht)
    have := hf.cM_pos t ht
    linarith
  have hZ'c : ContinuousOn Z' (Ici 0) := by
    simp only [hZ', stoneGeary_supernumerary]
    exact ((continuousOn_const.mul (hf.cA_cont.sub continuousOn_const)).add hf.cM_cont).add
      (continuousOn_const.mul (hf.cS_cont.add continuousOn_const))
  have hfeas : HouseholdFeasible n r (fun t => w t - Δ) a0 a' Z' :=
    ⟨hf.init, hZ'pos, hZ'c, fun t ht => by
      convert hf.budget t ht using 1
      simp only [hZ', stoneGeary_supernumerary, hΔ]
      ring, hf.npg⟩
  filter_upwards [hopt.2 a' Z' hfeas ε hεpos, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  refine le_trans ?_ hT
  -- pointwise comparison `u(c'(t)) ≤ v(Z'(t))`
  obtain ⟨hdA', hdM', hdS'⟩ := stoneGeary_demand_continuousOn (ηA := ηA) (ηM := ηM) (ηS := ηS)
    (γA := γA) (γS := γS) (pA := fun _ => pA) (pS := fun _ => pS) continuousOn_const
    continuousOn_const hZ'c (fun _ _ => hpA.ne') (fun _ _ => hpS.ne') hs.ne'
  have hsub : Icc 0 T ⊆ Ici 0 := Icc_subset_Ici_self
  have hI1 := (krx_integrand_continuousOn (ρ := ρ) (n := n) (ηA := ηA) (ηM := ηM) (ηS := ηS) hθ
    (hf.cA_cont.mono hsub) (hf.cM_cont.mono hsub) (hf.cS_cont.mono hsub)
    (fun t ht => hf.cA_pos t ht.1) (fun t ht => hf.cM_pos t ht.1)
    (fun t ht => hf.cS_pos t ht.1)).intervalIntegrable_of_Icc (μ := volume) hT0
  have hI2 := (krx_integrand_continuousOn (ρ := ρ) (n := n) (ηA := ηA) (ηM := ηM) (ηS := ηS) hθ
    (hdA'.mono hsub) (hdM'.mono hsub) (hdS'.mono hsub)
    (fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
      (hZ'pos t ht.1)).1)
    (fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
      (hZ'pos t ht.1)).2.1)
    (fun t ht => (stoneGeary_demand_pos (γA := γA) hA hM hS hpA hpS
      (hZ'pos t ht.1)).2.2)).intervalIntegrable_of_Icc (μ := volume) hT0
  refine intervalIntegral.integral_mono_on hT0 hI1 hI2 fun t ht => ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hc := stoneGeary_aggregator_le (ηA := ηA) (ηM := ηM) (ηS := ηS) hA hM hS hpA hpS
    (hf.cA_pos t ht.1) (hf.cM_pos t ht.1) (hf.cS_pos t ht.1) (le_refl (Z' t))
  obtain ⟨q1, q2, q3⟩ := stoneGeary_demand_pos (γA := γA) (γS := γS) (ηA := ηA) (ηM := ηM)
    (ηS := ηS) hA hM hS hpA hpS (hZ'pos t ht.1)
  exact (krx_crra_strictMono hθ).monotoneOn
    (stoneGeary_aggregator_pos (hf.cA_pos t ht.1) (hf.cM_pos t ht.1) (hf.cS_pos t ht.1))
    (stoneGeary_aggregator_pos q1 q2 q3) hc

/-- **Detrended solutions with an optimal household are equilibria**: `krx_equilibrium_of_detrended`
with household optimality of the Stone–Geary plan at `Z = zX` (assets `kX`) assumed in place of the
costate and transversality conditions. -/
theorem krx_equilibrium_of_detrended_household {E : krx_Economy} (hE : krx_Admissible E)
    {k c : ℝ → ℝ} (hk : ∀ t, 0 ≤ t → 0 < k t) (hfk : ∀ t, 0 ≤ t → 0 < E.f (k t))
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k
      (E.BM * E.f (k t) - (E.n + E.g) * k t - c t - krx_Δ E / krx_X E t) t)
    (hc : ∀ t, 0 ≤ t → 0 < c t) (hK0 : E.K0 = k 0 * E.X0 * E.L0)
    (hserv : ∀ t, 0 ≤ t →
      E.γS < E.ηS * (c t * krx_X E t) / ((E.ηA + E.ηM + E.ηS) * krx_pS E))
    (hman : ∀ t, 0 ≤ t → (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * c t + krx_Δ E / krx_X E t <
      E.BM * E.f (k t))
    (hhh : krx_HouseholdOptimal E.θ E.ρ E.n E.ηA E.ηM E.ηS E.γA E.γS
      (krx_detrendedPath E k c).r (krx_detrendedPath E k c).w (fun _ => krx_pA E)
      (fun _ => krx_pS E) (E.K0 / E.L0) (fun t => k t * krx_X E t)
      (krx_detrendedPath E k c).cA (krx_detrendedPath E k c).cM (krx_detrendedPath E k c).cS) :
    krx_Equilibrium E (krx_detrendedPath E k c) ∧
      (∀ t, krx_Z E (krx_detrendedPath E k c) t = c t * krx_X E t) ∧
      ∀ t, 0 ≤ t → (krx_detrendedPath E k c).K t / (krx_X E t * krx_L E t) = k t := by
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by linarith
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hBA := hE.BA_pos
  have hBM := hE.BM_pos
  have hBS := hE.BS_pos
  have hX := krx_X_pos hE
  have hL := krx_L_pos hE
  set P := krx_detrendedPath E k c with hP
  set Z : ℝ → ℝ := fun t => c t * krx_X E t with hZ
  have hZpos : ∀ t, 0 ≤ t → 0 < Z t := fun t ht => mul_pos (hc t ht) (hX t)
  -- consumption facts
  have hcA : ∀ t, 0 ≤ t → E.γA < P.cA t := fun t ht =>
    (stoneGeary_demand_pos (γS := E.γS) hA hM hS hpA hpS (hZpos t ht)).1
  have hcApos : ∀ t, 0 ≤ t → 0 < P.cA t := fun t ht => lt_of_le_of_lt hE.γA_nonneg (hcA t ht)
  have hcSpos : ∀ t, 0 ≤ t → 0 < P.cS t := fun t ht => by
    simp only [hP, krx_detrendedPath, stoneGeary_demandS]
    have := hserv t ht
    linarith
  have hexp : ∀ t, krx_pA E * P.cA t + P.cM t + krx_pS E * P.cS t = Z t + krx_Δ E := fun t =>
    stoneGeary_demand_expenditure hA hM hS hpA hpS
  have hcM : ∀ t, P.cM t = E.ηM / (E.ηA + E.ηM + E.ηS) * Z t := fun t => by
    simp only [hP, krx_detrendedPath, stoneGeary_demandM, hZ]
    field_simp
  -- employment
  have hLA : ∀ t, 0 ≤ t → 0 < P.LA t := fun t ht => by
    simp only [hP, krx_detrendedPath]
    have := hcApos t ht
    have := hfk t ht
    have := hX t
    have := hL t
    positivity
  have hLS : ∀ t, 0 ≤ t → 0 < P.LS t := fun t ht => by
    simp only [hP, krx_detrendedPath]
    have := hcSpos t ht
    have := hfk t ht
    have := hX t
    have := hL t
    positivity
  have hLsum : ∀ t, 0 ≤ t → P.LA t + P.LM t + P.LS t = krx_L E t := fun t _ => by
    simp only [hP, krx_detrendedPath]
    ring
  -- `B^M X L^M f(k) = B^M X L f(k) − L (p^A c^A + p^S c^S)`
  have hYM : ∀ t, 0 ≤ t → E.BM * (krx_X E t * P.LM t) * E.f (k t) =
      E.BM * krx_X E t * krx_L E t * E.f (k t) -
        krx_L E t * (krx_pA E * P.cA t + krx_pS E * P.cS t) := fun t ht => by
    have := hfk t ht
    have := hX t
    simp only [hP, krx_detrendedPath, krx_pA, krx_pS]
    field_simp
    ring
  have hLM : ∀ t, 0 ≤ t → 0 < P.LM t := fun t ht => by
    have h1 := hYM t ht
    have h2 : krx_pA E * P.cA t + krx_pS E * P.cS t =
        (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * Z t + krx_Δ E := by
      have := hexp t
      rw [hcM t] at this
      field_simp at this ⊢
      linarith
    have h3 : 0 < E.BM * (krx_X E t * P.LM t) * E.f (k t) := by
      rw [h1, h2]
      have := hman t ht
      have hXt := hX t
      have hLt := hL t
      have : (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * Z t + krx_Δ E <
          E.BM * krx_X E t * E.f (k t) := by
        have e : (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * Z t + krx_Δ E =
            ((E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * c t + krx_Δ E / krx_X E t) * krx_X E t := by
          simp only [hZ]; field_simp
        rw [e]
        have := mul_lt_mul_of_pos_right (hman t ht) hXt
        linarith
      nlinarith
    have hfkt := hfk t ht
    have hXt := hX t
    by_contra hneg
    have hneg' := not_lt.mp hneg
    have : E.BM * (krx_X E t * P.LM t) * E.f (k t) ≤ 0 := by
      have : krx_X E t * P.LM t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hXt.le hneg'
      have := mul_nonpos_of_nonneg_of_nonpos hBM.le this
      exact mul_nonpos_of_nonpos_of_nonneg this hfkt.le
    linarith
  -- sectoral capital–labour ratios all equal `k`
  have hKAe : ∀ t, P.KA t = k t * (krx_X E t * P.LA t) := fun t => by
    simp only [hP, krx_detrendedPath]; ring
  have hKMe : ∀ t, P.KM t = k t * (krx_X E t * P.LM t) := fun t => by
    simp only [hP, krx_detrendedPath]; ring
  have hKSe : ∀ t, P.KS t = k t * (krx_X E t * P.LS t) := fun t => by
    simp only [hP, krx_detrendedPath]; ring
  have hkA : ∀ t, 0 ≤ t → P.KA t / (krx_X E t * P.LA t) = k t := fun t ht => by
    rw [hKAe t, mul_div_cancel_right₀ _ (mul_pos (hX t) (hLA t ht)).ne']
  have hkM : ∀ t, 0 ≤ t → P.KM t / (krx_X E t * P.LM t) = k t := fun t ht => by
    rw [hKMe t, mul_div_cancel_right₀ _ (mul_pos (hX t) (hLM t ht)).ne']
  have hkS : ∀ t, 0 ≤ t → P.KS t / (krx_X E t * P.LS t) = k t := fun t ht => by
    rw [hKSe t, mul_div_cancel_right₀ _ (mul_pos (hX t) (hLS t ht)).ne']
  have hmax : ∀ t, 0 ≤ t → k (max t 0) = k t := fun t ht => by rw [max_eq_left ht]
  -- the household
  have haeq : (fun t => P.K t / krx_L E t) = fun t => k t * krx_X E t := by
    funext t
    have := hL t
    simp only [hP, krx_detrendedPath]
    field_simp
  have hZeq : ∀ t, krx_Z E P t = Z t := fun t =>
    stoneGeary_demand_supernumerary hA hM hS hpA hpS
  refine ⟨⟨fun t _ => ?_, hLsum, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, hLA, hLM, hLS,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩, hZeq,
    fun t ht => ?_⟩
  · simp only [hP, krx_detrendedPath]; ring
  · rw [hKAe t]; exact mul_pos (hk t ht) (mul_pos (hX t) (hLA t ht))
  · rw [hKMe t]; exact mul_pos (hk t ht) (mul_pos (hX t) (hLM t ht))
  · rw [hKSe t]; exact mul_pos (hk t ht) (mul_pos (hX t) (hLS t ht))
  · rw [hkA t ht]; simp only [hP, krx_detrendedPath, hmax t ht, krx_pA]; field_simp
  · rw [hkM t ht]; simp only [hP, krx_detrendedPath, hmax t ht]
  · rw [hkS t ht]; simp only [hP, krx_detrendedPath, hmax t ht, krx_pS]; field_simp
  · rw [hkA t ht]; simp only [hP, krx_detrendedPath, krx_pA]; field_simp
  · rw [hkM t ht]; simp only [hP, krx_detrendedPath]
  · rw [hkS t ht]; simp only [hP, krx_detrendedPath, krx_pS]; field_simp
  · simp only [hP, krx_detrendedPath, hK0, krx_X, krx_L, mul_zero, Real.exp_zero, mul_one]
  · rw [hkM t ht, hYM t ht]
    have h1 := ((hkd t ht).mul (krx_X_hasDerivAt E t)).mul (krx_L_hasDerivAt E t)
    refine h1.congr_deriv ?_
    have e := hexp t
    have hΔX : krx_Δ E / krx_X E t * krx_X E t = krx_Δ E := div_mul_cancel₀ _ (hX t).ne'
    simp only [hZ] at e
    simp only [Pi.mul_apply]
    linear_combination (krx_L E t) * e - (krx_L E t) * hΔX
  · rw [hkA t ht]
    have := hfk t ht
    have := hX t
    simp only [hP, krx_detrendedPath]
    field_simp
  · rw [hkS t ht]
    have := hfk t ht
    have := hX t
    simp only [hP, krx_detrendedPath]
    field_simp
  · rw [haeq]
    exact hhh
  · have := hX t
    have := hL t
    simp only [hP, krx_detrendedPath]
    field_simp

/-- Pointwise bound behind the borderline optimality proof: for `Z, Z' > 0` and `κ > 0`, the
first-order gain `(Z' − Z)/Z²` is at most `κ/Z` plus `(1 + κ)/κ` times the concavity loss
`(Z' − Z)²/(Z²Z')`. -/
theorem krx_bl_pointwise {Z Z' κ : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') (hκ : 0 < κ) :
    (Z' - Z) / Z ^ 2 ≤ κ * (1 / Z) + (1 + κ) / κ * ((Z' - Z) ^ 2 / (Z ^ 2 * Z')) := by
  have h : κ * (1 / Z) + (1 + κ) / κ * ((Z' - Z) ^ 2 / (Z ^ 2 * Z')) - (Z' - Z) / Z ^ 2 =
      (κ * κ * Z * Z' + (1 + κ) * (Z' - Z) ^ 2 - κ * (Z' - Z) * Z') / (κ * Z ^ 2 * Z') := by
    field_simp
  have h2 : 0 ≤ κ * κ * Z * Z' + (1 + κ) * (Z' - Z) ^ 2 - κ * (Z' - Z) * Z' := by
    have e : κ * κ * Z * Z' + (1 + κ) * (Z' - Z) ^ 2 - κ * (Z' - Z) * Z' =
        (Z' - Z) * (Z' - Z - κ * Z) + κ * κ * Z * Z' := by ring
    rcases le_or_gt (Z' - Z) (κ * Z) with h3 | h3
    · have h4 : κ * (Z' - Z) * Z' ≤ κ * (κ * Z) * Z' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hκ.le) hZ'.le
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + κ) (sq_nonneg (Z' - Z))]
    · have h4 : 0 < Z' - Z := (mul_pos hκ hZ).trans h3
      have h5 : κ * Z * (Z' - Z) ≤ (Z' - Z) * (Z' - Z) := mul_le_mul_of_nonneg_right h3.le h4.le
      have h6 : 0 ≤ κ * κ * Z * Z' := by positivity
      nlinarith
  have h3 : 0 ≤ κ * (1 / Z) + (1 + κ) / κ * ((Z' - Z) ^ 2 / (Z ^ 2 * Z')) - (Z' - Z) / Z ^ 2 := by
    rw [h]; exact div_nonneg h2 (by positivity)
  linarith

/-- **Optimality without the transversality condition.** One-good household with `ρ = n` and
utility `A(1 − 1/y) + B` (CRRA `2`), continuous interest rate, and a feasible plan `(a, Z)`
satisfying the Euler equation in the form `D(t) = Z(0)²/Z(t)²` (`D` the discount factor). Let
`q = a/Z²`, which is proportional to discounted wealth. Suppose `q ≤ C`; `q` is below every
`η > 0` at arbitrarily late dates; and on late intervals on which `q ≥ η`, a function `J` with
`J̇ ≥ 1/Z` increases by at most `P(η)`. Then the plan is catching-up optimal, whether or not
`q → 0`. (To gain at a date when discounted wealth is high, a rival plan must borrow against it
and repay before wealth is next low; each such round costs a fixed amount of utility by concavity,
so the total loss diverges.) -/
theorem krx_bl_household_optimal {ρ a0 A B C : ℝ} {v r w a Z J J' : ℝ → ℝ} (hA : 0 < A)
    (hv : ∀ y, 0 < y → v y = A * (1 - 1 / y) + B) (hr : Continuous r)
    (hf : HouseholdFeasible ρ r w a0 a Z)
    (hD : ∀ t, 0 ≤ t → household_discount ρ r t = Z 0 ^ 2 / Z t ^ 2)
    (hqC : ∀ t, 0 ≤ t → a t / Z t ^ 2 ≤ C)
    (hlow : ∀ η > 0, ∃ᶠ t in atTop, a t / Z t ^ 2 < η)
    (hJd : ∀ t, 0 ≤ t → HasDerivAt J (J' t) t) (hJ' : ∀ t, 0 ≤ t → 1 / Z t ≤ J' t)
    (hsoj : ∀ η > 0, ∃ T P, 0 < P ∧ ∀ s t, T ≤ s → s ≤ t →
      (∀ u, s ≤ u → u ≤ t → η ≤ a u / Z u ^ 2) → J t - J s ≤ P) :
    HouseholdOptimal ρ ρ v r w a0 a Z := by
  refine ⟨hf, fun a' Z' hf' ε hε => ?_⟩
  have hZ := hf.cpos
  have hZ' := hf'.cpos
  have hZ0 := hZ 0 le_rfl
  set D := household_discount ρ r with hDdef
  have hDd : ∀ t, HasDerivAt D (-(r t - ρ) * D t) t := fun t => by
    have h1 := (household_hasDerivAt_integral (hr.sub continuous_const) t (b := fun s => r s - ρ))
    refine h1.neg.exp.congr_deriv ?_
    change Real.exp (-∫ s in (0 : ℝ)..t, (r s - ρ)) * -(r t - ρ) =
      -(r t - ρ) * Real.exp (-∫ s in (0 : ℝ)..t, (r s - ρ))
    ring
  -- discounted extra spending
  set S : ℝ → ℝ := fun t => D t * (a t - a' t) / Z 0 ^ 2 with hS
  have hSd : ∀ t, 0 ≤ t → HasDerivAt S ((Z' t - Z t) / Z t ^ 2) t := fun t ht => by
    refine (((hDd t).mul ((hf.budget t ht).sub (hf'.budget t ht))).div_const
      (Z 0 ^ 2)).congr_deriv ?_
    have h1 := (hZ t ht).ne'
    simp only [Pi.sub_apply]
    rw [hD t ht]
    field_simp
    ring
  -- objective differences
  have hcv : ∀ {X : ℝ → ℝ}, (∀ t, 0 ≤ t → 0 < X t) → ContinuousOn X (Ici 0) →
      ContinuousOn (fun t => A * (1 - 1 / X t) + B) (Ici 0) := fun hX hXc =>
    (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.div hXc fun t ht => (hX t ht).ne'))).add continuousOn_const
  have hobj : ∀ {X : ℝ → ℝ}, (∀ t, 0 ≤ t → 0 < X t) → ∀ T, 0 ≤ T →
      household_objective ρ ρ v X T = ∫ t in (0 : ℝ)..T, (A * (1 - 1 / X t) + B) :=
    fun hX T hT => by
      unfold household_objective
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hT] at ht
      simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul]
      exact hv _ (hX t ht.1)
  set ℓ : ℝ → ℝ := fun t => (Z' t - Z t) ^ 2 / (Z t ^ 2 * Z' t) with hℓ
  set Λ : ℝ → ℝ := fun T => S T - (∫ t in (0 : ℝ)..T, (1 / Z t - 1 / Z' t)) with hΛ
  have hGc : ContinuousOn (fun t => 1 / Z t - 1 / Z' t) (Ici 0) :=
    (continuousOn_const.div hf.ccont fun t ht => (hZ t ht).ne').sub
      (continuousOn_const.div hf'.ccont fun t ht => (hZ' t ht).ne')
  have hScont : ContinuousOn S (Ici 0) := fun t ht =>
    (hSd t ht).continuousAt.continuousWithinAt
  have hΛd : ∀ t, 0 < t → HasDerivAt Λ (ℓ t) t := fun t ht => by
    have h1 : HasDerivAt (fun T => ∫ t in (0 : ℝ)..T, (1 / Z t - 1 / Z' t))
        (1 / Z t - 1 / Z' t) t := by
      refine intervalIntegral.integral_hasDerivAt_right
        ((hGc.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable) ?_
        (hGc.continuousAt (Ici_mem_nhds ht))
      exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
        (hGc.mono Ioi_subset_Ici_self) t ht
    refine ((hSd t ht.le).sub h1).congr_deriv ?_
    have h2 := (hZ t ht.le).ne'
    have h3 := (hZ' t ht.le).ne'
    simp only [hℓ]
    field_simp
  have hℓ0 : ∀ t, 0 ≤ t → 0 ≤ ℓ t := fun t ht =>
    div_nonneg (sq_nonneg _) (mul_pos (pow_pos (hZ t ht) 2) (hZ' t ht)).le
  have hΛcont : ContinuousOn Λ (Ici 0) := by
    refine hScont.sub fun T hT => ?_
    have hT0 : (0 : ℝ) ≤ T := hT
    have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (f := fun t => 1 / Z t - 1 / Z' t) (a := 0) (b₁ := 0) (b₂ := T + 1)
      ((hGc.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Ici_self)).intervalIntegrable)
      left_mem_uIcc
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ T + 1)] at h1
    refine (h1 T ⟨hT0, by linarith⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio (T + 1), isOpen_Iio, by simp, fun x hx => ⟨hx.2, le_of_lt hx.1⟩⟩
  have hΛmono : MonotoneOn Λ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hΛcont (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hΛd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hΛd t ht).deriv]
      exact hℓ0 t (le_of_lt ht)
  have hΛ0 : Λ 0 = 0 := by simp [hΛ, hS, hf.init, hf'.init]
  have hΛnonneg : ∀ t, 0 ≤ t → 0 ≤ Λ t := fun t ht =>
    hΛ0 ▸ hΛmono (mem_Ici.mpr le_rfl) ht ht
  have hdiff : ∀ T, 0 ≤ T → household_objective ρ ρ v Z' T - household_objective ρ ρ v Z T =
      A * (S T - Λ T) := fun T hT => by
    have hsub : uIcc 0 T ⊆ Ici 0 := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
    rw [hobj hZ' T hT, hobj hZ T hT, ← intervalIntegral.integral_sub
      ((hcv hZ' hf'.ccont).mono hsub).intervalIntegrable
      ((hcv hZ hf.ccont).mono hsub).intervalIntegrable]
    simp only [hΛ, sub_sub_cancel]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  -- no-Ponzi bound on extra spending
  have hSq : ∀ η > 0, ∀ᶠ t in atTop, S t ≤ a t / Z t ^ 2 + η := fun η hη => by
    filter_upwards [hf'.npg (η * Z 0 ^ 2) (by positivity), eventually_ge_atTop 0] with t h1 h2
    have h3 : S t = a t / Z t ^ 2 - D t * a' t / Z 0 ^ 2 := by
      have := (hZ t h2).ne'
      simp only [hS]
      rw [mul_sub, sub_div, hD t h2]
      field_simp
    have h4 : -η ≤ D t * a' t / Z 0 ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  by_contra hcon
  set ε1 := ε / A with hε1
  have hε1pos : 0 < ε1 := div_pos hε hA
  have hfreq : ∃ᶠ T in atTop, ε1 < S T - Λ T := by
    rw [not_eventually] at hcon
    refine (hcon.and_eventually (eventually_ge_atTop 0)).mono fun T hT => ?_
    have h1 := hdiff T hT.2
    have h2 := not_le.mp hT.1
    rw [hε1, div_lt_iff₀ hA]
    linarith
  -- the loss is bounded, hence Cauchy
  have hΛb : ∀ t, 0 ≤ t → Λ t ≤ C + 1 := fun t ht => by
    obtain ⟨T, h1, h2, h3⟩ := (hfreq.and_eventually
      ((hSq 1 one_pos).and (eventually_ge_atTop t))).exists
    have h4 := hΛmono ht (ht.trans h3 : 0 ≤ T) h3
    have h5 := hqC T (ht.trans h3)
    linarith
  have hcauchy : ∀ δ > 0, ∃ T1, 0 ≤ T1 ∧ ∀ s t, T1 ≤ s → s ≤ t → Λ t - Λ s ≤ δ :=
    fun δ hδ => by
      have hbdd : BddAbove (Λ '' Ici 0) := ⟨C + 1, by rintro _ ⟨t, ht, rfl⟩; exact hΛb t ht⟩
      have hne : (Λ '' Ici 0).Nonempty := ⟨_, 0, mem_Ici.mpr le_rfl, rfl⟩
      obtain ⟨_, ⟨T1, hT1, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne
        (sub_lt_self (sSup (Λ '' Ici 0)) hδ)
      refine ⟨T1, hT1, fun s t hs hst => ?_⟩
      have hs0 : (0 : ℝ) ≤ s := le_trans hT1 hs
      have h2 := le_csSup hbdd ⟨t, hs0.trans hst, rfl⟩
      have h3 := hΛmono hT1 hs0 hs
      linarith
  obtain ⟨T2, P, hP, hsojP⟩ := hsoj (ε1 / 4) (by positivity)
  set κ := ε1 / (8 * (P + 1)) with hκ
  have hκpos : 0 < κ := by positivity
  set M := (1 + κ) / κ with hM
  have hMpos : 0 < M := by positivity
  obtain ⟨T1, hT10, hT1⟩ := hcauchy (ε1 / (8 * M)) (by positivity)
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp (hSq (ε1 / 4) (by positivity))
  set T0 := max (max T1 T2) T3 with hT0
  obtain ⟨s0, hs01, hs02⟩ := (frequently_atTop.mp (hlow (ε1 / 4) (by positivity))) T0
  have hs0T1 : T1 ≤ s0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hs01
  have hs0T2 : T2 ≤ s0 := ((le_max_right _ _).trans (le_max_left _ _)).trans hs01
  have hs0T3 : T3 ≤ s0 := (le_max_right _ _).trans hs01
  have hs00 : 0 ≤ s0 := hT10.trans hs0T1
  obtain ⟨T, hTs, hTS⟩ := (frequently_atTop.mp hfreq) s0
  have hT0' := hs00.trans hTs
  have hST : ε1 < S T := by linarith [hΛnonneg T hT0']
  have hSs0 : S s0 < ε1 / 2 := by linarith [hT3 s0 hs0T3]
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := krx_traj_last_exit (k := fun t => -S t) (b := -(ε1 / 2)) hTs
    (hScont.neg.mono fun x hx => hs00.trans hx.1) (neg_le_neg hSs0.le)
    (neg_lt_neg (by linarith))
  have hs3' : S s = ε1 / 2 := neg_injective hs3
  have hs0' : 0 ≤ s := hs00.trans hs1
  have hSge : ∀ u, s ≤ u → u ≤ T → ε1 / 2 ≤ S u := fun u h1 h2 => by
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3, hs3']
    · exact (neg_lt_neg_iff.mp (hs4 u h3 h2)).le
  have hJb := hsojP s T (hs0T2.trans hs1) hs2.le fun u h1 h2 => by
    linarith [hSge u h1 h2, hT3 u (hs0T3.trans (hs1.trans h1))]
  have hΛb2 := hT1 s T (hs0T1.trans hs1) hs2.le
  -- integrate the pointwise bound
  have hcomp : S T - S s ≤ κ * (J T - J s) + M * (Λ T - Λ s) := by
    have hJcont : ContinuousOn J (Icc s T) := fun u hu =>
      (hJd u (hs0'.trans hu.1)).continuousAt.continuousWithinAt
    have hsubI : Icc s T ⊆ Ici 0 := fun u hu => hs0'.trans hu.1
    have hmono : MonotoneOn (fun t => κ * J t + M * Λ t - S t) (Icc s T) := by
      have hdd : ∀ u ∈ Ioo s T, HasDerivAt (fun t => κ * J t + M * Λ t - S t)
          (κ * J' u + M * ℓ u - (Z' u - Z u) / Z u ^ 2) u := fun u hu =>
        have hu0 : 0 < u := hs0'.trans_lt hu.1
        (((hJd u hu0.le).const_mul κ).add ((hΛd u hu0).const_mul M)).sub (hSd u hu0.le)
      refine monotoneOn_of_deriv_nonneg (convex_Icc s T)
        (((continuousOn_const.mul hJcont).add (continuousOn_const.mul (hΛcont.mono hsubI))).sub
          (hScont.mono hsubI)) (fun u hu => ?_) fun u hu => ?_
      · rw [interior_Icc] at hu
        exact (hdd u hu).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hu
        have hu0 : 0 ≤ u := hs0'.trans hu.1.le
        rw [(hdd u hu).deriv]
        have h1 := krx_bl_pointwise (hZ u hu0) (hZ' u hu0) hκpos
        have h2 := mul_le_mul_of_nonneg_left (hJ' u hu0) hκpos.le
        simp only [hM, hℓ]
        linarith
    have := hmono ⟨le_rfl, hs2.le⟩ ⟨hs2.le, le_rfl⟩ hs2.le
    simp only at this
    linarith
  have h1 : κ * (J T - J s) ≤ ε1 / 8 := by
    calc κ * (J T - J s) ≤ κ * (P + 1) := mul_le_mul_of_nonneg_left (by linarith) hκpos.le
      _ = ε1 / 8 := by rw [hκ]; field_simp
  have h2 : M * (Λ T - Λ s) ≤ ε1 / 8 := by
    calc M * (Λ T - Λ s) ≤ M * (ε1 / (8 * M)) := mul_le_mul_of_nonneg_left hΛb2 hMpos.le
      _ = ε1 / 8 := by field_simp
  linarith

/-- Example economy 5: `θ = 2`, `ρ = n = 1`, `g = 0`, `η^j = 1/3`, `γ^A = γ^S = 0`, `B^j = 1`,
`L(0) = X(0) = K(0) = 1`, `f = krx_bl_f`. Here `ρ + εg = n + g = 1 < f'(k)` for every `k`. -/
noncomputable def krx_example5 : krx_Economy where
  θ := 2
  ρ := 1
  n := 1
  g := 0
  ηA := 1 / 3
  ηM := 1 / 3
  ηS := 1 / 3
  γA := 0
  γS := 0
  BA := 1
  BM := 1
  BS := 1
  L0 := 1
  X0 := 1
  K0 := 1
  f := krx_bl_f

theorem krx_example5_admissible : krx_Admissible krx_example5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [krx_example5, stoneGeary_elasticity]

/-- **An equilibrium that violates the transversality condition.** Economy 5 satisfies all the
standing assumptions and (20.21), with `ρ + εg = n + g`. It has a competitive equilibrium in which
the household's transversality expression equals a positive constant at arbitrarily late dates (and
has lim inf `0`), so `krx_MaxPrinciple` fails. -/
theorem krx_example5_equilibrium :
    ∃ P, krx_Equilibrium krx_example5 P ∧ ¬ krx_MaxPrinciple krx_example5 P := by
  have hE := krx_example5_admissible
  obtain ⟨hconc, hdiff, hfp, hf0⟩ := krx_bl_f_facts
  obtain ⟨τ, h0, hmono, htop, hτd, hkd, hzd⟩ := krx_bl_path
  set k : ℝ → ℝ := fun t => Real.exp (τ t) with hk
  set z : ℝ → ℝ := fun t => Real.exp (τ t / 2) * krx_bl_s (τ t) with hz
  have hkpos : ∀ t, 0 < k t := fun t => Real.exp_pos _
  have hzpos : ∀ t, 0 < z t := fun t => mul_pos (Real.exp_pos _) (krx_bl_s_pos _)
  have hX : ∀ t, krx_X krx_example5 t = 1 := fun t => by simp [krx_X, krx_example5]
  have hΔ : krx_Δ krx_example5 = 0 := by simp [krx_Δ, krx_example5]
  have hε : krx_ε krx_example5 = 2 := by norm_num [krx_ε, krx_example5, stoneGeary_elasticity]
  have hz0 : z 0 = 1 := by simp [hz, h0, krx_bl_s, krx_bl_h]
  have hk0 : k 0 = 1 := by simp [hk, h0]
  have hzc : ContinuousOn z (Ici 0) := fun t ht =>
    (hzd t ht).continuousAt.continuousWithinAt
  have hkz : ∀ t, k t / z t ^ 2 = 1 / (1 + krx_bl_h (τ t) ^ 2) := fun t => by
    have h1 : z t ^ 2 = k t * (1 + krx_bl_h (τ t) ^ 2) := by
      simp only [hz, hk]
      rw [mul_pow, krx_bl_s_sq, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [h1]
    have := (hkpos t).ne'
    field_simp
  have hfk : ∀ t, 2 * z t + k t = krx_bl_f (k t) := fun t => by
    simp only [hz, hk]
    unfold krx_bl_f
    rw [Real.log_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 4; ring
  have hτc : ContinuousOn τ (Ici 0) := fun t ht => (hτd t ht).continuousAt.continuousWithinAt
  have hsurj : ∀ T, 0 ≤ T → ∀ x, τ T ≤ x → ∃ t, T ≤ t ∧ τ t = x := fun T hT x hx => by
    obtain ⟨T', h1, h2⟩ := ((htop.eventually_ge_atTop x).and (eventually_ge_atTop T)).exists
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h2 (hτc.mono fun u hu => hT.trans hu.1)
      ⟨hx, h1⟩
    exact ⟨t, ht.1, hte⟩
  have hderiv : ∀ t, deriv krx_bl_f (k t) = krx_bl_Γ (τ t) + 1 := fun t => by
    rw [(krx_bl_f_hasDerivAt (hkpos t)).deriv]
    simp only [hk, Real.log_exp]
  set P := krx_detrendedPath krx_example5 k z with hP
  have hrt : ∀ t, 0 ≤ t → P.r t = krx_bl_Γ (τ t) + 1 := fun t ht => by
    simp only [hP, krx_detrendedPath, max_eq_left ht]
    change (1 : ℝ) * deriv krx_bl_f (k t) = _
    rw [one_mul, hderiv]
  have hrc : Continuous P.r := by
    have hkc : ContinuousOn k (Ici 0) := fun t ht => (hkd t ht).continuousAt.continuousWithinAt
    have h1 : Continuous fun t : ℝ => k (max t 0) :=
      hkc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
    have h2 : Continuous fun t : ℝ => deriv krx_bl_f (k (max t 0)) :=
      (krx_deriv_continuousOn hconc hdiff).comp_continuous h1 fun t => hkpos _
    exact continuous_const.mul h2
  -- Euler: the discount factor is `1/z²`
  have hinv : ∀ t, 0 ≤ t → HasDerivAt (fun t => 1 / z t ^ 2)
      (-(P.r t - 1) * (1 / z t ^ 2)) t := fun t ht => by
    have h1 := ((hzd t ht).pow 2).inv (pow_pos (hzpos t) 2).ne'
    rw [hrt t ht]
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => one_div _)).congr_deriv ?_
    have := (hzpos t).ne'
    change -(((2 : ℕ) : ℝ) * z t ^ (2 - 1) * (z t * (krx_bl_Γ (τ t) / 2))) / (z t ^ 2) ^ 2 = _
    norm_num
    field_simp
  have hDz : ∀ t, 0 ≤ t → household_discount 1 P.r t = z 0 ^ 2 / z t ^ 2 := fun t ht => by
    have h1 := (household_costate_formula (n := 1) hrc hinv ht).2
    simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul, hz0] at h1
    rw [hz0]
    linarith
  -- the one-good household
  have hopt : HouseholdOptimal krx_example5.ρ krx_example5.n
      (stoneGeary_reducedUtility krx_example5.θ krx_example5.ηA krx_example5.ηM krx_example5.ηS
        krx_example5.γA krx_example5.γS (krx_pA krx_example5) (krx_pS krx_example5)) P.r
      (fun t => P.w t - (krx_pA krx_example5 * krx_example5.γA -
        krx_pS krx_example5 * krx_example5.γS)) 1 k z := by
    refine krx_bl_household_optimal (A := krx_scale krx_example5) (C := 1) (J := τ)
      (B := (stoneGeary_kappa krx_example5.ηA krx_example5.ηM krx_example5.ηS
        (krx_pA krx_example5) (krx_pS krx_example5) ^ (1 - krx_example5.θ) - 1) /
          (1 - krx_example5.θ))
      (stoneGeary_scale_pos hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE) (krx_pS_pos hE))
      (fun y hy => ?_) hrc ⟨hk0, fun t _ => hzpos t, hzc, fun t ht => ?_, fun η hη => ?_⟩ hDz
      (fun t _ => ?_) (fun η hη => ?_) hτd (fun t _ => ?_) fun η hη => ?_
    · rw [stoneGeary_reducedUtility_eq hE.θ_ne_one hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
        (krx_pS_pos hE) hy]
      have h1 : stoneGeary_elasticity krx_example5.θ krx_example5.ηA krx_example5.ηM
          krx_example5.ηS = 2 := hε
      rw [h1]
      congr 2
      unfold crraUtility
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      ring
    · refine (hkd t ht).congr_deriv ?_
      rw [hrt t ht]
      simp only [hP, krx_detrendedPath]
      change _ = (krx_bl_Γ (τ t) + 1 - 1) * k t + (1 * krx_X krx_example5 t *
        (krx_bl_f (k t) - k t * deriv krx_bl_f (k t)) - (krx_pA krx_example5 * 0 -
          krx_pS krx_example5 * 0)) - z t
      rw [hderiv, hX]
      simp only [hk, hz]
      ring
    · exact Eventually.of_forall fun T =>
        (neg_nonpos.mpr hη.le).trans (mul_pos (Real.exp_pos _) (hkpos T)).le
    · rw [hkz, div_le_one (by positivity)]
      nlinarith [sq_nonneg (krx_bl_h (τ t))]
    · refine frequently_atTop.mpr fun T => ?_
      obtain ⟨x, hx1, hx2⟩ := (frequently_atTop.mp (krx_bl_oscillates.2 (1 / η)))
        (τ (max T 0))
      obtain ⟨t, ht1, ht2⟩ := hsurj (max T 0) (le_max_right _ _) x hx1
      refine ⟨t, (le_max_left _ _).trans ht1, ?_⟩
      rw [hkz, ht2, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hη] at hx2
      linarith
    · have h1 : 1 ≤ krx_bl_s (τ t) ^ 2 := by
        rw [krx_bl_s_sq]; nlinarith [sq_nonneg (krx_bl_h (τ t))]
      have h2 := krx_bl_s_pos (τ t)
      have h3 := Real.exp_pos (τ t / 2)
      simp only [hz]
      rw [Real.exp_neg, div_le_iff₀ (mul_pos h3 h2)]
      have e : (Real.exp (τ t / 2))⁻¹ * krx_bl_s (τ t) * (Real.exp (τ t / 2) * krx_bl_s (τ t)) =
          krx_bl_s (τ t) ^ 2 := by field_simp
      rw [e]
      exact h1
    · have hMpos : 0 < 1 / η + 1 := by positivity
      obtain ⟨T, hT0, hT⟩ := krx_bl_sojourn hMpos
      obtain ⟨T', hT'⟩ := eventually_atTop.mp (htop.eventually_ge_atTop T)
      refine ⟨max T' 0, 40 * (1 / η + 1), by positivity, fun s t hs hst hq => ?_⟩
      have hs0 : 0 ≤ s := (le_max_right _ _).trans hs
      refine hT (τ s) (τ t) (hT' s ((le_max_left _ _).trans hs)) (hmono.monotone hst)
        fun x hx1 hx2 => ?_
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hst
        (hτc.mono fun u hu => hs0.trans hu.1) ⟨hx1, hx2⟩
      have h1 := hq u hu.1 hu.2
      rw [hkz, le_div_iff₀ (by positivity)] at h1
      have h2 : krx_bl_h (τ u) ^ 2 ≤ 1 / η := by
        rw [le_div_iff₀ hη]; nlinarith
      refine abs_le_of_sq_le_sq ?_ hMpos.le
      have h3 : 0 < 1 / η := by positivity
      nlinarith
  -- the equilibrium
  have ek : (fun t => k t * krx_X krx_example5 t) = k := by funext t; rw [hX, mul_one]
  have ez : ∀ t, z t * krx_X krx_example5 t = z t := fun t => by rw [hX, mul_one]
  have hhh := krx_householdOptimal_of_reduced hE.θ_ne_one hE.ηA_pos hE.ηM_pos hE.ηS_pos
    (krx_pA_pos hE) (krx_pS_pos hE) hopt
  obtain ⟨heq, hZ, hkeq⟩ := krx_equilibrium_of_detrended_household hE (k := k) (c := z)
    (fun t _ => hkpos t) (fun t _ => by
      change 0 < krx_bl_f (k t)
      rw [← hfk]; linarith [hzpos t, hkpos t])
    (fun t ht => (hkd t ht).congr_deriv (by
      rw [hΔ, zero_div, sub_zero]
      change krx_bl_f (k t) - k t - z t = 1 * krx_bl_f (k t) - (1 + 0) * k t - z t
      ring))
    (fun t _ => hzpos t) (by rw [hk0]; norm_num [krx_example5])
    (fun t _ => by
      rw [ez]
      have := hzpos t
      simp only [krx_example5, krx_pS]
      positivity)
    (fun t _ => by
      rw [hΔ, zero_div, add_zero]
      change (1 / 3 + 1 / 3) / (1 / 3 + 1 / 3 + 1 / 3) * z t < 1 * krx_bl_f (k t)
      rw [← hfk]
      linarith [hzpos t, hkpos t])
    (by
      rw [ek]
      have e1 : krx_example5.K0 / krx_example5.L0 = 1 := by norm_num [krx_example5]
      rw [e1]
      simp only [krx_detrendedPath, ez]
      exact hhh)
  refine ⟨P, heq, ?_⟩
  rintro ⟨μ, hμ, -, htvc⟩
  have hscale : 0 < krx_scale krx_example5 :=
    stoneGeary_scale_pos hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE) (krx_pS_pos hE)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htvc.eventually_lt_const hscale)
  obtain ⟨x, hx1, hx2⟩ := (frequently_atTop.mp krx_bl_oscillates.1) (τ (max T 0))
  obtain ⟨t, ht1, ht2⟩ := hsurj (max T 0) (le_max_right _ _) x hx1
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht1
  have h1 := hT t ((le_max_left _ _).trans ht1)
  have hKL : P.K t / krx_L krx_example5 t = k t := by
    simp only [hP, krx_detrendedPath, hX, mul_one]
    exact mul_div_cancel_right₀ _ (krx_L_pos hE t).ne'
  have hq : k t / z t ^ 2 = 1 := by rw [hkz, ht2, hx2]; norm_num
  have hzz : z t ^ (-krx_ε krx_example5) = 1 / z t ^ 2 := by
    rw [hε, Real.rpow_neg (hzpos t).le, one_div]
    norm_num
  have hρn : Real.exp (-(krx_example5.ρ - krx_example5.n) * t) = 1 := by
    simp [krx_example5]
  rw [hμ t ht0, hZ t, ez, hKL, hzz, hρn] at h1
  have h2 : 1 * (krx_scale krx_example5 * (1 / z t ^ 2)) * k t =
      krx_scale krx_example5 * (k t / z t ^ 2) := by ring
  rw [h2, hq, mul_one] at h1
  exact lt_irrefl _ h1

/-- **`krx_MaxPrinciple` is not implied by equilibrium in general.** The standing assumptions, with
(20.21) and `g ≥ 0` but without a steady state and with `ρ + εg = n + g`, do not give the
transversality condition: the hypotheses `∃ k*` in `krx_maxPrinciple_holds` and
`ρ + εg ≠ n + g` in `krx_maxPrinciple_holds_of_discount_ne` cannot both be dropped. -/
theorem krx_maxPrinciple_general_false :
    ¬ ∀ (E : krx_Economy) (P : krx_Path), krx_Admissible E → StrictConcaveOn ℝ (Ici 0) E.f →
      (∀ k, 0 < k → DifferentiableAt ℝ E.f k) → (∀ k, 0 < k → 0 < deriv E.f k) → 0 ≤ E.f 0 →
      krx_Δ E = 0 → 0 ≤ E.g → krx_Equilibrium E P → krx_MaxPrinciple E P := by
  intro H
  obtain ⟨hconc, hdiff, hfp, hf0⟩ := krx_bl_f_facts
  obtain ⟨P, hP, hnot⟩ := krx_example5_equilibrium
  exact hnot (H krx_example5 P krx_example5_admissible hconc hdiff
    (fun k hk => one_pos.trans (hfp k hk)) hf0.ge (by simp [krx_Δ, krx_example5]) le_rfl hP)

end KRXBorderline

end Acemoglu.StructuralChange
