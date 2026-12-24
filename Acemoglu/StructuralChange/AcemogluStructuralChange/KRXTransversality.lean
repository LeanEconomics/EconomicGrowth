/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.DetrendedTrajectory

/-!
# Kongsamut–Rebelo–Xie: transversality, convergence and uniqueness for every equilibrium

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 816–820, Exercise 20.6
(MS p. 845). `KRXNecessity` derived the Euler equation and a lim-inf transversality condition from
household optimality. Here general equilibrium closes the gap: `(K/(XL), Z/X)` solves the
detrended Ramsey system of `DetrendedTrajectory`, with the decaying forcing term `Δ/X(t)` when
(20.21) fails.

Hypotheses throughout: the standing assumptions on `f`; `g ≥ 0` or (20.21); and a steady state
`k* > 0`, `B^M f'(k*) = ρ + εg` (`krx_steady_exists`: automatic under Inada conditions when
`ρ + εg > 0`).

* `krx_detrended_resource`, `krx_trajectory_of_equilibrium`, `krx_discounted_stock`: the reduction.
* `krx_maxPrinciple_holds`: **every equilibrium satisfies `krx_MaxPrinciple`**.
* `krx_discounted_capital_tendsto`: discounted per-capita capital tends to `0`.
* `krx_no_equilibrium`: no equilibrium exists when `ρ + εg ≤ n + g`.
* `krx_equilibrium_tendsto`: every equilibrium converges to the constant-growth ratios
  (`g > 0` or (20.21)), also when (20.21) fails and no constant growth path exists.
* `krx_equilibrium_unique`: any two equilibria coincide (`krx_SamePath`).
* `exercise_20_6_unconditional`: the saddle path is the detrended path of every equilibrium.
* `krx_example3_unique`, `krx_example4_unique`: instances.

`KRXNoSteadyState` treats the case without a steady state; `KRXBorderline` shows by example that
some such hypothesis is needed.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth
  RamseyCassKoopmans

section KRXTransversality

/-- The detrended resource constraint: in every equilibrium `k = K/(XL)` obeys
`k̇ = B^M f(k) − (n + g)k − Z/X − Δ/X` at every `t ≥ 0`. -/
theorem krx_detrended_resource {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => P.K t / (krx_X E t * krx_L E t))
      (E.BM * E.f (P.K t / (krx_X E t * krx_L E t)) -
        (E.n + E.g) * (P.K t / (krx_X E t * krx_L E t)) - krx_Z E P t / krx_X E t -
        krx_Δ E / krx_X E t) t := by
  obtain ⟨e1, e2, e3, -, -, -, -, -, -, -⟩ := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h t ht
  have hX := krx_X_pos hE t
  have hL := krx_L_pos hE t
  have hm := h.manufacturing t ht
  rw [e2] at hm
  have ha := h.agriculture t ht
  rw [e1] at ha
  have hs := h.services t ht
  rw [e3] at hs
  have hlab := h.labour t ht
  have hd := hm.div ((krx_X_hasDerivAt E t).mul (krx_L_hasDerivAt E t)) (mul_pos hX hL).ne'
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply]
  set κ := P.K t / (krx_X E t * krx_L E t) with hκ
  have hK : P.K t = κ * (krx_X E t * krx_L E t) := by rw [hκ]; field_simp
  rw [hK]
  have hBA := hE.BA_pos
  have hBS := hE.BS_pos
  have hcA : P.cA t = E.BA * (krx_X E t * P.LA t) * E.f κ / krx_L E t := by
    rw [← ha]; field_simp
  have hcS : P.cS t = E.BS * (krx_X E t * P.LS t) * E.f κ / krx_L E t := by
    rw [← hs]; field_simp
  have hLM : P.LM t = krx_L E t - P.LA t - P.LS t := by linarith
  simp only [krx_Z, stoneGeary_supernumerary, krx_Δ, krx_pA, krx_pS]
  rw [hcA, hcS, hLM]
  field_simp
  ring

/-- Every equilibrium is a trajectory of the detrended system, with `F = B^M f`, `m = n + g`,
`r = ρ + εg`, whenever its forcing term `Δ/X(t)` is written `a e^{−g't}` with `g' ≥ 0`
(`a = Δ/X(0)`, `g' = g` if `g ≥ 0`; `a = 0` under (20.21)). -/
theorem krx_trajectory_of_equilibrium {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P)
    {a g' : ℝ} (hg' : 0 ≤ g') (hδ : ∀ t, krx_Δ E / krx_X E t = a * Real.exp (-g' * t)) :
    krx_Trajectory (fun x => E.BM * E.f x) (fun x => E.BM * deriv E.f x) (E.n + E.g)
      (E.ρ + krx_ε E * E.g) (krx_ε E) a g' (fun t => P.K t / (krx_X E t * krx_L E t))
      (fun t => krx_Z E P t / krx_X E t) := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hBM := hE.BM_pos
  have hX := krx_X_pos hE
  have hanti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  obtain ⟨hw1, hw2⟩ := krx_wage_strictMono hconc hdiff
  obtain ⟨μ, hμ, hμd, -, -⟩ := krx_equilibrium_necessity hE hconc hdiff hfpos hf0 h
  refine ⟨hE.ε_pos, hg', fun x hx => (hdiff x hx).hasDerivAt.const_mul _,
    fun x hx => mul_pos hBM (hfpos x hx),
    fun x hx y hy hxy => mul_lt_mul_of_pos_left (hanti hx hy hxy) hBM,
    continuousOn_const.mul (krx_deriv_continuousOn hconc hdiff), fun x hx => ?_,
    fun x hx y hy hxy => ?_, fun t ht => (hF t ht).2.2.2.2.2.1,
    fun t ht => div_pos (hF t ht).2.2.2.2.2.2.1 (hX t), fun t ht => ?_, fun t ht => ?_⟩
  · have := mul_pos hBM (hf0.trans_lt (hw2 x hx))
    linarith
  · have := mul_lt_mul_of_pos_left (hw1 hx hy hxy) hBM
    simp only at this ⊢
    linarith
  · refine (krx_detrended_resource hE hconc hdiff hfpos hf0 h ht).congr_deriv ?_
    rw [hδ t]
  · have h1 := (equation_20_18 (ηA := E.ηA) (ηM := E.ηM) (ηS := E.ηS)
      (stoneGeary_scale_pos (θ := E.θ) hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
        (krx_pS_pos hE)) hE.ε_pos.ne' (fun s hs => (hF s hs).2.2.2.2.2.2.1) hμ hμd ht).1
    have hrk : P.r t = E.BM * deriv E.f (P.K t / (krx_X E t * krx_L E t)) := by
      rw [h.rM t ht.le, (hF t ht.le).2.1]
    refine (h1.div (krx_X_hasDerivAt E t) (hX t).ne').congr_deriv ?_
    rw [hrk]
    have := hX t
    have : 0 < stoneGeary_elasticity E.θ E.ηA E.ηM E.ηS := hE.ε_pos
    simp only [krx_ε]
    field_simp
    ring

/-- The discounted stock of an equilibrium: there is `e > 0` with `ė = e(n + g − B^M f'(k))`,
`e = A e^{−(ρ + εg − n − g)t}(Z/X)^{−ε}` with `A > 0`, and `e·k` is the household's
transversality expression; its lim inf is `0`. -/
theorem krx_discounted_stock {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    ∃ A > 0, ∃ e μ : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < e t) ∧
      (∀ t, 0 < t → HasDerivAt e (e t * (E.n + E.g -
        E.BM * deriv E.f (P.K t / (krx_X E t * krx_L E t)))) t) ∧
      (∀ t, 0 ≤ t → e t = A * Real.exp (-(E.ρ + krx_ε E * E.g - (E.n + E.g)) * t) *
        (krx_Z E P t / krx_X E t) ^ (-krx_ε E)) ∧
      (∀ t, 0 ≤ t → μ t = krx_scale E * krx_Z E P t ^ (-krx_ε E)) ∧
      (∀ t, 0 ≤ t → HasDerivAt μ (-(P.r t - E.ρ) * μ t) t) ∧
      (∀ t, e t * (P.K t / (krx_X E t * krx_L E t)) =
        Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t)) ∧
      ∀ η > 0, ∃ᶠ t in atTop, e t * (P.K t / (krx_X E t * krx_L E t)) < η := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hX := krx_X_pos hE
  have hL := krx_L_pos hE
  obtain ⟨μ, hμ, hμd, hlim, -⟩ := krx_equilibrium_necessity hE hconc hdiff hfpos hf0 h
  have hscale : 0 < krx_scale E := stoneGeary_scale_pos hE.ηA_pos hE.ηM_pos hE.ηS_pos
    (krx_pA_pos hE) (krx_pS_pos hE)
  have hZ : ∀ t, 0 ≤ t → 0 < krx_Z E P t := fun t ht => (hF t ht).2.2.2.2.2.2.1
  have hek : ∀ t, Real.exp (-(E.ρ - E.n) * t) * μ t * krx_X E t *
      (P.K t / (krx_X E t * krx_L E t)) =
      Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t) := fun t => by
    have := hX t
    have := hL t
    field_simp
  refine ⟨krx_scale E * E.X0 ^ (1 - krx_ε E),
    mul_pos hscale (Real.rpow_pos_of_pos hE.X0_pos _),
    fun t => Real.exp (-(E.ρ - E.n) * t) * μ t * krx_X E t, μ, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, hμ, hμd, hek, fun η hη => ?_⟩
  · have : 0 < μ t := by
      rw [hμ t ht]; exact mul_pos hscale (Real.rpow_pos_of_pos (hZ t ht) _)
    exact mul_pos (mul_pos (Real.exp_pos _) this) (hX t)
  · have he : HasDerivAt (fun t => Real.exp (-(E.ρ - E.n) * t))
        (Real.exp (-(E.ρ - E.n) * t) * (-(E.ρ - E.n))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(E.ρ - E.n))).exp
    refine ((he.mul (hμd t ht.le)).mul (krx_X_hasDerivAt E t)).congr_deriv ?_
    rw [h.rM t ht.le, (hF t ht.le).2.1]
    simp only [Pi.mul_apply]
    ring
  · have hXr : krx_X E t ^ (1 - krx_ε E) =
        E.X0 ^ (1 - krx_ε E) * Real.exp ((1 - krx_ε E) * E.g * t) := by
      rw [krx_X, Real.mul_rpow hE.X0_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have hXs : krx_X E t ^ (1 - krx_ε E) = krx_X E t * krx_X E t ^ (-krx_ε E) := by
      rw [sub_eq_add_neg, Real.rpow_add (hX t), Real.rpow_one]
    have hZz : krx_Z E P t ^ (-krx_ε E) =
        (krx_Z E P t / krx_X E t) ^ (-krx_ε E) * krx_X E t ^ (-krx_ε E) := by
      rw [← Real.mul_rpow (div_pos (hZ t ht) (hX t)).le (hX t).le,
        div_mul_cancel₀ _ (hX t).ne']
    have hexp : Real.exp (-(E.ρ + krx_ε E * E.g - (E.n + E.g)) * t) =
        Real.exp (-(E.ρ - E.n) * t) * Real.exp ((1 - krx_ε E) * E.g * t) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only
    rw [hμ t ht, hZz, hexp]
    linear_combination (krx_scale E * Real.exp (-(E.ρ - E.n) * t) *
      (krx_Z E P t / krx_X E t) ^ (-krx_ε E)) * (hXr - hXs)
  · refine (hlim η hη).mono fun t ht => ?_
    rw [hek t]
    exact ht

/-- The forcing term `Δ/X(t)` in the form used by `krx_Trajectory`. -/
theorem krx_forcing_form {E : krx_Economy} (hE : krx_Admissible E)
    (hg : 0 ≤ E.g ∨ krx_Δ E = 0) : ∃ a g', 0 ≤ g' ∧ (0 < E.g ∨ krx_Δ E = 0 → a = 0 ∨ 0 < g') ∧
      ∀ t, krx_Δ E / krx_X E t = a * Real.exp (-g' * t) := by
  by_cases hΔ : krx_Δ E = 0
  · exact ⟨0, 0, le_rfl, fun _ => Or.inl rfl, fun t => by simp [hΔ]⟩
  · have hg0 : 0 ≤ E.g := hg.resolve_right hΔ
    refine ⟨krx_Δ E / E.X0, E.g, hg0, fun h => Or.inr (h.resolve_right hΔ), fun t => ?_⟩
    have := hE.X0_pos
    rw [krx_X, neg_mul, Real.exp_neg]
    field_simp

/-- **No equilibrium without effective discounting.** Standing assumptions on `f`, `g ≥ 0` or
(20.21), and a steady state `B^M f'(k*) = ρ + εg`. If `ρ + εg ≤ n + g` (that is,
`ρ − n ≤ (1 − ε)g`), the economy has no equilibrium. -/
theorem krx_no_equilibrium {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 ≤ E.g ∨ krx_Δ E = 0)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (hd : E.ρ + krx_ε E * E.g ≤ E.n + E.g) : ¬ ∃ P, krx_Equilibrium E P := by
  rintro ⟨P, h⟩
  obtain ⟨a, g', hg', -, hδ⟩ := krx_forcing_form hE hg
  have htr := krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h hg' hδ
  obtain ⟨A, hA, e, μ, he, hed, hee, -, -, -, hlim⟩ :=
    krx_discounted_stock hE hconc hdiff hfpos hf0 h
  obtain ⟨η, hη, h3⟩ := krx_traj_golden_false htr hA hee hk hks hd
  obtain ⟨t, h4, h5⟩ := ((hlim η hη).and_eventually h3).exists
  linarith

/-- **Every equilibrium satisfies the household's maximum-principle conditions, transversality
included** (Acemoglu §20.1, MS pp. 818–819). Standing assumptions on `f` (strictly concave on
`[0, ∞)`, differentiable with `f' > 0` on `(0, ∞)`, `f(0) ≥ 0`), `g ≥ 0` or (20.21), and a steady
state `k* > 0` with `B^M f'(k*) = ρ + εg` (automatic under the Inada conditions when
`ρ + εg > 0`). Condition (20.21) is not needed when `g ≥ 0`. -/
theorem krx_maxPrinciple_holds {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 ≤ E.g ∨ krx_Δ E = 0)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (h : krx_Equilibrium E P) : krx_MaxPrinciple E P := by
  have hd : E.n + E.g < E.ρ + krx_ε E * E.g := by
    by_contra hcon
    exact krx_no_equilibrium hE hconc hdiff hfpos hf0 hg hk hks (not_lt.mp hcon) ⟨P, h⟩
  obtain ⟨a, g', hg', -, hδ⟩ := krx_forcing_form hE hg
  have htr := krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h hg' hδ
  obtain ⟨A, hA, e, μ, he, hed, hee, hμ, hμd, hek, hlim⟩ :=
    krx_discounted_stock hE hconc hdiff hfpos hf0 h
  exact ⟨μ, hμ, hμd, (krx_traj_tvc htr he hed hk hks hd hlim).congr hek⟩

/-- The household's discounted wealth `exp(−∫_0^t (r − n)) K/L` tends to `0` in every equilibrium
(the strict no-Ponzi condition (8.11)): the convergence hypothesis of
`krx_maxPrinciple_of_equilibrium` always holds. Hypotheses of `krx_maxPrinciple_holds`. -/
theorem krx_discounted_capital_tendsto {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 ≤ E.g ∨ krx_Δ E = 0)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (h : krx_Equilibrium E P) :
    Tendsto (fun t => household_discount E.n P.r t * (P.K t / krx_L E t)) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, hμd, htvc⟩ := krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 hg hk hks h
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hRc := krx_nec_rext_continuous (krx_r_continuousOn hE hconc hdiff hfpos hf0 h)
  have hR : ∀ t, 0 ≤ t → krx_nec_rext P.r t = P.r t := fun t ht => krx_nec_rext_eq ht
  have hμ0 : 0 < μ 0 := by
    rw [hμ 0 le_rfl]
    exact mul_pos (stoneGeary_scale_pos hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
      (krx_pS_pos hE)) (Real.rpow_pos_of_pos (hF 0 le_rfl).2.2.2.2.2.2.1 _)
  have h1 := htvc.const_mul (μ 0)⁻¹
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [(household_costate_formula (n := E.n) hRc (fun s hs => by rw [hR s hs]; exact hμd s hs)
    ht).2, krx_nec_discount_congr hR ht]
  field_simp

/-- **Global convergence of every equilibrium** (Acemoglu, Exercise 20.6 and the discussion of
Proposition 20.4, MS pp. 819–820, 845). With the hypotheses of `krx_maxPrinciple_holds` and
`g > 0` or (20.21): in every equilibrium `K/(XL) → k*`, `Z/X → z* = B^M f(k*) − (n + g)k*`,
`r → ρ + εg` and `c^M/X → (η^M/Ση) z*`. So when (20.21) fails and `g > 0` there is no
constant growth path, but every equilibrium still approaches one asymptotically. -/
theorem krx_equilibrium_tendsto {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 < E.g ∨ krx_Δ E = 0)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (h : krx_Equilibrium E P) :
    Tendsto (fun t => P.K t / (krx_X E t * krx_L E t)) atTop (𝓝 kstar) ∧
      Tendsto (fun t => krx_Z E P t / krx_X E t) atTop (𝓝 (krx_zstar E kstar)) ∧
      Tendsto P.r atTop (𝓝 (E.ρ + krx_ε E * E.g)) ∧
      Tendsto (fun t => P.cM t / krx_X E t) atTop
        (𝓝 (E.ηM / (E.ηA + E.ηM + E.ηS) * krx_zstar E kstar)) := by
  have hg0 : 0 ≤ E.g ∨ krx_Δ E = 0 := hg.imp_left le_of_lt
  have hd : E.n + E.g < E.ρ + krx_ε E * E.g := by
    by_contra hcon
    exact krx_no_equilibrium hE hconc hdiff hfpos hf0 hg0 hk hks (not_lt.mp hcon) ⟨P, h⟩
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  obtain ⟨a, g', hg', hag, hδ⟩ := krx_forcing_form hE hg0
  have htr := krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h hg' hδ
  obtain ⟨A, hA, e, μ, he, hed, hee, hμ, hμd, hek, hlim⟩ :=
    krx_discounted_stock hE hconc hdiff hfpos hf0 h
  have h1 := krx_traj_tendsto htr (hag hg) he hed hk hks hd hlim
  have h2 := krx_traj_z_tendsto htr hk hks (krx_traj_forcing (hag hg)) h1
  rw [sub_zero] at h2
  refine ⟨h1, h2, ?_, ?_⟩
  · have hc : ContinuousAt (deriv E.f) kstar :=
      (krx_deriv_continuousOn hconc hdiff).continuousAt (Ioi_mem_nhds hk)
    have h3 := (hc.tendsto.comp h1).const_mul E.BM
    rw [hks] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [h.rM t ht, (hF t ht).2.1]
    rfl
  · refine (h2.const_mul (E.ηM / (E.ηA + E.ηM + E.ηS))).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(hF t ht).2.2.2.2.2.2.2.2.1, stoneGeary_demandM]
    ring

/-- Two paths agree at every date `t ≥ 0` in all fourteen components. -/
def krx_SamePath (P Q : krx_Path) : Prop :=
  ∀ t, 0 ≤ t → P.K t = Q.K t ∧ P.KA t = Q.KA t ∧ P.KM t = Q.KM t ∧ P.KS t = Q.KS t ∧
    P.LA t = Q.LA t ∧ P.LM t = Q.LM t ∧ P.LS t = Q.LS t ∧ P.cA t = Q.cA t ∧
    P.cM t = Q.cM t ∧ P.cS t = Q.cS t ∧ P.pA t = Q.pA t ∧ P.pS t = Q.pS t ∧
    P.r t = Q.r t ∧ P.w t = Q.w t

/-- An equilibrium is determined by its `k = K/(XL)` and `z = Z/X`. -/
theorem krx_samePath_of_detrended {E : krx_Economy} {P Q : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P)
    (h' : krx_Equilibrium E Q)
    (hk : ∀ t, 0 ≤ t → P.K t / (krx_X E t * krx_L E t) = Q.K t / (krx_X E t * krx_L E t))
    (hz : ∀ t, 0 ≤ t → krx_Z E P t / krx_X E t = krx_Z E Q t / krx_X E t) :
    krx_SamePath P Q := by
  intro t ht
  have hX := krx_X_pos hE t
  have hL := krx_L_pos hE t
  have hXL := mul_pos hX hL
  have hK : P.K t = Q.K t := by
    have := hk t ht; rwa [div_left_inj' hXL.ne'] at this
  have hZ : krx_Z E P t = krx_Z E Q t := by
    have := hz t ht; rwa [div_left_inj' hX.ne'] at this
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, a9, a10⟩ :=
    krx_equilibrium_facts hE hconc hdiff hfpos hf0 h t ht
  obtain ⟨b1, b2, b3, b4, b5, -, -, b8, b9, b10⟩ :=
    krx_equilibrium_facts hE hconc hdiff hfpos hf0 h' t ht
  rw [← hK] at b1 b2 b3
  rw [← hZ] at b8 b9 b10
  set κ := P.K t / (krx_X E t * krx_L E t) with hκ
  have hfκ : 0 < E.f κ := by
    have h1 := (krx_wage_strictMono hconc hdiff).2 κ a6
    have h2 := mul_pos a6 (hfpos κ a6)
    linarith
  have hcA : P.cA t = Q.cA t := by rw [a8, b8]
  have hcM : P.cM t = Q.cM t := by rw [a9, b9]
  have hcS : P.cS t = Q.cS t := by rw [a10, b10]
  have hBA := hE.BA_pos
  have hBS := hE.BS_pos
  have hLA : P.LA t = Q.LA t := by
    have e1 := h.agriculture t ht
    have e2 := h'.agriculture t ht
    rw [a1] at e1
    rw [b1, ← hcA, e1] at e2
    have h1 := mul_right_cancel₀ hfκ.ne' e2
    exact mul_left_cancel₀ hX.ne' (mul_left_cancel₀ hBA.ne' h1)
  have hLS : P.LS t = Q.LS t := by
    have e1 := h.services t ht
    have e2 := h'.services t ht
    rw [a3] at e1
    rw [b3, ← hcS, e1] at e2
    have h1 := mul_right_cancel₀ hfκ.ne' e2
    exact mul_left_cancel₀ hX.ne' (mul_left_cancel₀ hBS.ne' h1)
  have hLM : P.LM t = Q.LM t := by
    have e1 := h.labour t ht
    have e2 := h'.labour t ht
    linarith
  have hKj : ∀ {x y l : ℝ}, 0 < l → x / (krx_X E t * l) = κ → y / (krx_X E t * l) = κ →
      x = y := fun {x y l} hl hx hy => by
    have := hx.trans hy.symm
    rwa [div_left_inj' (mul_pos hX hl).ne'] at this
  refine ⟨hK, hKj (h.LA_pos t ht) a1 (by rw [hLA]; exact b1),
    hKj (h.LM_pos t ht) a2 (by rw [hLM]; exact b2),
    hKj (h.LS_pos t ht) a3 (by rw [hLS]; exact b3), hLA, hLM, hLS, hcA, hcM, hcS,
    by rw [a4, b4], by rw [a5, b5], ?_, ?_⟩
  · rw [h.rM t ht, h'.rM t ht, a2, b2]
  · rw [h.wM t ht, h'.wM t ht, a2, b2]

/-- In an equilibrium satisfying `krx_MaxPrinciple`, `Z/X` is continuous on `[0, ∞)` and the
detrended transversality condition `e^{−(ρ + εg − n − g)t}(Z/X)^{−ε}k → 0` holds. -/
theorem krx_detrended_tvc {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P)
    (hmp : krx_MaxPrinciple E P) :
    ContinuousOn (fun t => krx_Z E P t / krx_X E t) (Ici 0) ∧
      Tendsto (fun t => Real.exp (-(E.ρ + krx_ε E * E.g - (E.n + E.g)) * t) *
        (krx_Z E P t / krx_X E t) ^ (-krx_ε E) * (P.K t / (krx_X E t * krx_L E t))) atTop
        (𝓝 0) := by
  obtain ⟨A, hA, e, μ, he, hed, hee, hμ, hμd, hek, hlim⟩ :=
    krx_discounted_stock hE hconc hdiff hfpos hf0 h
  obtain ⟨μ', hμ', -, htvc⟩ := hmp
  constructor
  · have hc := h.household.1
    have hXc : ContinuousOn (krx_X E) (Ici 0) := fun t _ =>
      (krx_X_hasDerivAt E t).continuousAt.continuousWithinAt
    refine ContinuousOn.div ?_ hXc fun t _ => (krx_X_pos hE t).ne'
    change ContinuousOn (fun t => krx_Z E P t) (Ici 0)
    simp only [krx_Z, stoneGeary_supernumerary]
    exact ((continuousOn_const.mul (hc.cA_cont.sub continuousOn_const)).add hc.cM_cont).add
      (continuousOn_const.mul (hc.cS_cont.add continuousOn_const))
  · have h1 := htvc.const_mul A⁻¹
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hμ' t ht, ← hμ t ht, ← hek t, hee t ht]
    field_simp

/-- **Uniqueness of equilibrium among paths satisfying the maximum principle**, `g ≥ 0` or
(20.21), with no steady-state hypothesis. -/
theorem krx_equilibrium_unique_of_maxPrinciple {E : krx_Economy} {P Q : krx_Path}
    (hE : krx_Admissible E) (hconc : StrictConcaveOn ℝ (Ici 0) E.f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hg : 0 ≤ E.g ∨ krx_Δ E = 0) (h : krx_Equilibrium E P)
    (h' : krx_Equilibrium E Q) (hmp : krx_MaxPrinciple E P) (hmp' : krx_MaxPrinciple E Q) :
    krx_SamePath P Q := by
  obtain ⟨a, g', hg', -, hδ⟩ := krx_forcing_form hE hg
  obtain ⟨c1, l1⟩ := krx_detrended_tvc hE hconc hdiff hfpos hf0 h hmp
  obtain ⟨c2, l2⟩ := krx_detrended_tvc hE hconc hdiff hfpos hf0 h' hmp'
  have huniq := krx_traj_unique (krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h hg' hδ)
    (krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h' hg' hδ) c1 c2
    (by rw [h.init, h'.init]) l1 l2
  exact krx_samePath_of_detrended hE hconc hdiff hfpos hf0 h h' (fun t ht => (huniq t ht).1)
    fun t ht => (huniq t ht).2

/-- **Uniqueness of equilibrium** (Acemoglu, Exercise 20.6, MS p. 845: "the" equilibrium path).
Under the hypotheses of `krx_maxPrinciple_holds`, any two equilibria of the economy coincide at
every `t ≥ 0`, in all quantities and prices. -/
theorem krx_equilibrium_unique {E : krx_Economy} {P Q : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 ≤ E.g ∨ krx_Δ E = 0)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (h : krx_Equilibrium E P) (h' : krx_Equilibrium E Q) : krx_SamePath P Q :=
  krx_equilibrium_unique_of_maxPrinciple hE hconc hdiff hfpos hf0 hg h h'
    (krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 hg hk hks h)
    (krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 hg hk hks h')

/-- A steady state exists under Inada-type conditions: if `ρ + εg` lies strictly between the
limits of `B^M f'` at `∞` and at `0` (here `0` and `∞`), some `k* > 0` has
`B^M f'(k*) = ρ + εg`. -/
theorem krx_steady_exists {E : krx_Economy} (hE : krx_Admissible E)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (h0 : Tendsto (deriv E.f) (𝓝[>] (0 : ℝ)) atTop) (hinf : Tendsto (deriv E.f) atTop (𝓝 0))
    (hr : 0 < E.ρ + krx_ε E * E.g) :
    ∃ kstar, 0 < kstar ∧ E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g := by
  have hBM := hE.BM_pos
  set v := (E.ρ + krx_ε E * E.g) / E.BM with hv
  have hvpos : 0 < v := div_pos hr hBM
  obtain ⟨x, hx, hx0⟩ := ((h0.eventually_ge_atTop v).and self_mem_nhdsWithin).exists
  obtain ⟨y, hy, hy0⟩ := ((hinf.eventually_le_const hvpos).and (eventually_gt_atTop 0)).exists
  have hx0' : (0 : ℝ) < x := hx0
  obtain ⟨c, hc, hcv⟩ := ((convex_Ioi (0 : ℝ)).ordConnected.image_deriv
    fun x hx => hdiff x hx).out ⟨y, hy0, rfl⟩ ⟨x, hx0', rfl⟩ ⟨hy, hx⟩
  exact ⟨c, hc, by rw [hcv, hv]; field_simp⟩

/-- `E.f` inherits the standing assumptions from Cass primitives for `B^M f`. -/
theorem krx_standing_of_cass {E : krx_Economy} (hE : krx_Admissible E) {U : ℝ → ℝ} {d m : ℝ}
    (P : CassPrimitives (fun k => E.BM * E.f k) U d m) :
    StrictConcaveOn ℝ (Ici 0) E.f ∧ (∀ k, 0 < k → DifferentiableAt ℝ E.f k) ∧
      (∀ k, 0 < k → 0 < deriv E.f k) ∧ 0 ≤ E.f 0 := by
  have hBM := hE.BM_pos
  have hfe : E.f = fun x => E.BM⁻¹ * (E.BM * E.f x) := by
    funext x; field_simp
  have hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k := fun k hk => by
    rw [hfe]; exact (P.f_diff k hk).const_mul _
  refine ⟨⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩, hdiff, fun k hk => ?_, ?_⟩
  · have h1 := P.f_conc.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    refine lt_of_mul_lt_mul_left ?_ hBM.le
    linarith
  · have h1 := P.f_prime_pos k hk
    rw [deriv_const_mul_field] at h1
    exact pos_of_mul_pos_right h1 hBM.le
  · have h1 : E.BM * E.f 0 = 0 := P.f_zero
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hBM.ne'
    · exact h2.ge

/-- Acemoglu, Exercise 20.6, MS p. 845, **completed** (hypotheses of `exercise_20_6`: (20.21) and
Cass primitives for `B^M f`). There is a detrended path `(k, c)` from `k(0) = K(0)/(X(0)L(0))`,
converging monotonically to `k*`, such that **every** equilibrium of the economy has
`K/(XL) = k` and `Z/X = c` at all dates and satisfies the maximum principle; and when services
demand and manufacturing employment are positive along `(k, c)`, the induced path is an
equilibrium and every equilibrium coincides with it. -/
theorem exercise_20_6_unconditional {E : krx_Economy} (hE : krx_Admissible E)
    (hΔ : krx_Δ E = 0)
    (P : CassPrimitives (fun k => E.BM * E.f k) (crraUtility (krx_ε E))
      (E.ρ - E.n - (1 - krx_ε E) * E.g) (E.n + E.g + 0))
    (hk0 : 0 < E.K0 / (E.X0 * E.L0)) :
    ∃ k c : ℝ → ℝ, k 0 = E.K0 / (E.X0 * E.L0) ∧ (∀ t, 0 ≤ t → 0 < k t ∧ 0 < c t) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      (E.K0 / (E.X0 * E.L0) < cassSteady P → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (cassSteady P < E.K0 / (E.X0 * E.L0) → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) ∧
      (∀ Q, krx_Equilibrium E Q → krx_MaxPrinciple E Q ∧ ∀ t, 0 ≤ t →
        Q.K t / (krx_X E t * krx_L E t) = k t ∧ krx_Z E Q t / krx_X E t = c t) ∧
      ((∀ t, 0 ≤ t →
          E.γS < E.ηS * (c t * krx_X E t) / ((E.ηA + E.ηM + E.ηS) * krx_pS E) ∧
          (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * c t < E.BM * E.f (k t)) →
        krx_Equilibrium E (krx_detrendedPath E k c) ∧
          ∀ Q, krx_Equilibrium E Q → krx_SamePath Q (krx_detrendedPath E k c)) := by
  have hε := hE.ε_pos
  have hBM := hE.BM_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by
    have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos; linarith
  have hε1 : krx_ε E ≠ 1 := by
    have h1 := hE.θ_ne_one
    simp only [krx_ε, stoneGeary_elasticity]
    intro h
    have : (1 - E.θ) * (E.ηA + E.ηM + E.ηS) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 (by linarith)
    · linarith
  obtain ⟨hconc, hdiff, hfpos, hf0⟩ := krx_standing_of_cass hE P
  obtain ⟨k, c, μ, h0, hsol, hkpos, hcd, htvc, hlimk, hlimc, hmono, hanti, -, -⟩ :=
    proposition_8_7 (θ := krx_ε E) (δ := 0) hε hε1 P hk0
  obtain ⟨hcpos, hcc, hkd, hμ, hμd⟩ := hsol
  have hderiv : deriv (fun k => E.BM * E.f k) = fun x => E.BM * deriv E.f x :=
    deriv_const_mul_field' _
  have hkd' : ∀ t, 0 ≤ t → HasDerivAt k (E.BM * E.f (k t) - (E.n + E.g) * k t - c t) t :=
    fun t ht => (hkd t ht).congr_deriv (by ring)
  have hks := cassSteady_spec P
  rw [hderiv] at hks
  have hks2 : E.BM * deriv E.f (cassSteady P) = E.ρ + krx_ε E * E.g := by
    have := hks.2
    simp only at this
    rw [this]; ring
  have hganti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  obtain ⟨hw1, hw2⟩ := krx_wage_strictMono hconc hdiff
  have htr : krx_Trajectory (fun x => E.BM * E.f x) (fun x => E.BM * deriv E.f x) (E.n + E.g)
      (E.ρ + krx_ε E * E.g) (krx_ε E) 0 0 k c := by
    refine ⟨hε, le_rfl, fun x hx => (hdiff x hx).hasDerivAt.const_mul _,
      fun x hx => mul_pos hBM (hfpos x hx),
      fun x hx y hy hxy => mul_lt_mul_of_pos_left (hganti hx hy hxy) hBM,
      continuousOn_const.mul (krx_deriv_continuousOn hconc hdiff), fun x hx => ?_,
      fun x hx y hy hxy => ?_, hkpos, hcpos, fun t ht => (hkd' t ht).congr_deriv (by ring),
      fun t ht => (hcd t ht).congr_deriv (by rw [hderiv]; ring)⟩
    · have := mul_pos hBM (hf0.trans_lt (hw2 x hx))
      linarith
    · have := mul_lt_mul_of_pos_left (hw1 hx hy hxy) hBM
      simp only at this ⊢
      linarith
  have htvc2 : Tendsto (fun t => Real.exp (-(E.ρ + krx_ε E * E.g - (E.n + E.g)) * t) *
      c t ^ (-krx_ε E) * k t) atTop (𝓝 0) := by
    refine htvc.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [(continuousHamiltonian_crra_derivs hε1 (hcpos T hT)).1.deriv]
    congr 3
    ring
  have hall : ∀ Q, krx_Equilibrium E Q → krx_MaxPrinciple E Q ∧ ∀ t, 0 ≤ t →
      Q.K t / (krx_X E t * krx_L E t) = k t ∧ krx_Z E Q t / krx_X E t = c t := fun Q hQ => by
    have hmp := krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 (Or.inr hΔ) hks.1 hks2 hQ
    refine ⟨hmp, ?_⟩
    obtain ⟨c1, l1⟩ := krx_detrended_tvc hE hconc hdiff hfpos hf0 hQ hmp
    refine krx_traj_unique (krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 hQ le_rfl
      fun t => by rw [hΔ]; simp) htr c1 hcc ?_ l1 htvc2
    rw [h0, hQ.init]
    simp [krx_X, krx_L]
  refine ⟨k, c, h0, fun t ht => ⟨hkpos t ht, hcpos t ht⟩, hlimk, hlimc, hmono, hanti, hall,
    fun hcond => ?_⟩
  have hfk : ∀ t, 0 ≤ t → 0 < E.f (k t) := fun t ht => by
    have h1 := hw2 (k t) (hkpos t ht)
    have h2 := mul_pos (hkpos t ht) (hfpos (k t) (hkpos t ht))
    linarith
  obtain ⟨heq, -, hkeq⟩ := krx_equilibrium_of_detrended hE (krx_deriv_continuousOn hconc hdiff)
    hkpos hfk (fun t ht => (hkd' t ht).congr_deriv (by rw [hΔ, zero_div, sub_zero])) hcpos hcc
    (fun t ht => by
      rw [hμ t ht, (continuousHamiltonian_crra_derivs hε1 (hcpos t ht)).1.deriv])
    (fun t ht => (hμd t ht).congr_deriv (by rw [hderiv]; ring))
    ((htvc.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [hμ T hT]))) (by rw [h0]; field_simp [hE.X0_pos.ne', hE.L0_pos.ne'])
    (fun t ht => (hcond t ht).1) (fun t ht => by rw [hΔ, zero_div, add_zero]; exact (hcond t ht).2)
  refine ⟨heq, fun Q hQ => krx_samePath_of_detrended hE hconc hdiff hfpos hf0 hQ heq
    (fun t ht => by rw [hkeq t ht]; exact ((hall Q hQ).2 t ht).1) fun t ht => ?_⟩
  rw [((hall Q hQ).2 t ht).2, ((hall _ heq).2 t ht).2]

/-- Instance with (20.21) **failing** (economy 3: `g = 0`, `Δ = 1/20 ≠ 0`): the hypotheses of
`krx_maxPrinciple_holds` and `krx_equilibrium_unique` hold, the economy has an equilibrium, and
every equilibrium satisfies the maximum principle and is the stationary one. -/
theorem krx_example3_unique :
    krx_Δ krx_example3 ≠ 0 ∧
      krx_Equilibrium krx_example3
        (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)) ∧
      ∀ Q, krx_Equilibrium krx_example3 Q → krx_MaxPrinciple krx_example3 Q ∧
        krx_SamePath Q (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)) := by
  obtain ⟨hc, hd, -, hfp, h0, -⟩ := krx_sqrt_facts
  have hE := krx_example3_admissible
  have hg : 0 ≤ krx_example3.g ∨ krx_Δ krx_example3 = 0 := Or.inl le_rfl
  have hks : krx_example3.BM * deriv krx_example3.f 1 =
      krx_example3.ρ + krx_ε krx_example3 * krx_example3.g := by
    simp only [krx_example3]
    rw [krx_sqrt_deriv_one]
    norm_num
  refine ⟨by norm_num [krx_Δ, krx_pA, krx_pS, krx_example3], krx_example3_equilibrium.1,
    fun Q hQ => ⟨krx_maxPrinciple_holds hE hc hd hfp h0 hg one_pos hks hQ,
      krx_equilibrium_unique hE hc hd hfp h0 hg one_pos hks hQ krx_example3_equilibrium.1⟩⟩

/-- Instance with `g > 0` (economy 4: `g = 1/8`, `γ^A = γ^S = 0`, `k(0) = 1/2 < k* = 1`): there is
an equilibrium, any two equilibria coincide, and in every equilibrium `K/(XL) → 1`. -/
theorem krx_example4_unique :
    (∃ P, krx_Equilibrium krx_example4 P) ∧
      (∀ P Q, krx_Equilibrium krx_example4 P → krx_Equilibrium krx_example4 Q →
        krx_SamePath P Q) ∧
      ∀ P, krx_Equilibrium krx_example4 P → krx_MaxPrinciple krx_example4 P ∧
        Tendsto (fun t => P.K t / (krx_X krx_example4 t * krx_L krx_example4 t)) atTop (𝓝 1) := by
  obtain ⟨hc, hd, -, hfp, h0, -⟩ := krx_sqrt_facts
  have hE : krx_Admissible krx_example4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [krx_example4, stoneGeary_elasticity]
  have hf : krx_example4.f = Real.sqrt := by
    funext x; simp only [krx_example4]; rw [Real.sqrt_eq_rpow]
  rw [← hf] at hc hd hfp h0
  have hg : 0 < krx_example4.g := by norm_num [krx_example4]
  have hks : krx_example4.BM * deriv krx_example4.f 1 =
      krx_example4.ρ + krx_ε krx_example4 * krx_example4.g := by
    rw [hf, krx_sqrt_deriv_one]
    norm_num [krx_example4, krx_ε, stoneGeary_elasticity]
  obtain ⟨k, c, -, -, heq, -⟩ := exercise_20_6_instance
  exact ⟨⟨_, heq⟩, fun P Q hP hQ =>
    krx_equilibrium_unique hE hc hd hfp h0 (Or.inl hg.le) one_pos hks hP hQ,
    fun P hP => ⟨krx_maxPrinciple_holds hE hc hd hfp h0 (Or.inl hg.le) one_pos hks hP,
      (krx_equilibrium_tendsto hE hc hd hfp h0 (Or.inl hg) one_pos hks hP).1⟩⟩

end KRXTransversality

end Acemoglu.StructuralChange
