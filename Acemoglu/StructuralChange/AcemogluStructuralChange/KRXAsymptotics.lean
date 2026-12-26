/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXTransversality

/-!
# Kongsamut–Rebelo–Xie: the asymptotic growth path without (20.21) (Exercise 20.9)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.9, MS p. 845. With `g > 0`, every
equilibrium approaches the constant-growth ratios whether or not (20.21) holds: the subsistence
terms `γ^A, γ^S` vanish relative to technology `X(t)`.

* `krx_asymptotic_sectors`: limits of sectoral consumption per effective worker and of the
  sectoral employment shares, for any `f` with a steady state.
* `exercise_20_9`: the Cobb–Douglas case, with `k* = (αB^M/(ρ + εg))^{1/(1−α)}`.

These are statements about every equilibrium; for existence of an equilibrium with `g > 0` when
(20.21) fails see `KRXForcedExistence`.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology

section KRXAsymptotics

/-- Sectoral limits (`g > 0`, (20.21) not assumed; hypotheses of `krx_equilibrium_tendsto`). In
every equilibrium, with `z* = B^M f(k*) − (n + g)k*` and `s* = z*/(B^M f(k*))`:
`c^A/X → η^A z*/(Ση p^A)`, `c^S/X → η^S z*/(Ση p^S)`, and the employment shares
`L^A/L → (η^A/Ση)s*`, `L^S/L → (η^S/Ση)s*`, `L^M/L → 1 − ((η^A + η^S)/Ση)s*`. -/
theorem krx_asymptotic_sectors {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 < E.g)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (h : krx_Equilibrium E P) :
    Tendsto (fun t => P.cA t / krx_X E t) atTop
        (𝓝 (E.ηA * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pA E))) ∧
      Tendsto (fun t => P.cS t / krx_X E t) atTop
        (𝓝 (E.ηS * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pS E))) ∧
      Tendsto (fun t => P.LA t / krx_L E t) atTop
        (𝓝 (E.ηA / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) ∧
      Tendsto (fun t => P.LS t / krx_L E t) atTop
        (𝓝 (E.ηS / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) ∧
      Tendsto (fun t => P.LM t / krx_L E t) atTop
        (𝓝 (1 - (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) *
          (krx_zstar E kstar / (E.BM * E.f kstar)))) := by
  obtain ⟨hkl, hzl, -, -⟩ :=
    krx_equilibrium_tendsto hE hconc hdiff hfpos hf0 (Or.inl hg) hk hks h
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hs : 0 < E.ηA + E.ηM + E.ηS := by
    have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos; linarith
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hBA := hE.BA_pos
  have hBM := hE.BM_pos
  have hBS := hE.BS_pos
  have hfp : ∀ x, 0 < x → 0 < E.f x := fun x hx => by
    have h1 := (krx_wage_strictMono hconc hdiff).2 x hx
    have h2 := mul_pos hx (hfpos x hx)
    linarith
  have hfs := hfp kstar hk
  have hinv : ∀ γ : ℝ, Tendsto (fun t => γ / krx_X E t) atTop (𝓝 0) := fun γ => by
    refine (krx_traj_forcing (a := γ / E.X0) (Or.inr hg)).congr fun t => ?_
    have := hE.X0_pos
    rw [krx_X, neg_mul, Real.exp_neg]
    field_simp
  have hfl : Tendsto (fun t => E.f (P.K t / (krx_X E t * krx_L E t))) atTop (𝓝 (E.f kstar)) :=
    (hdiff kstar hk).continuousAt.tendsto.comp hkl
  have hcA : Tendsto (fun t => P.cA t / krx_X E t) atTop
      (𝓝 (E.ηA * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pA E))) := by
    have h1 := (hinv E.γA).add (hzl.const_mul (E.ηA / ((E.ηA + E.ηM + E.ηS) * krx_pA E)))
    rw [zero_add, div_mul_eq_mul_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(hF t ht).2.2.2.2.2.2.2.1, stoneGeary_demandA]
    ring
  have hcS : Tendsto (fun t => P.cS t / krx_X E t) atTop
      (𝓝 (E.ηS * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pS E))) := by
    have h1 := (hzl.const_mul (E.ηS / ((E.ηA + E.ηM + E.ηS) * krx_pS E))).sub (hinv E.γS)
    rw [sub_zero, div_mul_eq_mul_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(hF t ht).2.2.2.2.2.2.2.2.2, stoneGeary_demandS]
    ring
  have hLA : Tendsto (fun t => P.LA t / krx_L E t) atTop
      (𝓝 (E.ηA / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) := by
    have h1 := hcA.div (hfl.const_mul E.BA) (mul_pos hBA hfs).ne'
    have e : E.ηA * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pA E) / (E.BA * E.f kstar) =
        E.ηA / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)) := by
      rw [krx_pA]; field_simp
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h2 := h.agriculture t ht
    rw [(hF t ht).1] at h2
    have h3 := hfp _ (hF t ht).2.2.2.2.2.1
    have h4 := krx_X_pos hE t
    have h5 := krx_L_pos hE t
    simp only [Pi.div_apply]
    rw [div_div, div_eq_div_iff (by positivity) h5.ne', h2]
    ring
  have hLS : Tendsto (fun t => P.LS t / krx_L E t) atTop
      (𝓝 (E.ηS / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) := by
    have h1 := hcS.div (hfl.const_mul E.BS) (mul_pos hBS hfs).ne'
    have e : E.ηS * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pS E) / (E.BS * E.f kstar) =
        E.ηS / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)) := by
      rw [krx_pS]; field_simp
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h2 := h.services t ht
    rw [(hF t ht).2.2.1] at h2
    have h3 := hfp _ (hF t ht).2.2.2.2.2.1
    have h4 := krx_X_pos hE t
    have h5 := krx_L_pos hE t
    simp only [Pi.div_apply]
    rw [div_div, div_eq_div_iff (by positivity) h5.ne', h2]
    ring
  refine ⟨hcA, hcS, hLA, hLS, ?_⟩
  have h1 := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℝ))).sub (hLA.add hLS)
  have e : (1 : ℝ) - (E.ηA / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)) +
      E.ηS / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar))) =
      1 - (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)) := by
    ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h2 := h.labour t ht
  have h3 := (krx_L_pos hE t).ne'
  rw [← add_div, eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]
  linarith

/-- Acemoglu, Exercise 20.9, MS p. 845. Cobb–Douglas `f(k) = k^α`, `g > 0`, `ρ + εg > 0`; (20.21) is
**not** assumed. With `k* = (αB^M/(ρ + εg))^{1/(1−α)}` and `z* = B^M k*^α − (n + g)k*`, every
equilibrium satisfies the maximum principle, any two equilibria coincide, and as `t → ∞`:
`K/(XL) → k*`, `r → ρ + εg`, `c^M/X → (η^M/Ση)z*`, and sectoral consumption and employment shares
have the limits of `krx_asymptotic_sectors`. So the economy converges to the constant growth
ratios although (Prop 20.4) no constant growth path exists when (20.21) fails. -/
theorem exercise_20_9 {E : krx_Economy} (hE : krx_Admissible E) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hf : E.f = fun k => k ^ α) (hg : 0 < E.g)
    (hr : 0 < E.ρ + krx_ε E * E.g) :
    ∃ kstar, kstar = (α * E.BM / (E.ρ + krx_ε E * E.g)) ^ (1 / (1 - α)) ∧ 0 < kstar ∧
      (∀ P Q, krx_Equilibrium E P → krx_Equilibrium E Q → krx_SamePath P Q) ∧
      ∀ P, krx_Equilibrium E P → krx_MaxPrinciple E P ∧
        Tendsto (fun t => P.K t / (krx_X E t * krx_L E t)) atTop (𝓝 kstar) ∧
        Tendsto P.r atTop (𝓝 (E.ρ + krx_ε E * E.g)) ∧
        Tendsto (fun t => P.cM t / krx_X E t) atTop
          (𝓝 (E.ηM / (E.ηA + E.ηM + E.ηS) * krx_zstar E kstar)) ∧
        Tendsto (fun t => P.cA t / krx_X E t) atTop
          (𝓝 (E.ηA * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pA E))) ∧
        Tendsto (fun t => P.cS t / krx_X E t) atTop
          (𝓝 (E.ηS * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pS E))) ∧
        Tendsto (fun t => P.LA t / krx_L E t) atTop
          (𝓝 (E.ηA / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) ∧
        Tendsto (fun t => P.LS t / krx_L E t) atTop
          (𝓝 (E.ηS / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) ∧
        Tendsto (fun t => P.LM t / krx_L E t) atTop
          (𝓝 (1 - (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) *
            (krx_zstar E kstar / (E.BM * E.f kstar)))) := by
  have hBM := hE.BM_pos
  have hd : ∀ k, 0 < k → HasDerivAt E.f (α * k ^ (α - 1)) k := fun k hk => by
    rw [hf]; exact Real.hasDerivAt_rpow_const (Or.inl hk.ne')
  have hconc : StrictConcaveOn ℝ (Ici 0) E.f := by
    rw [hf]; exact Real.strictConcaveOn_rpow hα0 hα1
  have hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k := fun k hk => (hd k hk).differentiableAt
  have hfpos : ∀ k, 0 < k → 0 < deriv E.f k := fun k hk => by
    rw [(hd k hk).deriv]; exact mul_pos hα0 (Real.rpow_pos_of_pos hk _)
  have hf0 : 0 ≤ E.f 0 := by rw [hf]; simp [Real.zero_rpow hα0.ne']
  set R := E.ρ + krx_ε E * E.g with hR
  have hq : 0 < α * E.BM / R := by positivity
  have hk : 0 < (α * E.BM / R) ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hq _
  have hks : E.BM * deriv E.f ((α * E.BM / R) ^ (1 / (1 - α))) = R := by
    rw [(hd _ hk).deriv, ← Real.rpow_mul hq.le]
    have h1 : 1 / (1 - α) * (α - 1) = -1 := by
      have : 1 - α ≠ 0 := by linarith
      field_simp
      ring
    rw [h1, Real.rpow_neg_one]
    field_simp
  refine ⟨_, rfl, hk, fun P Q hP hQ =>
    krx_equilibrium_unique hE hconc hdiff hfpos hf0 (Or.inl hg.le) hk hks hP hQ, fun P hP => ?_⟩
  obtain ⟨h1, -, h2, h3⟩ :=
    krx_equilibrium_tendsto hE hconc hdiff hfpos hf0 (Or.inl hg) hk hks hP
  exact ⟨krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 (Or.inl hg.le) hk hks hP, h1, h2, h3,
    krx_asymptotic_sectors hE hconc hdiff hfpos hf0 hg hk hks hP⟩

end KRXAsymptotics

end Acemoglu.StructuralChange
