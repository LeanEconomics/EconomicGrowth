/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXForcedSaddle
import AcemogluStructuralChange.KRXAsymptotics

/-!
# Kongsamut–Rebelo–Xie: existence of equilibrium when (20.21) fails (Exercises 20.4 (2), 20.9)

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 818–820, and Exercises 20.4 (2)
and 20.9, MS p. 845. With `g > 0` and `Δ = p^Aγ^A − p^Sγ^S ≠ 0` the detrended system has the
forcing `Δ/X(t)`. `exercise_20_9` describes every equilibrium; here equilibria are constructed.

* `krx_forced_existence`: the global saddle path of the forced Ramsey system, by shooting.
* `krx_forced_path`: the detrended path of the economy, for any `K(0) > 0` with
  `max(Δ, 0)/X(0) < g min(k(0), k*)` (no restriction when `Δ ≤ 0`); it is an equilibrium whenever
  services demand and manufacturing employment stay positive.
* `krx_subsistence_equilibrium` (`γ^S = 0`, `k(0) ≤ k*`) and `krx_endowment_equilibrium` (`Δ ≤ 0`,
  `k(0) = k*`): existence and uniqueness of equilibrium under conditions on primitives only.
* `krx_subsistence_no_equilibrium`: with `γ^A ≥ B^A X(0) f(k(0))` there is no equilibrium.
* `krx_forcedTechnology_cobbDouglas`: Cobb–Douglas technology meets the technology hypotheses.
* `exercise_20_9_instance`: two concrete economies, `Δ > 0` and `Δ < 0`.

Not covered: `Δ > 0` with `Δ/X(0) ≥ g min(k(0), k*)` when subsistence is still affordable, and
positivity of sectoral quantities from primitives in the remaining cases.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology
open scoped NNReal

section KRXForcedExistence

/-- **Global saddle path of the Ramsey system with a decaying forcing.** Let `F` be differentiable
on `(0, ∞)` with `F' = p > 0` strictly decreasing and Lipschitz on compact subintervals,
`p(k)k ≤ F(k)`, `F(b) − mb → −∞` along some `b → ∞`, `p(k*) = R`, `0 ≤ m < R`, `g, ε > 0`. If
`max(D, 0) < g min(k₀, k*)` then the system `k̇ = F(k) − mk − z − De^{−gt}`, `ż = z(p(k) − R)/ε`
has a solution on `[0, ∞)` with `k(0) = k₀`, `k, z > 0`, converging to `(k*, F(k*) − mk*)`. -/
theorem krx_forced_existence {F p : ℝ → ℝ} {ks m R g ε D k₀ : ℝ}
    (hF : ∀ k, 0 < k → HasDerivAt F (p k) k) (hp : StrictAntiOn p (Ioi 0))
    (hpp : ∀ k, 0 < k → 0 < p k)
    (hpL : ∀ a b, 0 < a → ∃ C : ℝ≥0, LipschitzOnWith C p (Icc a b))
    (hFp : ∀ k, 0 < k → p k * k ≤ F k) (hinf : ∀ M, ∃ b, M < b ∧ F b - m * b < -M)
    (hks : 0 < ks) (hR : p ks = R) (hm : 0 ≤ m) (hmR : m < R) (hg : 0 < g) (hε : 0 < ε)
    (hk₀ : 0 < k₀) (hD : max D 0 < g * min k₀ ks) :
    ∃ k z : ℝ → ℝ, k 0 = k₀ ∧ (∀ t, 0 ≤ t → 0 < k t ∧ 0 < z t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (F (k t) - m * k t - z t - D * Real.exp (-g * t)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt z (z t * ((p (k t) - R) / ε)) t) ∧
      Tendsto k atTop (𝓝 ks) ∧ Tendsto z atTop (𝓝 (F ks - m * ks)) ∧
      (∀ t, 0 ≤ t → min k₀ ks - max D 0 / g ≤ k t) ∧
      (∀ t, 0 ≤ t → k t ≤ ks → z t ≤ F (k t) - m * k t + max (-D) 0 * Real.exp (-g * t)) ∧
      (∀ t, 0 ≤ t → ks ≤ k t → F ks - m * ks - max D 0 * Real.exp (-g * t) ≤ z t) ∧
      (0 ≤ D → ∀ s t, 0 ≤ s → s ≤ t → k s ≤ ks → k t ≤ ks) ∧
      (D ≤ 0 → ∀ s t, 0 ≤ s → s ≤ t → ks ≤ k s → ks ≤ k t) := by
  set Dp := max D 0 with hDp
  set Dn := max (-D) 0 with hDn
  have hDD : Dp - Dn = D := by
    rcases le_total 0 D with h | h
    · rw [hDp, hDn, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [hDp, hDn, max_eq_right h, max_eq_left (by linarith)]; ring
  have hDp0 : 0 ≤ Dp := le_max_right _ _
  have hDn0 : 0 ≤ Dn := le_max_right _ _
  set μ := min k₀ ks with hμ
  have hμ1 : μ ≤ k₀ := min_le_left _ _
  have hμ2 : μ ≤ ks := min_le_right _ _
  have hDg : Dp / g < μ := by rw [div_lt_iff₀ hg]; linarith
  set a := (μ - Dp / g) / 2 with ha
  have ha0 : 0 < a := by linarith
  have hDg0 : 0 ≤ Dp / g := by positivity
  have haks : a < ks := by linarith
  have hψa : 0 < F a - m * a := by
    have h1 := hFp a ha0
    have h2 : R < p a := hR ▸ hp ha0 hks haks
    nlinarith
  have hcs : 0 < F ks - m * ks := by
    have h1 := hFp ks hks
    rw [hR] at h1
    nlinarith
  -- the upper bound for capital
  obtain ⟨b, hb1, hb2⟩ := hinf (k₀ + ks + Dn)
  have hbk : k₀ < b := by linarith
  have hbs : ks < b := by linarith
  have hb0 : 0 < b := by linarith
  have hab : a < b := haks.trans hbs
  have hpb : p b ≤ m := by
    by_contra hn
    have := krx_ode_growth_on (w := fun k => F k - m * k) (w' := fun k => p k - m) (C := 0)
      (s := ks) (t := b) (fun u hu _ => ((hF u (hks.trans_le hu)).sub
        ((hasDerivAt_id u).const_mul m)).congr_deriv (by simp)) hbs.le fun u hu hub => by
          have := hp.antitoneOn (hks.trans_le hu : (0 : ℝ) < u) hb0 hub
          linarith [not_le.1 hn]
    linarith
  -- the extension of `F` from `[a, b]` with a Lipschitz derivative
  set cl : ℝ → ℝ := fun y => max a (min b y) with hcl
  have cla : ∀ y, a ≤ cl y := fun y => le_max_left _ _
  have clb : ∀ y, cl y ≤ b := fun y => max_le hab.le (min_le_left _ _)
  have clid : ∀ y, a ≤ y → y ≤ b → cl y = y := fun y h1 h2 => by
    simp only [hcl]; rw [min_eq_right h2, max_eq_right h1]
  have clmono : Monotone cl := fun x y h => max_le_max le_rfl (min_le_min le_rfl h)
  set q : ℝ → ℝ := fun y => p (cl y) with hq
  obtain ⟨Cq, hCq⟩ := hpL a b ha0
  have hqL : LipschitzWith Cq q := by
    have h2 : LipschitzWith 1 cl := (LipschitzWith.id.const_min b).const_max a
    have := hCq.comp (h2.lipschitzOnWith (s := univ)) fun x _ => ⟨cla x, clb x⟩
    rw [lipschitzOnWith_univ, mul_one] at this
    exact this
  have hqid : ∀ y, a ≤ y → y ≤ b → q y = p y := fun y h1 h2 => by simp only [hq, clid y h1 h2]
  set G : ℝ → ℝ := fun y => F a + ∫ u in a..y, q u with hG
  have dG : ∀ y, HasDerivAt G (q y) y := fun y =>
    (hqL.continuous.integral_hasStrictDerivAt a y).hasDerivAt.const_add _
  have hGF : ∀ y, a ≤ y → y ≤ b → G y = F y := fun y h1 h2 => by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := y) (f := F) (f' := q)
      (fun u hu => by
        rw [uIcc_of_le h1] at hu
        rw [hqid u hu.1 (hu.2.trans h2)]
        exact hF u (ha0.trans_le hu.1)) (hqL.continuous.intervalIntegrable _ _)
    simp only [hG]
    rw [this]; ring
  have hanti : Antitone q := fun x y h =>
    hp.antitoneOn (ha0.trans_le (cla x)) (ha0.trans_le (cla y)) (clmono h)
  have hGM : ∀ y, ks ≤ y → G y - m * y ≤ F b := fun y hy => by
    have h1 : G y ≤ F b + p b * (y - b) := by
      rw [← hGF b hab.le le_rfl]
      rcases le_total y b with h | h
      · have := krx_ode_growth (C := p b) dG h fun u _ hu => by
          have := hanti hu
          rwa [hqid b hab.le le_rfl] at this
        linarith
      · have := krx_ode_growth_le (C := p b) dG h fun u hu _ => by
          have := hanti hu
          rwa [hqid b hab.le le_rfl] at this
        linarith
    have h2 : 0 ≤ (m - p b) * y := mul_nonneg (by linarith) (by linarith)
    have h3 := mul_pos (hpp b hb0) hb0
    linarith
  have hFb : 0 < F b := (mul_pos (hpp b hb0) hb0).trans_le (hFp b hb0)
  set H := F b + Dp + Dn + |k₀| + |ks| + 1 with hH
  have hH0 : 0 < H := by positivity
  set Xb := Real.log H + R / ε with hXb
  have hXH : Real.exp (Xb - R / ε) = H := by
    rw [hXb, add_sub_cancel_right, Real.exp_log hH0]
  have hGks : G ks = F ks := hGF ks haks.le hbs.le
  have hR0 : 0 < R := lt_of_le_of_lt hm hmR
  have hdata : krx_ForcedData G q ks m R g ε Dp Dn Xb := by
    refine ⟨dG, hanti, fun y => hpp _ (ha0.trans_le (cla y)), fun y hy => ?_, fun y hy => ?_, ?_,
      hm, hmR, hg, hε, hDp0, hDn0, ?_⟩
    · rw [← hR]
      exact hp (ha0.trans_le (cla y)) hks (max_lt haks ((min_le_right _ _).trans_lt hy))
    · rw [← hR]
      exact hp hks (ha0.trans_le (cla y)) ((lt_min hbs hy).trans_le (le_max_right _ _))
    · rw [hqid ks haks.le hbs.le, hR]
    · have h1 := hGM ks le_rfl
      have h2 : Real.exp (Xb - R / ε) ≤ Real.exp Xb :=
        Real.exp_le_exp.2 (by have : 0 < R / ε := by positivity
                              linarith)
      rw [hXH] at h2
      linarith [abs_nonneg k₀, abs_nonneg ks]
  have hQ : ∀ y, q y ≤ p a := fun y =>
    hp.antitoneOn ha0 (ha0.trans_le (cla y)) (cla y)
  obtain ⟨k, x, e0, hx0, path, hs⟩ := krx_forced_shooting hdata (a₁ := μ - a / 2) (a := a)
    (δ := g * (a / 2)) (k₀ := k₀) hQ hqL hGM (by positivity) (by linarith) (by linarith)
    (by rw [add_div, mul_div_cancel_left₀ _ hg.ne']; linarith)
    (by rw [hGF a le_rfl hab.le]; exact hψa) hXH.ge
  -- lower bound for capital
  have hlow : ∀ t, 0 ≤ t → μ - Dp / g ≤ k t := by
    intro t ht
    by_contra hn
    have hn := not_le.1 hn
    set e := μ - Dp / g - k t with he
    have := krx_forced_k_lower hdata path (a₁ := μ - e / 4) (δ := g * (e / 4)) (T := t)
      (mul_pos hg (by linarith)) (by rw [e0]; linarith) (fun u hu _ hku => by
        refine krx_forced_survivor_le hdata path hs hu ?_
        have h1 : 0 ≤ (Dp + g * (e / 4)) / g * (1 - Real.exp (-g * u)) :=
          mul_nonneg (div_nonneg (add_nonneg hDp0 (mul_nonneg hg.le (by linarith))) hg.le)
            (sub_nonneg.2 (krx_forced_y_one hg hu))
        linarith) ht le_rfl
    rw [add_div, mul_div_cancel_left₀ _ hg.ne'] at this
    have h1 := mul_nonneg (show 0 ≤ Dp / g + e / 4 by linarith) (Real.exp_pos (-g * t)).le
    linarith
  have hka : ∀ t, 0 ≤ t → a ≤ k t := fun t ht => by linarith [hlow t ht]
  have hDc : Dp = 0 ∨ Dn = 0 := by
    rcases le_total 0 D with h | h
    · exact Or.inr (max_eq_right (by linarith))
    · exact Or.inl (max_eq_right h)
  obtain ⟨hkb, hlk, hlz⟩ := krx_forced_converges hdata path hs hqL hDc (by rw [hGks]; exact hcs)
    hx0.le hka (by rw [e0]; exact hbk) hbs (by
      rw [hGF b hab.le le_rfl, hGks]; linarith)
  have hGk : ∀ t, 0 ≤ t → G (k t) = F (k t) := fun t ht => hGF _ (hka t ht) (hkb t ht).le
  refine ⟨k, fun t => Real.exp (x t), e0, fun t ht => ⟨ha0.trans_le (hka t ht), Real.exp_pos _⟩,
    fun t ht => ?_, fun t ht => ?_, hlk, hGks ▸ hlz, hlow, fun t ht hk => ?_, fun t ht hk => ?_,
    fun h s t h0 hst hk => ?_, fun h s t h0 hst hk => ?_⟩
  · have := path.dk t
    rwa [hGk t ht, min_eq_left (krx_forced_x_le hdata path hs hx0.le ht), hDD] at this
  · have := (path.dx t).exp
    rwa [hqid _ (hka t ht) (hkb t ht).le] at this
  · have := krx_forced_survivor_le hdata path hs ht hk
    rwa [hGk t ht] at this
  · have := krx_forced_survivor_ge hdata path hs ht hk
    rwa [hGks] at this
  · exact krx_forced_stay_below hdata path hs (max_eq_right (by linarith)) h0 hst hk
  · exact krx_forced_stay_above hdata path hs (max_eq_right h) h0 hst hk

/-- Without enough productive capacity for subsistence there is no equilibrium: if
`γ^A ≥ B^A X(0) f(k(0))`, `k(0) = K(0)/(X(0)L(0))` (all labour in agriculture produces no more than
subsistence), no equilibrium exists. So some restriction on `γ^A` is needed in
`krx_subsistence_equilibrium`. -/
theorem krx_subsistence_no_equilibrium {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0)
    (hγ : E.BA * E.X0 * E.f (E.K0 / (E.X0 * E.L0)) ≤ E.γA) : ¬ ∃ P, krx_Equilibrium E P := by
  rintro ⟨P, h⟩
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h 0 le_rfl
  have h1 := h.agriculture 0 le_rfl
  rw [hF.1, h.init, show krx_X E 0 = E.X0 by simp [krx_X],
    show krx_L E 0 = E.L0 by simp [krx_L]] at h1
  have h2 := h.labour 0 le_rfl
  rw [show krx_L E 0 = E.L0 by simp [krx_L]] at h2
  have h3 : E.γA < P.cA 0 := by
    rw [hF.2.2.2.2.2.2.2.1]
    exact (stoneGeary_demand_pos (γS := E.γS) hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
      (krx_pS_pos hE) hF.2.2.2.2.2.2.1).1
  have h4 := h.LM_pos 0 le_rfl
  have h5 := h.LS_pos 0 le_rfl
  have h6 := h.LA_pos 0 le_rfl
  have hL := hE.L0_pos
  have hX := hE.X0_pos
  have hBA := hE.BA_pos
  have h7 : 0 < P.cA 0 * E.L0 := mul_pos (lt_of_le_of_lt hE.γA_nonneg h3) hL
  rw [h1] at h7
  have h8 : 0 < E.f (E.K0 / (E.X0 * E.L0)) := pos_of_mul_pos_right h7 (by positivity)
  have h9 : E.BA * (E.X0 * P.LA 0) * E.f (E.K0 / (E.X0 * E.L0)) <
      E.BA * E.X0 * E.f (E.K0 / (E.X0 * E.L0)) * E.L0 := by
    have : 0 < E.BA * E.X0 * E.f (E.K0 / (E.X0 * E.L0)) := by positivity
    nlinarith
  nlinarith

/-- Technology hypotheses for the existence results: `f` strictly concave on `[0, ∞)`, `f' > 0` on
`(0, ∞)` and Lipschitz on compact subintervals, `f(0) ≥ 0`, and `B^M f(b) − (n + g)b` unbounded
below; `g > 0`, `n + g ≥ 0`, `n + g < ρ + εg`; and the steady state `B^M f'(k*) = ρ + εg`. -/
structure krx_ForcedTechnology (E : krx_Economy) (kstar : ℝ) : Prop where
  conc : StrictConcaveOn ℝ (Ici 0) E.f
  diff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k
  fpos : ∀ k, 0 < k → 0 < deriv E.f k
  f0 : 0 ≤ E.f 0
  lip : ∀ a b, 0 < a → ∃ C : ℝ≥0, LipschitzOnWith C (deriv E.f) (Icc a b)
  unbdd : ∀ M, ∃ b, M < b ∧ E.BM * E.f b - (E.n + E.g) * b < -M
  g_pos : 0 < E.g
  ng : 0 ≤ E.n + E.g
  disc : E.n + E.g < E.ρ + krx_ε E * E.g
  kstar_pos : 0 < kstar
  steady : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g

/-- **The detrended path when (20.21) fails** (`g > 0`). If `max(Δ, 0)/X(0) < g min(k(0), k*)` the
detrended system `k̇ = B^M f(k) − (n + g)k − z − Δ/X(t)`, `ż = z(B^M f'(k) − ρ − εg)/ε` has a
positive solution on `[0, ∞)` from `k(0) = K(0)/(X(0)L(0))` converging to `(k*, z*)`, with the
bounds listed; and if services demand and manufacturing employment are positive along it, the
path it induces is a competitive equilibrium satisfying the household's maximum principle. For
`Δ ≤ 0` the condition on `Δ` holds for every `K(0) > 0`. -/
theorem krx_forced_path {E : krx_Economy} (hE : krx_Admissible E) {kstar : ℝ}
    (T : krx_ForcedTechnology E kstar) (hK : 0 < E.K0)
    (hD : max (krx_Δ E / E.X0) 0 < E.g * min (E.K0 / (E.X0 * E.L0)) kstar) :
    ∃ k z : ℝ → ℝ, k 0 = E.K0 / (E.X0 * E.L0) ∧ (∀ t, 0 ≤ t → 0 < k t ∧ 0 < z t) ∧
      (∀ t, 0 ≤ t → HasDerivAt z
        (z t * ((E.BM * deriv E.f (k t) - (E.ρ + krx_ε E * E.g)) / krx_ε E)) t) ∧
      Tendsto k atTop (𝓝 kstar) ∧ Tendsto z atTop (𝓝 (krx_zstar E kstar)) ∧
      (∀ t, 0 ≤ t → min (E.K0 / (E.X0 * E.L0)) kstar - max (krx_Δ E / E.X0) 0 / E.g ≤ k t) ∧
      (∀ t, 0 ≤ t → k t ≤ kstar → z t ≤ E.BM * E.f (k t) - (E.n + E.g) * k t +
        max (-(krx_Δ E / E.X0)) 0 * Real.exp (-E.g * t)) ∧
      (∀ t, 0 ≤ t → kstar ≤ k t →
        krx_zstar E kstar - max (krx_Δ E / E.X0) 0 * Real.exp (-E.g * t) ≤ z t) ∧
      (0 ≤ krx_Δ E → k 0 ≤ kstar → ∀ t, 0 ≤ t → k t ≤ kstar) ∧
      (krx_Δ E ≤ 0 → kstar ≤ k 0 → ∀ t, 0 ≤ t → kstar ≤ k t) ∧
      ((∀ t, 0 ≤ t →
          E.γS < E.ηS * (z t * krx_X E t) / ((E.ηA + E.ηM + E.ηS) * krx_pS E) ∧
          (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * z t + krx_Δ E / krx_X E t <
            E.BM * E.f (k t)) →
        krx_Equilibrium E (krx_detrendedPath E k z) ∧
          krx_MaxPrinciple E (krx_detrendedPath E k z)) := by
  have hBM := hE.BM_pos
  have hX0 := hE.X0_pos
  have hL0 := hE.L0_pos
  have hε : 0 < krx_ε E := hE.ε_pos
  have hdanti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (T.conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => T.diff k hk
  have hW := (krx_wage_strictMono T.conc T.diff).2
  have hfpos : ∀ k, 0 < k → 0 < E.f k := fun k hk => by
    have h1 := hW k hk
    have h2 := mul_pos hk (T.fpos k hk)
    linarith [T.f0]
  have hyX : ∀ t, krx_Δ E / krx_X E t = krx_Δ E / E.X0 * Real.exp (-E.g * t) := fun t => by
    rw [krx_X, neg_mul, Real.exp_neg]
    field_simp
  obtain ⟨k, z, h0, hpos, dk, dz, lk, lz, b1, b2, b3, b4, b5⟩ :=
    krx_forced_existence (F := fun k => E.BM * E.f k) (p := fun k => E.BM * deriv E.f k)
      (ks := kstar) (m := E.n + E.g) (R := E.ρ + krx_ε E * E.g) (g := E.g) (ε := krx_ε E)
      (D := krx_Δ E / E.X0) (k₀ := E.K0 / (E.X0 * E.L0))
      (fun k hk => (T.diff k hk).hasDerivAt.const_mul E.BM)
      (fun x hx y hy hxy => mul_lt_mul_of_pos_left (hdanti hx hy hxy) hBM)
      (fun k hk => mul_pos hBM (T.fpos k hk))
      (fun a b ha => by
        obtain ⟨C, hC⟩ := T.lip a b ha
        exact ⟨_, (lipschitzWith_smul E.BM).comp_lipschitzOnWith hC⟩)
      (fun k hk => by nlinarith [hW k hk, T.f0]) T.unbdd T.kstar_pos T.steady T.ng T.disc
      T.g_pos hε (by positivity) hD
  refine ⟨k, z, h0, hpos, dz, lk, lz, b1, b2, b3,
    fun hΔ hk t ht => b4 (div_nonneg hΔ hX0.le) 0 t le_rfl ht hk,
    fun hΔ hk t ht => b5 (div_nonpos_of_nonpos_of_nonneg hΔ hX0.le) 0 t le_rfl ht hk,
    fun hcond => ?_⟩
  set d := E.ρ - E.n - (1 - krx_ε E) * E.g with hd
  have hd0 : 0 < d := by have := T.disc; rw [hd]; linarith
  have hzs : 0 < krx_zstar E kstar := by
    have h1 := hW kstar T.kstar_pos
    have h2 := T.steady
    have h3 : E.BM * (kstar * deriv E.f kstar) ≤ E.BM * E.f kstar :=
      mul_le_mul_of_nonneg_left (by linarith [T.f0]) hBM.le
    have h4 : (E.n + E.g) * kstar < (E.ρ + krx_ε E * E.g) * kstar :=
      mul_lt_mul_of_pos_right T.disc T.kstar_pos
    change 0 < E.BM * E.f kstar - (E.n + E.g) * kstar
    rw [← h2] at h4
    linarith
  have := krx_equilibrium_of_detrended hE
    (μ := fun t => Real.exp (-d * t) * z t ^ (-krx_ε E)) (k := k) (c := z)
    (fun x hx => by
      obtain ⟨C, hC⟩ := T.lip (x / 2) (2 * x) (half_pos hx)
      exact (hC.continuousOn.continuousAt (Icc_mem_nhds (half_lt_self hx)
        (by linarith [mem_Ioi.1 hx]))).continuousWithinAt)
    (fun t ht => (hpos t ht).1) (fun t ht => hfpos _ (hpos t ht).1)
    (fun t ht => by rw [hyX t]; exact dk t ht) (fun t ht => (hpos t ht).2)
    (fun t ht => (dz t ht).continuousAt.continuousWithinAt) (fun t _ => rfl)
    (fun t ht => by
      have h1 := (dz t ht).rpow_const (p := -krx_ε E) (Or.inl (hpos t ht).2.ne')
      refine ((krx_forced_dy d t).mul h1).congr_deriv ?_
      rw [Real.rpow_sub_one (hpos t ht).2.ne']
      have := (hpos t ht).2.ne'
      field_simp
      rw [hd]
      ring)
    (by
      have h1 : Tendsto (fun t => Real.exp (-d * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith)).2 tendsto_id)
      have h2 := (h1.mul (lz.rpow_const (p := -krx_ε E) (Or.inl hzs.ne'))).mul lk
      simpa using h2)
    (by rw [h0]; field_simp) (fun t ht => (hcond t ht).1) (fun t ht => (hcond t ht).2)
  exact ⟨this.1, this.2.1⟩

/-- **Existence with subsistence food consumption** (Exercise 20.4 (2), MS p. 845, `g > 0`,
`γ^S = 0`, `γ^A ≥ 0`, so `Δ = p^Aγ^A` and (20.21) fails when `γ^A > 0`). Let `k(0) ≤ k*` and
`D = Δ/X(0)` satisfy `D < g k(0)` and `D < (η^M/Ση) B^M f(k(0) − D/g)`. Then an equilibrium exists;
it satisfies the maximum principle and is the only equilibrium. -/
theorem krx_subsistence_equilibrium {E : krx_Economy} (hE : krx_Admissible E) {kstar : ℝ}
    (T : krx_ForcedTechnology E kstar) (hK : 0 < E.K0) (hγS : E.γS = 0)
    (hk : E.K0 / (E.X0 * E.L0) ≤ kstar)
    (hD1 : krx_Δ E / E.X0 < E.g * (E.K0 / (E.X0 * E.L0)))
    (hD2 : krx_Δ E / E.X0 < E.ηM / (E.ηA + E.ηM + E.ηS) *
      (E.BM * E.f (E.K0 / (E.X0 * E.L0) - krx_Δ E / E.X0 / E.g))) :
    ∃ P, krx_Equilibrium E P ∧ krx_MaxPrinciple E P ∧ ∀ Q, krx_Equilibrium E Q →
      krx_SamePath Q P := by
  have hX0 := hE.X0_pos
  have hL0 := hE.L0_pos
  have hBM := hE.BM_pos
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpS := krx_pS_pos hE
  have hg := T.g_pos
  have hΔ : 0 ≤ krx_Δ E := by
    rw [krx_Δ, hγS, mul_zero, sub_zero]
    exact mul_nonneg (krx_pA_pos hE).le hE.γA_nonneg
  have hDn : 0 ≤ krx_Δ E / E.X0 := div_nonneg hΔ hX0.le
  have hk0 : 0 < E.K0 / (E.X0 * E.L0) := by positivity
  obtain ⟨k, z, h0, hpos, -, -, -, b1, b2, -, b4, -, heq⟩ := krx_forced_path hE T hK (by
    rw [max_eq_left hDn, min_eq_left hk]; exact hD1)
  rw [min_eq_left hk, max_eq_left hDn] at b1
  have hbelow := b4 hΔ (by rw [h0]; exact hk)
  have hfmono : StrictMonoOn E.f (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx =>
      (T.diff x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioi] at hx
    exact T.fpos x hx
  have hlow : 0 < E.K0 / (E.X0 * E.L0) - krx_Δ E / E.X0 / E.g := by
    have : krx_Δ E / E.X0 / E.g < E.K0 / (E.X0 * E.L0) := by rw [div_lt_iff₀ hg]; linarith
    linarith
  have hEq := heq fun t ht => by
    have pz := (hpos t ht).2
    have pX := krx_X_pos hE t
    refine ⟨by rw [hγS]; positivity, ?_⟩
    have c1 := b2 t ht (hbelow t ht)
    rw [max_eq_right (by linarith), zero_mul, add_zero] at c1
    have c2 : krx_Δ E / krx_X E t ≤ krx_Δ E / E.X0 := by
      refine div_le_div_of_nonneg_left hΔ hX0 ?_
      rw [krx_X]
      exact le_mul_of_one_le_right hX0.le (Real.one_le_exp (mul_nonneg hg.le ht))
    have c3 := mul_le_mul_of_nonneg_left (hfmono.monotoneOn hlow (hpos t ht).1 (b1 t ht)) hBM.le
    have c4 : 0 ≤ (E.n + E.g) * k t := mul_nonneg T.ng (hpos t ht).1.le
    set s := (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : E.ηM / (E.ηA + E.ηM + E.ηS) = 1 - s := by rw [hs]; field_simp; ring
    have hs2 : 0 ≤ 1 - s := by rw [← hs1]; positivity
    rw [hs1] at hD2
    have c5 := mul_le_mul_of_nonneg_left (show z t ≤ E.BM * E.f (k t) by linarith) hs0
    have c6 := mul_le_mul_of_nonneg_left c3 hs2
    linarith
  exact ⟨_, hEq.1, hEq.2, fun Q hQ => krx_equilibrium_unique hE T.conc T.diff T.fpos T.f0
    (Or.inl hg.le) T.kstar_pos T.steady hQ hEq.1⟩

/-- **Existence with a services endowment** (Exercise 20.4 (2), MS p. 845, `g > 0`, `Δ ≤ 0`): from
`k(0) = k*`, if `γ^S < η^S z* X(0)/(Ση p^S)` and `((η^A + η^S)/Ση)(z* + |Δ|/X(0)) < B^M f(k*)`, an
equilibrium exists; it satisfies the maximum principle and is the only equilibrium. -/
theorem krx_endowment_equilibrium {E : krx_Economy} (hE : krx_Admissible E) {kstar : ℝ}
    (T : krx_ForcedTechnology E kstar) (hΔ : krx_Δ E ≤ 0)
    (hk : E.K0 / (E.X0 * E.L0) = kstar)
    (hS1 : E.γS < E.ηS * (krx_zstar E kstar * E.X0) / ((E.ηA + E.ηM + E.ηS) * krx_pS E))
    (hM1 : (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar - krx_Δ E / E.X0) <
      E.BM * E.f kstar) :
    ∃ P, krx_Equilibrium E P ∧ krx_MaxPrinciple E P ∧ ∀ Q, krx_Equilibrium E Q →
      krx_SamePath Q P := by
  have hX0 := hE.X0_pos
  have hL0 := hE.L0_pos
  have hBM := hE.BM_pos
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpS := krx_pS_pos hE
  have hg := T.g_pos
  have hks := T.kstar_pos
  have hDn : krx_Δ E / E.X0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hΔ hX0.le
  have hK : 0 < E.K0 := by
    have := hk ▸ hks
    rwa [div_pos_iff_of_pos_right (by positivity)] at this
  obtain ⟨k, z, h0, hpos, dz, -, -, -, b2, b3, -, b5, heq⟩ := krx_forced_path hE T hK (by
    rw [max_eq_right hDn, hk, min_self]; positivity)
  rw [hk] at h0
  have habove := b5 hΔ h0.ge
  have hdanti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (T.conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => T.diff k hk
  have hfmono : StrictMonoOn E.f (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx =>
      (T.diff x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioi] at hx
    exact T.fpos x hx
  have hz0 := b2 0 le_rfl h0.le
  rw [h0, max_eq_left (by linarith), mul_zero, Real.exp_zero, mul_one] at hz0
  have hEq := heq fun t ht => by
    have pz := (hpos t ht).2
    have pX := krx_X_pos hE t
    have c1 := b3 t ht (habove t ht)
    rw [max_eq_right hDn, zero_mul, sub_zero] at c1
    have c2 : E.X0 ≤ krx_X E t := by
      rw [krx_X]
      exact le_mul_of_one_le_right hX0.le (Real.one_le_exp (mul_nonneg hg.le ht))
    have c3 : z t ≤ z 0 := by
      have := krx_ode_growth_on (w := fun u => -z u) (C := 0) (fun u hu _ => (dz u hu).neg) ht
        fun u hu _ => by
          have e1 := mul_le_mul_of_nonneg_left
            (hdanti.antitoneOn hks (hpos u hu).1 (habove u hu)) hBM.le
          have e2 : (E.BM * deriv E.f (k u) - (E.ρ + krx_ε E * E.g)) / krx_ε E ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [T.steady]) (le_of_lt hE.ε_pos)
          linarith [mul_nonneg_of_nonpos_of_nonpos e2 (neg_nonpos.2 (hpos u hu).2.le)]
      linarith
    refine ⟨hS1.trans_le ?_, ?_⟩
    · have : krx_zstar E kstar * E.X0 ≤ z t * krx_X E t := mul_le_mul c1 c2 hX0.le pz.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hS.le) (by positivity)
    · have c4 : krx_Δ E / krx_X E t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hΔ pX.le
      have c5 := mul_le_mul_of_nonneg_left (hfmono.monotoneOn hks (hpos t ht).1 (habove t ht))
        hBM.le
      have c6 : (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * z t ≤
          (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar - krx_Δ E / E.X0) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        change z t ≤ E.BM * E.f kstar - (E.n + E.g) * kstar - _
        linarith
      linarith
  exact ⟨_, hEq.1, hEq.2, fun Q hQ => krx_equilibrium_unique hE T.conc T.diff T.fpos T.f0
    (Or.inl hg.le) T.kstar_pos T.steady hQ hEq.1⟩

/-- Cobb–Douglas `f(k) = k^α` meets `krx_ForcedTechnology` when `g > 0`, `0 < n + g < ρ + εg`, with
`k* = (αB^M/(ρ + εg))^{1/(1−α)}`. -/
theorem krx_forcedTechnology_cobbDouglas {E : krx_Economy} (hE : krx_Admissible E) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : E.f = fun k => k ^ α) (hg : 0 < E.g) (hng : 0 < E.n + E.g)
    (hd : E.n + E.g < E.ρ + krx_ε E * E.g) :
    krx_ForcedTechnology E ((α * E.BM / (E.ρ + krx_ε E * E.g)) ^ (1 / (1 - α))) := by
  have hBM := hE.BM_pos
  have hder : ∀ k, 0 < k → HasDerivAt E.f (α * k ^ (α - 1)) k := fun k hk => by
    rw [hf]; exact Real.hasDerivAt_rpow_const (Or.inl hk.ne')
  set R := E.ρ + krx_ε E * E.g with hR
  have hR0 : 0 < R := hng.trans hd
  have hq : 0 < α * E.BM / R := by positivity
  have hk : 0 < (α * E.BM / R) ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hq _
  refine ⟨by rw [hf]; exact Real.strictConcaveOn_rpow hα0 hα1,
    fun k hk => (hder k hk).differentiableAt, fun k hk => by
      rw [(hder k hk).deriv]; exact mul_pos hα0 (Real.rpow_pos_of_pos hk _),
    by rw [hf]; simp [Real.zero_rpow hα0.ne'], fun a b ha => ?_, fun M => ?_, hg, hng.le, hd,
    hk, ?_⟩
  · have h1 : ContDiffOn ℝ 1 (fun k : ℝ => α * k ^ (α - 1)) (Icc a b) := by
      refine contDiffOn_const.mul fun x hx => ?_
      exact (Real.contDiffAt_rpow_const_of_ne (ha.trans_le hx.1).ne').contDiffWithinAt
    obtain ⟨C, hC⟩ := h1.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
    refine ⟨C, fun x hx y hy => ?_⟩
    rw [(hder x (ha.trans_le hx.1)).deriv, (hder y (ha.trans_le hy.1)).deriv]
    exact hC hx hy
  · have h1 : Tendsto (fun b : ℝ => b * ((E.n + E.g) - E.BM * b ^ (-(1 - α)))) atTop atTop := by
      have h2 := ((tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)).const_mul
        E.BM).const_sub (E.n + E.g)
      rw [mul_zero, sub_zero] at h2
      exact tendsto_id.atTop_mul_pos hng h2
    obtain ⟨b, ⟨h2, h3⟩, h4⟩ := ((h1.eventually_gt_atTop M).and
      (eventually_gt_atTop M)).and (eventually_gt_atTop 0) |>.exists
    refine ⟨b, h3, ?_⟩
    have h5 : b * b ^ (-(1 - α)) = b ^ α := by
      rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub_one h4.ne']
      field_simp
    rw [hf]
    have : b * ((E.n + E.g) - E.BM * b ^ (-(1 - α))) = (E.n + E.g) * b - E.BM * b ^ α := by
      rw [← h5]; ring
    beta_reduce
    linarith
  · rw [(hder _ hk).deriv, ← Real.rpow_mul hq.le]
    have h1 : 1 / (1 - α) * (α - 1) = -1 := by
      have : 1 - α ≠ 0 := by linarith
      field_simp
      ring
    rw [h1, Real.rpow_neg_one, ← hR]
    field_simp

/-- Example economy 6: economy 4 with `K(0) = 1` and subsistence consumption `γ^A = 1/16`
(`Δ = 1/16 > 0`, so (20.21) fails; `k* = 1`). -/
noncomputable def krx_example6 : krx_Economy :=
  { krx_example4 with K0 := 1, γA := 1 / 16 }

/-- Example economy 7: economy 4 with `K(0) = 1` and a services endowment `γ^S = 1/16`
(`Δ = −1/16 < 0`, so (20.21) fails; `k* = 1`). -/
noncomputable def krx_example7 : krx_Economy :=
  { krx_example4 with K0 := 1, γS := 1 / 16 }

/-- Non-vacuity of Exercise 20.9 (and Exercise 20.4 (2)) when (20.21) fails, for both signs of `Δ`:
economies 6 and 7 have an equilibrium, unique, in which `K/(XL) → 1`, `r → 1/2` and
`c^M/X → 7/24`, although by Proposition 20.4 neither has a constant growth path. -/
theorem exercise_20_9_instance :
    (0 < krx_Δ krx_example6 ∧ krx_Δ krx_example7 < 0) ∧
      ∀ E, (E = krx_example6 ∨ E = krx_example7) → ∃ P, krx_Equilibrium E P ∧
        (∀ Q, krx_Equilibrium E Q → krx_SamePath Q P) ∧
        Tendsto (fun t => P.K t / (krx_X E t * krx_L E t)) atTop (𝓝 1) ∧
        Tendsto P.r atTop (𝓝 (1 / 2)) ∧
        Tendsto (fun t => P.cM t / krx_X E t) atTop (𝓝 (7 / 24)) := by
  have hE6 : krx_Admissible krx_example6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [krx_example6, krx_example4, stoneGeary_elasticity]
  have hE7 : krx_Admissible krx_example7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [krx_example7, krx_example4, stoneGeary_elasticity]
  have hε6 : krx_ε krx_example6 = 2 := by
    norm_num [krx_ε, krx_example6, krx_example4, stoneGeary_elasticity]
  have hε7 : krx_ε krx_example7 = 2 := by
    norm_num [krx_ε, krx_example7, krx_example4, stoneGeary_elasticity]
  have T6 : krx_ForcedTechnology krx_example6 1 := by
    have := krx_forcedTechnology_cobbDouglas hE6 (α := 1 / 2) (by norm_num) (by norm_num) rfl
      (by norm_num [krx_example6, krx_example4]) (by norm_num [krx_example6, krx_example4])
      (by rw [hε6]; norm_num [krx_example6, krx_example4])
    rw [hε6] at this
    convert this using 1
    norm_num [krx_example6, krx_example4]
  have T7 : krx_ForcedTechnology krx_example7 1 := by
    have := krx_forcedTechnology_cobbDouglas hE7 (α := 1 / 2) (by norm_num) (by norm_num) rfl
      (by norm_num [krx_example7, krx_example4]) (by norm_num [krx_example7, krx_example4])
      (by rw [hε7]; norm_num [krx_example7, krx_example4])
    rw [hε7] at this
    convert this using 1
    norm_num [krx_example7, krx_example4]
  have D6 : krx_Δ krx_example6 = 1 / 16 := by
    norm_num [krx_Δ, krx_pA, krx_pS, krx_example6, krx_example4]
  have D7 : krx_Δ krx_example7 = -(1 / 16) := by
    norm_num [krx_Δ, krx_pA, krx_pS, krx_example7, krx_example4]
  refine ⟨⟨by rw [D6]; norm_num, by rw [D7]; norm_num⟩, ?_⟩
  rintro E (rfl | rfl)
  · obtain ⟨P, hP, -, hu⟩ := krx_subsistence_equilibrium hE6 T6
      (by norm_num [krx_example6]) rfl (by norm_num [krx_example6, krx_example4])
      (by rw [D6]; norm_num [krx_example6, krx_example4]) (by
        rw [D6]
        have h1 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.le_sqrt_of_sq_le (by norm_num)
        have e : krx_example6.K0 / (krx_example6.X0 * krx_example6.L0) -
            1 / 16 / krx_example6.X0 / krx_example6.g = 1 / 2 := by
          norm_num [krx_example6, krx_example4]
        rw [e]
        simp only [krx_example6, krx_example4]
        linarith)
    obtain ⟨l1, -, l2, l3⟩ := krx_equilibrium_tendsto hE6 T6.conc T6.diff T6.fpos T6.f0
      (Or.inl T6.g_pos) one_pos T6.steady hP
    refine ⟨P, hP, hu, l1, ?_, ?_⟩
    · convert l2 using 2; rw [hε6]; norm_num [krx_example6, krx_example4]
    · convert l3 using 2; norm_num [krx_zstar, krx_example6, krx_example4]
  · obtain ⟨P, hP, -, hu⟩ := krx_endowment_equilibrium hE7 T7 (by rw [D7]; norm_num)
      (by norm_num [krx_example7, krx_example4])
      (by norm_num [krx_zstar, krx_pS, krx_example7, krx_example4])
      (by rw [D7]; norm_num [krx_zstar, krx_example7, krx_example4])
    obtain ⟨l1, -, l2, l3⟩ := krx_equilibrium_tendsto hE7 T7.conc T7.diff T7.fpos T7.f0
      (Or.inl T7.g_pos) one_pos T7.steady hP
    refine ⟨P, hP, hu, l1, ?_, ?_⟩
    · convert l2 using 2; rw [hε7]; norm_num [krx_example7, krx_example4]
    · convert l3 using 2; norm_num [krx_zstar, krx_example7, krx_example4]

end KRXForcedExistence

end Acemoglu.StructuralChange
