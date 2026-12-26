/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.FixedEndpointMaxPrinciple
import AcemogluOptimalControl.HalkinNecessity

/-! # Halkin's infinite-horizon maximum principle: corrected Theorem 7.9 in full

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.9 (MS p. 276), corrected with the
abnormal multiplier (Halkin 1974; `InfHorizonMaxPrincipleMult`, correction 15), now with the
maximum condition and from any initial time.

* `theorem_7_9`: for `C¹` data (`variational_C1`) and an optimal pair from `(0, x₀)` with
  continuous control, `InfHorizonMaxPrincipleMult f g fx fy gx gy 0 x̂ ŷ` holds: `λ₀ ≥ 0`,
  `(λ₀, λ(0)) ≠ 0`, the maximum condition over `v ∈ ℝ`, `λ₀ f_y + λ g_y = 0` and
  `λ̇ = −(λ₀ f_x + λ g_x)` for all `t ≥ 0`. Proof: on each `[0, n + 1]` the restricted pair is
  optimal for the fixed-endpoint problem (`halkin_restrict`), so the fixed-endpoint maximum
  principle (`fixedEndpoint_maxPrinciple`) gives normalised multipliers; the costate is linear in
  `(λ₀, λ(0))` and the maximum condition is closed in it, so the admissible normalised multipliers
  form a decreasing sequence of nonempty compact sets (Cantor's intersection theorem).
  Stationarity follows from the maximum condition (`fixedEndpoint_stationary`).
* `infHorizon_shift_admissible`: time shifts preserve admissibility and payoffs;
  `theorem_7_9_general`: the corrected Theorem 7.9 from any initial time `t₀`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section HalkinMaxPrinciple

variable {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} {x0 x1 : ℝ} {xh yh : ℝ → ℝ}

/-- **Theorem 7.9 corrected, in full** (Halkin 1974; Acemoglu, MS p. 276). Let `f, g` be `C¹`
(`variational_C1`) and `(x̂, ŷ)` optimal for the infinite-horizon problem from `(0, x₀)`
(`InfHorizonOptimal`), with `ŷ` continuous. Then `InfHorizonMaxPrincipleMult` holds: there are
`λ₀ ≥ 0` and a costate `λ` with `(λ₀, λ(0)) ≠ 0`, the maximum condition
`λ₀ f(t, x̂, v) + λ g(t, x̂, v) ≤ λ₀ f(t, x̂, ŷ) + λ g(t, x̂, ŷ)` for all `v ∈ ℝ`,
`λ₀ f_y + λ g_y = 0` and `λ̇ = −(λ₀ f_x + λ g_x)` along `(x̂, ŷ)` for all `t ≥ 0`. -/
theorem theorem_7_9 (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hopt : InfHorizonOptimal f g 0 x0 x1 xh yh) (hy : Continuous yh) :
    InfHorizonMaxPrincipleMult f g fx fy gx gy 0 xh yh := by
  have hh := hopt.1
  have hcl : Continuous fun t : ℝ => max t 0 := by fun_prop
  have hclm : ∀ t, max t 0 ∈ Ici (0 : ℝ) := fun t => mem_Ici.2 (le_max_right _ _)
  have hxc : Continuous fun t => xh (max t 0) := hh.cont.comp_continuous hcl hclm
  have hpath : Continuous fun t : ℝ => (max t 0, xh (max t 0), yh (max t 0)) :=
    hcl.prodMk (hxc.prodMk (hy.comp hcl))
  set A : ℝ → ℝ := fun t => gx (max t 0) (xh (max t 0)) (yh (max t 0)) with hAdef
  set Bf : ℝ → ℝ := fun t => fx (max t 0) (xh (max t 0)) (yh (max t 0)) with hBdef
  have hAc : Continuous A := hg.2.2.2.1.comp hpath
  have hBc : Continuous Bf := hf.2.2.2.1.comp hpath
  have hAt : ∀ t, 0 ≤ t → A t = gx t (xh t) (yh t) := fun t ht => by
    simp only [hAdef, max_eq_left ht]
  have hBt : ∀ t, 0 ≤ t → Bf t = fx t (xh t) (yh t) := fun t ht => by
    simp only [hBdef, max_eq_left ht]
  obtain ⟨φ, hφd, hφ0⟩ := variational_linear_solution (a := fun t => -A t) (b := fun _ => 0)
    hAc.neg continuous_const 0 1
  obtain ⟨ψ, hψd, hψ0⟩ := variational_linear_solution (a := fun t => -A t)
    (b := fun t => -Bf t) hAc.neg hBc.neg 0 0
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφd t).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψd t).continuousAt
  -- the maximum condition at `(t, v)` for the normalised multiplier `p = (λ₀, λ(0))`
  set Mx : ℝ → ℝ → ℝ × ℝ → Prop := fun t v p =>
    p.1 * f t (xh t) v + (p.2 * φ t + p.1 * ψ t) * g t (xh t) v ≤
      p.1 * f t (xh t) (yh t) + (p.2 * φ t + p.1 * ψ t) * g t (xh t) (yh t) with hMxdef
  have hMxc : ∀ t v, IsClosed {p : ℝ × ℝ | Mx t v p} := fun t v => by
    simp only [hMxdef]
    exact isClosed_le (by fun_prop) (by fun_prop)
  set Kn : ℕ → Set (ℝ × ℝ) := fun n => {p | ‖p‖ = 1} ∩ {p | 0 ≤ p.1} ∩
    ⋂ t ∈ Icc (0 : ℝ) (n + 1), ⋂ v : ℝ, {p | Mx t v p} with hKn
  have hKcl : ∀ n, IsClosed (Kn n) := fun n =>
    ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_fst)).inter
      (isClosed_biInter fun t _ => isClosed_iInter fun v => hMxc t v)
  have hKmono : ∀ n, Kn (n + 1) ⊆ Kn n := by
    intro n p hp
    simp only [hKn, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hp ⊢
    refine ⟨hp.1, fun t ht v => hp.2 t ⟨ht.1, ht.2.trans ?_⟩ v⟩
    push_cast
    linarith
  have hKne : ∀ n, (Kn n).Nonempty := by
    intro n
    set T : ℝ := n + 1 with hTdef
    have hT : 0 < T := by positivity
    obtain ⟨hadm, hoptT⟩ := halkin_restrict hf hg hopt hy hT.le
    obtain ⟨lam0, lam, h0, hnt, hadj, hmax⟩ :=
      fixedEndpoint_maxPrinciple hf hg hT hadm hy.continuousOn hoptT
    have hδd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => lam t - (lam 0 * φ t + lam0 * ψ t))
        (-A t * (lam t - (lam 0 * φ t + lam0 * ψ t))) (Icc 0 T) t := by
      intro t ht
      have hd := ((hadj t ht).sub (((hφd t).const_mul (lam 0)).add ((hψd t).const_mul lam0)))
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [hAt t ht.1, hBt t ht.1]
      ring
    have hrep : ∀ t ∈ Icc 0 T, lam t = lam 0 * φ t + lam0 * ψ t := by
      have h := halkin_linear_unique (T := T) hAc.neg.continuousOn hδd (by simp [hφ0, hψ0])
      exact fun t ht => sub_eq_zero.1 (h t ht)
    have hp0 : (lam0, lam 0) ≠ 0 := by
      intro h0'
      have h1 : lam0 = 0 := congrArg Prod.fst h0'
      have h2 : lam 0 = 0 := congrArg Prod.snd h0'
      rcases hnt with h | h
      · exact h h1
      · apply h
        rw [hrep T ⟨hT.le, le_rfl⟩, h1, h2]
        ring
    have hN : 0 < ‖(lam0, lam 0)‖ := norm_pos_iff.2 hp0
    refine ⟨‖(lam0, lam 0)‖⁻¹ • (lam0, lam 0), ?_⟩
    simp only [hKn, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, fun t ht v => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
    · simp only [Prod.smul_fst, smul_eq_mul]
      positivity
    · have h1 := mul_le_mul_of_nonneg_left (hmax t ht v) (inv_nonneg.2 hN.le)
      rw [hrep t ht] at h1
      simp only [hMxdef, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have e1 : ‖(lam0, lam 0)‖⁻¹ * lam0 * f t (xh t) v + (‖(lam0, lam 0)‖⁻¹ * lam 0 * φ t +
          ‖(lam0, lam 0)‖⁻¹ * lam0 * ψ t) * g t (xh t) v = ‖(lam0, lam 0)‖⁻¹ *
          (lam0 * f t (xh t) v + (lam 0 * φ t + lam0 * ψ t) * g t (xh t) v) := by ring
      have e2 : ‖(lam0, lam 0)‖⁻¹ * lam0 * f t (xh t) (yh t) + (‖(lam0, lam 0)‖⁻¹ * lam 0 *
          φ t + ‖(lam0, lam 0)‖⁻¹ * lam0 * ψ t) * g t (xh t) (yh t) = ‖(lam0, lam 0)‖⁻¹ *
          (lam0 * f t (xh t) (yh t) + (lam 0 * φ t + lam0 * ψ t) * g t (xh t) (yh t)) := by
        ring
      rw [e1, e2]
      exact h1
  have hK0 : IsCompact (Kn 0) :=
    (isCompact_sphere (0 : ℝ × ℝ) 1).of_isClosed_subset (hKcl 0) fun p hp => by
      simpa using hp.1.1
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Kn hKmono
    hKne hK0 hKcl
  simp only [mem_iInter, hKn, mem_inter_iff, mem_ofPred_eq] at hp
  have hmaxp : ∀ t, 0 ≤ t → ∀ v, Mx t v p := by
    intro t ht v
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (hp n).2 t ⟨ht, by linarith⟩ v
  refine ⟨p.1, fun t => p.2 * φ t + p.1 * ψ t, (hp 0).1.2, ?_, fun t ht v => hmaxp t ht v,
    fun t ht => fixedEndpoint_stationary hf hg (hmaxp t ht), fun t ht => ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 : p = 0 := Prod.ext hcon.1 (by simpa [hφ0, hψ0] using hcon.2)
    have h2 := (hp 0).1.1
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  · have hd := ((hφd t).const_mul p.2).add ((hψd t).const_mul p.1)
    refine hd.congr_deriv ?_
    rw [hAt t ht, hBt t ht]
    ring

/-- **Time shifts** of the infinite-horizon problem: if `F'(t) = F(t + c)`, `G'(t) = G(t + c)`,
`x'(t) = x(t + c)`, `y'(t) = y(t + c)` and `a = b + c`, then `(x, y)` admissible from `(a, x₀)`
for `(F, G)` makes `(x', y')` admissible from `(b, x₀)` for `(F', G')`, with the same payoff. -/
theorem infHorizon_shift_admissible {F G F' G' : ℝ → ℝ → ℝ → ℝ} {a b c : ℝ} (habc : a = b + c)
    (hF : ∀ t, F' t = F (t + c)) (hG : ∀ t, G' t = G (t + c)) {x y x' y' : ℝ → ℝ}
    (hx : ∀ t, x' t = x (t + c)) (hy : ∀ t, y' t = y (t + c))
    (h : InfHorizonAdmissible F G a x0 x1 x y) :
    InfHorizonAdmissible F' G' b x0 x1 x' y' ∧
      infHorizonPayoff F' b x' y' = infHorizonPayoff F a x y := by
  have hxe : x' = fun t => x (t + c) := funext hx
  have hfe : ∀ t, F' t (x' t) (y' t) = F (t + c) (x (t + c)) (y (t + c)) := fun t => by
    rw [hF, hx, hy]
  have hge : ∀ t, G' t (x' t) (y' t) = G (t + c) (x (t + c)) (y (t + c)) := fun t => by
    rw [hG, hx, hy]
  have hint : ∀ (Φ : ℝ → ℝ), (∀ T, IntervalIntegrable Φ volume a T) →
      ∀ T, IntervalIntegrable (fun t => Φ (t + c)) volume b T := by
    intro Φ hΦ T
    have := (hΦ (T + c)).comp_add_right c
    rwa [habc, add_sub_cancel_right, add_sub_cancel_right] at this
  have hconv : ∀ T, ∫ t in b..T, F' t (x' t) (y' t) =
      ∫ t in a..(T + c), F t (x t) (y t) := by
    intro T
    rw [intervalIntegral.integral_congr fun t _ => hfe t,
      intervalIntegral.integral_comp_add_right (fun t => F t (x t) (y t)) c, habc]
  have hshift : Tendsto (fun T : ℝ => T + c) atTop atTop := tendsto_atTop_add_const_right _ c
    tendsto_id
  have hlim : Tendsto (fun T => ∫ t in b..T, F' t (x' t) (y' t)) atTop
      (𝓝 (infHorizonPayoff F a x y)) := by
    simp_rw [hconv]
    exact h.tendsto_payoff.comp hshift
  obtain ⟨S, hSc, hSd⟩ := h.deriv
  refine ⟨⟨by rw [hx, ← habc, h.init], ?_, ⟨(fun t => t + c) ⁻¹' S,
      hSc.preimage (add_left_injective c), fun t ht hts => ?_⟩, fun ε hε => ?_,
      fun T => ?_, fun T => ?_, ⟨_, hlim⟩⟩, infHorizonPayoff_eq_of_tendsto hlim⟩
  · rw [hxe]
    refine h.cont.comp (continuous_id.add continuous_const).continuousOn fun t ht => ?_
    simp only [mem_Ici] at ht ⊢
    linarith
  · have hd := (hSd (t + c) (by linarith) hts).comp_add_const t c
    rw [hge t, hxe]
    exact hd
  · exact (hshift.eventually (h.limGe ε hε)).mono fun t ht => by rw [hx]; exact ht
  · simp_rw [hfe]
    exact hint (fun t => F t (x t) (y t)) h.intf T
  · simp_rw [hge]
    exact hint (fun t => G t (x t) (y t)) h.intg T

/-- **Theorem 7.9 corrected, from any initial time `t₀`** (Acemoglu, MS p. 276): for `C¹` data
and an optimal pair from `(t₀, x₀)` with continuous control, `InfHorizonMaxPrincipleMult` holds
from `t₀`: `λ₀ ≥ 0`, `(λ₀, λ(t₀)) ≠ 0`, the maximum condition, `λ₀ f_y + λ g_y = 0` and
`λ̇ = −(λ₀ f_x + λ g_x)` for all `t ≥ t₀`. Proof: shift time by `t₀` and apply `theorem_7_9`. -/
theorem theorem_7_9_general {t0 : ℝ} (hf : variational_C1 f fx fy)
    (hg : variational_C1 g gx gy) (hopt : InfHorizonOptimal f g t0 x0 x1 xh yh)
    (hy : Continuous yh) : InfHorizonMaxPrincipleMult f g fx fy gx gy t0 xh yh := by
  set f' : ℝ → ℝ → ℝ → ℝ := fun t => f (t + t0) with hf'def
  set g' : ℝ → ℝ → ℝ → ℝ := fun t => g (t + t0) with hg'def
  have hsh : Continuous fun p : ℝ × ℝ × ℝ => (p.1 + t0, p.2.1, p.2.2) := by fun_prop
  have hf' : variational_C1 f' (fun t => fx (t + t0)) (fun t => fy (t + t0)) :=
    ⟨fun t => hf.1 (t + t0), fun t => hf.2.1 (t + t0), hf.2.2.1.comp hsh,
      hf.2.2.2.1.comp hsh, hf.2.2.2.2.comp hsh⟩
  have hg' : variational_C1 g' (fun t => gx (t + t0)) (fun t => gy (t + t0)) :=
    ⟨fun t => hg.1 (t + t0), fun t => hg.2.1 (t + t0), hg.2.2.1.comp hsh,
      hg.2.2.2.1.comp hsh, hg.2.2.2.2.comp hsh⟩
  obtain ⟨hadm', hpay'⟩ := infHorizon_shift_admissible (F' := f') (G' := g') (b := 0)
    (x' := fun t => xh (t + t0)) (y' := fun t => yh (t + t0)) (zero_add t0).symm
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hopt.1
  have hopt' : InfHorizonOptimal f' g' 0 x0 x1 (fun t => xh (t + t0)) (fun t => yh (t + t0)) := by
    refine ⟨hadm', fun x y hxy => ?_⟩
    obtain ⟨hadm, hpay⟩ := infHorizon_shift_admissible (F := f') (G := g') (F' := f) (G' := g)
      (a := 0) (b := t0) (c := -t0) (x' := fun t => x (t + -t0)) (y' := fun t => y (t + -t0))
      (by ring) (fun t => by simp [hf'def]) (fun t => by simp [hg'def]) (fun _ => rfl)
      (fun _ => rfl) hxy
    rw [← hpay, hpay']
    exact hopt.2 _ _ hadm
  obtain ⟨lam0, lam, h0, hnt, hmax, hstat, hadj⟩ :=
    theorem_7_9 hf' hg' hopt' (hy.comp (continuous_id.add continuous_const))
  refine ⟨lam0, fun t => lam (t - t0), h0, by simpa using hnt, fun t ht v => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have := hmax (t - t0) (by linarith) v
    simpa [hf'def, hg'def] using this
  · have := hstat (t - t0) (by linarith)
    simpa using this
  · have := (hadj (t - t0) (by linarith)).comp_sub_const t t0
    simpa using this

end HalkinMaxPrinciple

end Acemoglu.OptimalControl
