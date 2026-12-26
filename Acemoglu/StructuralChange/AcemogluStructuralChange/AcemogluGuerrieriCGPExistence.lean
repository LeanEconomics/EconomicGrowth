/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.AcemogluGuerrieriSaddlePath

/-!
# Acemoglu–Guerrieri: existence of paths converging to the CGP (Proposition 20.11, local)

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 20.11, MS p. 833 ("there exists a
unique CGP"), and Exercise 20.16(5), MS p. 847. From the local stable manifold of (20.80)
(`exercise_20_16_5_nonlinear`) every predetermined state `(χ₀, κ₀)` near `(χ*, 1)` has a jump
`ϕ₀` from which (20.80) has a solution converging to the CGP rest point. Undoing the detrending
(`c = ϕA₁^{1/(1−α₁)}`, `K = χLA₁^{1/(1−α₁)}`) gives paths of consumption and capital, for any
labour and technology paths with `L̇ = nL`, `Ȧ₁ = a₁A₁`, along which

* the Euler equation (20.58) holds, `ċ/c = (r − ρ)/θ`, with the interest rate
  `r = α₁γη^{1/ε}λ^{1−α₁}κ^{−(1−α₁)}χ^{−(1−α₁)}` of (20.80) (`AcemogluGuerrieri.interestRate`);
* capital accumulates as `K̇ = Y − Lc`, with output `Y = K·λ^{1−α₁}κ^{α₁}χ^{−(1−α₁)}η`
  (`AcemogluGuerrieri.outputCapital` is `Y/K`), i.e. the resource constraint (20.35) in the form
  used to derive (20.80);
* the growth rates converge to the CGP values of Proposition 20.11: `ċ/c → a₁/(1−α₁)`,
  `K̇/K → n + a₁/(1−α₁)`, `r → ρ + θa₁/(1−α₁)`, `κ → 1`; and the transversality condition (20.59)
  `K(t)exp(−∫₀ᵗ r) → 0` holds.

This is `proposition_20_11_local_existence`. What it does not give (see the module notes): the
static allocation behind (20.80) (that `κ` is the equilibrium share `AcemogluGuerrieri.kappa` of
an `A₂` path with `Ȧ₂ = a₂A₂`, `λ = L₁/L` and `η = Y/Y₁`) is not derived in this project (Exercise
20.16(1), first two equations, and 20.16(3)), and `proposition_20_11` quantifies over paths on all
of `ℝ`, while the stable manifold gives solutions on `[0, ∞)`.
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set
open AcemogluGuerrieri

section AcemogluGuerrieriCGPExistence

namespace AcemogluGuerrieri

variable (E : AcemogluGuerrieri)

/-- The interest rate in (20.80): `r = α₁γη(κ)^{1/ε}λ(κ)^{1−α₁}κ^{−(1−α₁)}χ^{−(1−α₁)}`, so that
`ϕ̇ = ϕ((r − ρ)/θ − a₁/(1−α₁))`. -/
noncomputable def interestRate (χ κ : ℝ) : ℝ :=
  E.α₁ * E.γ * E.eta κ ^ (1 / E.ε) * E.lam κ ^ (1 - E.α₁) * κ ^ (-(1 - E.α₁)) *
    χ ^ (-(1 - E.α₁))

/-- The output–capital ratio in (20.80): `Y/K = λ(κ)^{1−α₁}κ^{α₁}χ^{−(1−α₁)}η(κ)`, so that
`χ̇/χ = Y/K − ϕ/χ − n − a₁/(1−α₁)`. -/
noncomputable def outputCapital (χ κ : ℝ) : ℝ :=
  E.lam κ ^ (1 - E.α₁) * κ ^ E.α₁ * χ ^ (-(1 - E.α₁)) * E.eta κ

end AcemogluGuerrieri

variable {E : AcemogluGuerrieri}

theorem acemogluGuerrieri_phiDot_eq (ρ θ a₁ ϕ χ κ : ℝ) :
    E.phiDot ρ θ a₁ ϕ χ κ = ϕ * ((E.interestRate χ κ - ρ) / θ - a₁ / (1 - E.α₁)) := rfl

theorem acemogluGuerrieri_chiGrowth_eq (n a₁ ϕ χ κ : ℝ) :
    E.chiGrowth n a₁ ϕ χ κ = E.outputCapital χ κ - ϕ / χ - n - a₁ / (1 - E.α₁) := rfl

/-- At the CGP rest point the interest rate is `r* = ρ + θa₁/(1−α₁)`. -/
theorem acemogluGuerrieri_interestRate_star (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ : ℝ}
    (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁)))
    (htvc : (1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n) :
    E.interestRate (E.chiStar ρ θ a₁) 1 = ρ + θ * (a₁ / (1 - E.α₁)) := by
  obtain ⟨h1, -, -, -, -, hϕ⟩ := exercise_20_16_4 (n := n) (a₂ := 0) hv hε hθ hP
  rw [acemogluGuerrieri_phiDot_eq] at h1
  have hb := (mul_eq_zero.1 h1).resolve_left (hϕ htvc).ne'
  rw [sub_eq_zero, div_eq_iff hθ.ne'] at hb
  linarith

/-- At the CGP rest point `Y/K − ϕ/χ = n + a₁/(1−α₁)` (the growth rate of capital). -/
theorem acemogluGuerrieri_outputCapital_star (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ : ℝ}
    (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    E.outputCapital (E.chiStar ρ θ a₁) 1 - E.phiStar n ρ θ a₁ / E.chiStar ρ θ a₁ =
      n + a₁ / (1 - E.α₁) := by
  obtain ⟨-, h2, -, -, -, -⟩ := exercise_20_16_4 (n := n) (a₂ := 0) hv hε hθ hP
  rw [acemogluGuerrieri_chiGrowth_eq] at h2
  linarith

/-- A function on `(0, ∞)` whose derivative tends to `c < 0` tends to `−∞`. -/
theorem acemogluGuerrieri_tendsto_atBot_of_deriv_pos {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hlim : Tendsto f' atTop (𝓝 c)) (hc : c < 0) :
    Tendsto f atTop atBot := by
  obtain ⟨T₀, hT⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by linarith :
    c < c / 2)))
  set T := max T₀ 1
  have hT1 : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbound : ∀ t, T < t → f t ≤ f T + c / 2 * (t - T) := by
    intro t ht
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' ht
      (fun x hx => (hf x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => hf x (by linarith [hx.1]))
    have h1 := hT ξ ((le_max_left _ _).trans hξ.1.le)
    rw [hξe, div_lt_iff₀ (by linarith)] at h1
    linarith
  have hlin : Tendsto (fun t => f T + c / 2 * (t - T)) atTop atBot := by
    have h1 : Tendsto (fun t : ℝ => c / 2 * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    exact (tendsto_atBot_add_const_right _ (f T - c / 2 * T) h1).congr fun t => by ring
  exact tendsto_atBot_mono' _ (eventually_atTop.2 ⟨T + 1, fun t ht => hbound t (by linarith)⟩)
    hlin

/-- Acemoglu, Proposition 20.11, MS p. 833 ("there exists"), local version, with Exercise
20.16(5). Under (20.37), (20.64), `θ > 0`, `ρ + θa₁/(1−α₁) > 0` and the transversality condition
`(1−θ)a₁/(1−α₁) < ρ − n`: there is `δ > 0` such that for every predetermined state `(χ₀, κ₀)` with
`|χ₀ − χ*| < δ`, `|κ₀ − 1| < δ` there are a jump `ϕ₀` and a solution `(ϕ, χ, κ)` of (20.80) on
`[0, ∞)` from `(ϕ₀, χ₀, κ₀)`, positive and converging to the CGP rest point, such that for any
paths `L̇ = nL`, `Ȧ₁ = a₁A₁` (positive) the consumption and capital paths `c = ϕA₁^{1/(1−α₁)}`,
`K = χLA₁^{1/(1−α₁)}` satisfy, for `t ≥ 0`: the Euler equation `ċ = ((r − ρ)/θ)c` with
`r = AcemogluGuerrieri.interestRate χ κ`; `K̇ = (Y/K − ϕ/χ)K` and `(Y/K − ϕ/χ)K = Y − Lc` with
`Y/K = AcemogluGuerrieri.outputCapital χ κ`; and asymptotically `ċ/c → a₁/(1−α₁)`,
`K̇/K → n + a₁/(1−α₁)`, `r → ρ + θa₁/(1−α₁)`, `κ → 1` (the limits of `proposition_20_11`), and
the transversality condition `K(t)exp(−∫₀ᵗ r) → 0`. -/
theorem proposition_20_11_local_existence (hv : E.Valid) {n ρ θ a₁ a₂ : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁)))
    (htvc : (1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ χ₀ κ₀ : ℝ, |χ₀ - E.chiStar ρ θ a₁| < δ → |κ₀ - 1| < δ →
      ∃ (ϕ₀ : ℝ) (x : ℝ → Fin 3 → ℝ), x 0 = ![ϕ₀, χ₀, κ₀] ∧
        (∀ t, 0 ≤ t → HasDerivAt x (E.field n ρ θ a₁ a₂ (x t)) t) ∧
        (∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧ Tendsto x atTop (𝓝 (E.restPoint n ρ θ a₁)) ∧
        ∀ {L A₁ : ℝ → ℝ}, (∀ t, 0 < L t) → (∀ t, 0 < A₁ t) →
          (∀ t, HasDerivAt L (n * L t) t) → (∀ t, HasDerivAt A₁ (a₁ * A₁ t) t) →
          (∀ t, 0 ≤ t → HasDerivAt (fun τ => x τ 0 * A₁ τ ^ (1 / (1 - E.α₁)))
            ((E.interestRate (x t 1) (x t 2) - ρ) / θ * (x t 0 * A₁ t ^ (1 / (1 - E.α₁)))) t) ∧
          (∀ t, 0 ≤ t → HasDerivAt (fun τ => x τ 1 * L τ * A₁ τ ^ (1 / (1 - E.α₁)))
            ((E.outputCapital (x t 1) (x t 2) - x t 0 / x t 1) *
              (x t 1 * L t * A₁ t ^ (1 / (1 - E.α₁)))) t) ∧
          (∀ t, 0 ≤ t → (E.outputCapital (x t 1) (x t 2) - x t 0 / x t 1) *
              (x t 1 * L t * A₁ t ^ (1 / (1 - E.α₁))) =
            E.outputCapital (x t 1) (x t 2) * (x t 1 * L t * A₁ t ^ (1 / (1 - E.α₁))) -
              L t * (x t 0 * A₁ t ^ (1 / (1 - E.α₁)))) ∧
          Tendsto (fun t => (E.interestRate (x t 1) (x t 2) - ρ) / θ) atTop
            (𝓝 (a₁ / (1 - E.α₁))) ∧
          Tendsto (fun t => E.outputCapital (x t 1) (x t 2) - x t 0 / x t 1) atTop
            (𝓝 (n + a₁ / (1 - E.α₁))) ∧
          Tendsto (fun t => E.interestRate (x t 1) (x t 2)) atTop
            (𝓝 (ρ + θ * (a₁ / (1 - E.α₁)))) ∧
          Tendsto (fun t => x t 2) atTop (𝓝 1) ∧
          Tendsto (fun t => x t 1 * L t * A₁ t ^ (1 / (1 - E.α₁)) *
            exp (-∫ s in (0 : ℝ)..t, E.interestRate (x s 1) (x s 2))) atTop (𝓝 0) := by
  have hε := acemogluGuerrieri_64_ne_one h64
  have hχ := acemogluGuerrieri_chiStar_pos hv hP
  have hη := acemogluGuerrieri_eta_one_pos hv
  have hc0 := acemogluGuerrieri_c_pos hv
  have hγ := hv.γ_pos
  have hα2 : 0 < E.α₂ := by linarith [hv.α₁_pos, hv.α₁_lt_α₂]
  have hα11 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  obtain ⟨S, T, h, b, η, δ, -, -, -, -, -, hb, -, hδ, hFb, hsol, hgraph⟩ :=
    exercise_20_16_5_nonlinear hv h64 hθ hP htvc
  set xs := E.restPoint n ρ θ a₁
  set F := E.field n ρ θ a₁ a₂
  -- continuity of the interest rate and of `Y/K − ϕ/χ` at the rest point
  have r1 : xs 1 = E.chiStar ρ θ a₁ := rfl
  have r2 : xs 2 = 1 := rfl
  have k1 : (1 : ℝ) + E.c * ((1 - 1) / 1) ≠ 0 := by norm_num
  have k2 : ((1 : ℝ) + E.c * ((1 - 1) / 1))⁻¹ ≠ 0 := by norm_num
  have k3 : (1 : ℝ) + E.α₁ / E.α₂ * ((1 - 1) / 1) ≠ 0 := by norm_num
  have k4 : (1 : ℝ) ≠ 0 := one_ne_zero
  have k6 : E.chiStar ρ θ a₁ ≠ 0 := hχ.ne'
  have k7 : E.γ ^ (E.ε / (E.ε - 1)) * (1 + E.α₁ / E.α₂ * ((1 - 1) / 1)) ^ (E.ε / (E.ε - 1)) ≠
      0 := by
    rw [show (1 : ℝ) + E.α₁ / E.α₂ * ((1 - 1) / 1) = 1 by ring, one_rpow, mul_one]
    positivity
  have hrc : ContinuousAt (fun v : Fin 3 → ℝ => E.interestRate (v 1) (v 2)) xs := by
    have hd : ContDiffAt ℝ 1 (fun v : Fin 3 → ℝ => E.interestRate (v 1) (v 2)) xs := by
      simp only [AcemogluGuerrieri.interestRate, AcemogluGuerrieri.eta, AcemogluGuerrieri.lam]
      simp only [Fin.isValue, one_div, neg_sub]
      fun_prop (disch := first | assumption | (simp only [r1, r2]; assumption))
    exact hd.continuousAt
  have hzc : ContinuousAt (fun v : Fin 3 → ℝ => E.outputCapital (v 1) (v 2) - v 0 / v 1) xs := by
    have hd : ContDiffAt ℝ 1 (fun v : Fin 3 → ℝ => E.outputCapital (v 1) (v 2) - v 0 / v 1)
        xs := by
      simp only [AcemogluGuerrieri.outputCapital, AcemogluGuerrieri.eta, AcemogluGuerrieri.lam]
      simp only [Fin.isValue, neg_sub]
      fun_prop (disch := first | assumption | (simp only [r1, r2]; assumption))
    exact hd.continuousAt
  have hrs := acemogluGuerrieri_interestRate_star hv hε hθ hP htvc
  have hzs := acemogluGuerrieri_outputCapital_star (n := n) hv hε hθ hP
  refine ⟨δ, hδ, fun χ₀ κ₀ h1 h2 => ?_⟩
  obtain ⟨ϕ₀, ⟨e, he, hsm, heq⟩, -⟩ := hgraph χ₀ κ₀ h1 h2
  obtain ⟨x, hx0, hxd, hxl, hxb, hxp, -⟩ := hsol e he hsm
  refine ⟨ϕ₀, x, hx0.trans heq, hxd, hxp, hxl, fun {L A₁} pL pA dL dA => ?_⟩
  set p := 1 / (1 - E.α₁)
  have hxc : ∀ i, ∀ t, 0 ≤ t → HasDerivAt (fun τ => x τ i) (F (x t) i) t := fun i t ht =>
    hasDerivAt_pi.1 (hxd t ht) i
  have hAp : ∀ t, HasDerivAt (fun τ => A₁ τ ^ p) (a₁ * p * A₁ t ^ p) t := by
    intro t
    have := (dA t).rpow_const (p := p) (Or.inl (pA t).ne')
    refine this.congr_deriv ?_
    rw [rpow_sub_one (pA t).ne']
    field_simp [(pA t).ne']
  have hlimr : Tendsto (fun t => E.interestRate (x t 1) (x t 2)) atTop
      (𝓝 (ρ + θ * (a₁ / (1 - E.α₁)))) := by
    have := hrc.tendsto.comp hxl
    rwa [r1, r2, hrs] at this
  have hlimz : Tendsto (fun t => E.outputCapital (x t 1) (x t 2) - x t 0 / x t 1) atTop
      (𝓝 (n + a₁ / (1 - E.α₁))) := by
    have := hzc.tendsto.comp hxl
    rwa [r1, r2, show xs 0 = E.phiStar n ρ θ a₁ from rfl, hzs] at this
  -- the interest rate along the path is continuous on `[0, ∞)`
  have hrx : ∀ t, 0 ≤ t → ContinuousAt (fun s => E.interestRate (x s 1) (x s 2)) t := by
    intro t ht
    have hF := (hFb (x t) (hxb t ht)).continuousAt
    have hpos := hxp t ht 0
    have hg : ContinuousAt (fun v : Fin 3 → ℝ => ρ + θ * (F v 0 / v 0 + a₁ / (1 - E.α₁)))
        (x t) := by
      have h0 : ContinuousAt (fun v : Fin 3 → ℝ => F v 0) (x t) :=
        (continuous_apply 0).continuousAt.comp hF
      exact continuousAt_const.add (continuousAt_const.mul ((h0.div
        (continuous_apply 0).continuousAt hpos.ne').add continuousAt_const))
    have hev : (fun v : Fin 3 → ℝ => ρ + θ * (F v 0 / v 0 + a₁ / (1 - E.α₁))) =ᶠ[𝓝 (x t)]
        fun v => E.interestRate (v 1) (v 2) := by
      filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hpos)]
        with v hv
      change ρ + θ * (E.phiDot ρ θ a₁ (v 0) (v 1) (v 2) / v 0 + a₁ / (1 - E.α₁)) = _
      rw [acemogluGuerrieri_phiDot_eq]
      field_simp
      ring
    exact (hg.congr hev).comp (hxd t ht).continuousAt
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_, hlimz, hlimr, ?_, ?_⟩
  · have := ((hxc 0 t ht).mul (hAp t))
    refine this.congr_deriv ?_
    change E.phiDot ρ θ a₁ (x t 0) (x t 1) (x t 2) * A₁ t ^ p + x t 0 * (a₁ * p * A₁ t ^ p) = _
    rw [acemogluGuerrieri_phiDot_eq]
    simp only [p]
    ring
  · have := ((hxc 1 t ht).mul (dL t)).mul (hAp t)
    refine this.congr_deriv ?_
    change (x t 1 * E.chiGrowth n a₁ (x t 0) (x t 1) (x t 2) * L t + x t 1 * (n * L t)) *
      A₁ t ^ p + x t 1 * L t * (a₁ * p * A₁ t ^ p) = _
    rw [acemogluGuerrieri_chiGrowth_eq]
    simp only [p]
    ring
  · have := (hxp t ht 1).ne'
    field_simp
  · have := (hlimr.sub_const ρ).div_const θ
    convert this using 2
    field_simp
    ring
  · have := ((continuous_apply 2).tendsto xs).comp hxl
    rwa [r2] at this
  · -- the transversality condition
    have pK : ∀ t, 0 ≤ t → 0 < x t 1 * L t * A₁ t ^ p := fun t ht => by
      have := hxp t ht 1; have := pL t; have := pA t; positivity
    set r : ℝ → ℝ := fun s => E.interestRate (x s 1) (x s 2)
    have hrO : ContinuousOn r (Ioi 0) := fun s hs => (hrx s (le_of_lt hs)).continuousWithinAt
    have hf : ∀ t, 0 < t → HasDerivAt (fun τ => log (x τ 1 * L τ * A₁ τ ^ p) -
        ∫ s in (0 : ℝ)..τ, r s)
        ((E.outputCapital (x t 1) (x t 2) - x t 0 / x t 1) - r t) t := by
      intro t ht
      have hK : HasDerivAt (fun τ => x τ 1 * L τ * A₁ τ ^ p)
          ((E.outputCapital (x t 1) (x t 2) - x t 0 / x t 1) * (x t 1 * L t * A₁ t ^ p)) t := by
        have := ((hxc 1 t ht.le).mul (dL t)).mul (hAp t)
        refine this.congr_deriv ?_
        change (x t 1 * E.chiGrowth n a₁ (x t 0) (x t 1) (x t 2) * L t + x t 1 * (n * L t)) *
          A₁ t ^ p + x t 1 * L t * (a₁ * p * A₁ t ^ p) = _
        rw [acemogluGuerrieri_chiGrowth_eq]
        simp only [p]
        ring
      have hlog := hK.log (pK t ht.le).ne'
      have hint : HasDerivAt (fun τ => ∫ s in (0 : ℝ)..τ, r s) (r t) t := by
        refine intervalIntegral.integral_hasDerivAt_right ?_
          (hrO.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hrx t ht.le)
        refine ContinuousOn.intervalIntegrable fun s hs => (hrx s ?_).continuousWithinAt
        rw [uIcc_of_le ht.le] at hs
        exact hs.1
      refine (hlog.sub hint).congr_deriv ?_
      have := (hxp t ht.le 1).ne'
      have := (pL t).ne'
      have := (rpow_pos_of_pos (pA t) p).ne'
      field_simp
    have hlim := acemogluGuerrieri_tendsto_atBot_of_deriv_pos hf (hlimz.sub hlimr)
      (by linarith)
    refine ((tendsto_exp_atBot.comp hlim).congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Function.comp_apply, sub_eq_add_neg, exp_add, exp_log (pK t ht)]

end AcemogluGuerrieriCGPExistence

end Acemoglu.StructuralChange
