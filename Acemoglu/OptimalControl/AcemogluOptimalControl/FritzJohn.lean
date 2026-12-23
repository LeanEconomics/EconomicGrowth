/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.ControlSensitivity
import AcemogluOptimalControl.Vector

/-! # Fixed-endpoint necessary conditions with `λ₀`: Theorems 7.2 and 7.6 proved

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.2 (MS p. 265), Theorem 7.6
(MS p. 272) and Exercises 7.5, 7.10, in the corrected (Fritz John / Pontryagin) form with an
abnormal multiplier `λ₀ ∈ {0, 1}` (`theorem_7_2_conclusion`, `theorem_7_6_conclusion`).

The proof is a Fritz John argument with continuous control variations only.
* `fritzJohn_C1`: `f(t, ·, ·)` differentiable with derivative jointly continuous in `(t, x, y)`;
  instances `fritzJohn_C1_of_variational` (the scalar `variational_C1` of §7.1) and
  `fritzJohn_C1_of_contDiff` (`C¹` in `(t, x, y)`, as in Theorem 7.6).
* `fritzJohn_costate_operator`: the costate operator `Λ(t) : ℝ × E →L E`,
  `Λ(t)(λ₀, ν) = λ(t)` solving the adjoint equation `λ̇ = −(λ₀ ∇ₓf + D_x g* λ)` with
  `λ(t₁) = ν`, linear in `(λ₀, ν)`.
* `fritzJohn_fixedEndpoint`: the general vector theorem. The control is perturbed by
  `ŷ + V(t) ℓ`, `ℓ ∈ ℝ × E`, where `V(t) ℓ` is the gradient in `y` of `λ₀ f + ⟪λ, g⟫` along the
  costate of `ℓ`. By `sensitivity_hasStrictFDerivAt` the map `ℓ ↦ (W, x(t₁))` is strictly
  differentiable with derivative `Q`, and the costate gives the Gram identity
  `⟨ℓ, Q e⟩ = ∫ ⟪V ℓ, V e⟫`. If `Q` is onto, the inverse function theorem
  (`HasStrictFDerivAt.map_nhds_eq_of_surj`) yields a continuous competitor with the same endpoint
  and a higher payoff; otherwise some `ℓ ≠ 0` annihilates the range of `Q`, so `∫ ‖V ℓ‖² = 0`,
  i.e. `D_y(λ₀ f + ⟪λ, g⟫) = 0` on `[0, t₁]`.
* `theorem_7_6_statement_holds` (Theorem 7.6 corrected, Exercise 7.10) and
  `theorem_7_2_statement_holds` (Theorem 7.2 corrected, Exercise 7.5).
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology Metric MeasureTheory InnerProductSpace

section FritzJohn

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- `f : ℝ → E → F → W` is continuously differentiable in `(x, y)` with derivative `Df`:
`f(t, ·, ·)` has Fréchet derivative `Df t p` at every `p`, and `f`, `Df` are jointly continuous
in `(t, x, y)` (the regularity of §7.1–§7.2; no differentiability in `t` is needed). -/
def fritzJohn_C1 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ → E → F → W)
    (Df : ℝ → E × F → (E × F →L[ℝ] W)) : Prop :=
  (∀ t p, HasFDerivAt (fun q : E × F => f t q.1 q.2) (Df t p) p) ∧
    Continuous (fun q : ℝ × (E × F) => f q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × (E × F) => Df q.1 q.2)

/-- The costate operator: for `a(t) : E →L ℝ` and `A(t) : E →L E` continuous on `[0, T]` there
is `Λ(t) : ℝ × E →L E` with `Λ(T)(λ₀, ν) = ν` and
`⟪Λ̇(t) ℓ, u⟫ = −(ℓ₁ a(t) u + ⟪Λ(t) ℓ, A(t) u⟫)`, i.e. `t ↦ Λ(t)(λ₀, ν)` is the costate solving
`λ̇ = −(λ₀ a + A* λ)`, `λ(T) = ν`. -/
theorem fritzJohn_costate_operator {a : ℝ → E →L[ℝ] ℝ} {A : ℝ → E →L[ℝ] E} {T : ℝ}
    (hT : 0 ≤ T) (ha : ContinuousOn a (Icc 0 T)) (hA : ContinuousOn A (Icc 0 T)) :
    ∃ Λ Λ' : ℝ → (ℝ × E →L[ℝ] E), Λ T = ContinuousLinearMap.snd ℝ ℝ E ∧
      ContinuousOn Λ (Icc 0 T) ∧ ContinuousOn Λ' (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt Λ (Λ' t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, ∀ (ℓ : ℝ × E) (u : E),
        inner ℝ (Λ' t ℓ) u = -(ℓ.1 * a t u + inner ℝ (Λ t ℓ) (A t u)) := by
  have hB : ContinuousOn (fun t => -(ContinuousLinearMap.compL ℝ (ℝ × E) E E
      (ContinuousLinearMap.adjoint (A t)))) (Icc 0 T) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × E) E E).continuous.comp_continuousOn
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_continuousOn
        hA)).neg
  have hc : ContinuousOn (fun t => -(ContinuousLinearMap.smulRightL ℝ (ℝ × E) E
      (ContinuousLinearMap.fst ℝ ℝ E) ((toDual ℝ E).symm (a t)))) (Icc 0 T) :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) E
      (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp_continuousOn
        ((toDual ℝ E).symm.continuous.comp_continuousOn ha)).neg
  obtain ⟨Λ, hΛT, hΛ⟩ := sensitivity_linear_backward hT hB hc (ContinuousLinearMap.snd ℝ ℝ E)
  have hΛc : ContinuousOn Λ (Icc 0 T) := fun t ht => (hΛ t ht).continuousWithinAt
  refine ⟨Λ, _, hΛT, hΛc, (hB.clm_apply hΛc).add hc, hΛ, fun t _ ℓ u => ?_⟩
  simp [inner_add_left, inner_neg_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, toDual_symm_apply]

/-- **Fixed-endpoint necessary conditions with an abnormal multiplier** (vector form; Acemoglu,
Theorems 7.2 and 7.6 corrected). For `f, g` continuously differentiable in `(x, y)`
(`fritzJohn_C1`) and an optimal uniformly interior continuous control of the fixed-endpoint
problem, there are `λ₀ ∈ {0, 1}` and a `C¹` costate `λ`, with `λ₀ = 1` or `λ(t₁) ≠ 0`, such
that `D_y(λ₀ f + ⟪λ, g⟫) = 0` and `⟪λ̇, u⟫ = −D_x(λ₀ f + ⟪λ, g⟫) u` along `(x̂, ŷ)`. -/
theorem fritzJohn_fixedEndpoint {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E}
    {Df : ℝ → E × F → (E × F →L[ℝ] ℝ)} {Dg : ℝ → E × F → (E × F →L[ℝ] E)}
    (hf : fritzJohn_C1 f Df) (hg : fritzJohn_C1 g Dg) {Y : ℝ → Set F} {x0 x1 : E} {t1 : ℝ}
    (ht1 : 0 < t1) {xh : ℝ → E} {yh : ℝ → F}
    (had : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 xh yh) (hyc : ContinuousOn yh (Icc 0 t1))
    (hint : ∃ r > 0, ∀ t ∈ Icc 0 t1, Metric.ball (yh t) r ⊆ Y t)
    (hopt : ∀ x y, finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y → ContinuousOn y (Icc 0 t1) →
      finiteHorizon_W f t1 x y ≤ finiteHorizon_W f t1 xh yh) :
    ∃ (lam0 : ℝ) (lam lam' : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 = 1 ∨ lam t1 ≠ 0) ∧
      Continuous lam' ∧ (∀ t, HasDerivAt lam (lam' t) t) ∧
      (∀ t ∈ Icc 0 t1, ∀ v : F,
        lam0 * Df t (xh t, yh t) (0, v) + inner ℝ (lam t) (Dg t (xh t, yh t) (0, v)) = 0) ∧
      (∀ t ∈ Icc 0 t1, ∀ u : E,
        lam0 * Df t (xh t, yh t) (u, 0) + inner ℝ (lam t) (Dg t (xh t, yh t) (u, 0)) =
          -inner ℝ (lam' t) u) := by
  classical
  obtain ⟨hfd, hfc, hDfc⟩ := hf
  obtain ⟨hgd, hgc, hDgc⟩ := hg
  obtain ⟨⟨hx0, hxd, -⟩, hx1⟩ := had
  obtain ⟨r, hr, hball⟩ := hint
  set S := Icc (0 : ℝ) t1 with hSdef
  have hT : 0 ≤ t1 := ht1.le
  have hxc : ContinuousOn xh S := fun t ht => (hxd t ht).continuousWithinAt
  have hpc : ContinuousOn (fun t => (xh t, yh t)) S := hxc.prodMk hyc
  have hDfp : ContinuousOn (fun t => Df t (xh t, yh t)) S :=
    hDfc.comp_continuousOn (continuousOn_id.prodMk hpc)
  have hDgp : ContinuousOn (fun t => Dg t (xh t, yh t)) S :=
    hDgc.comp_continuousOn (continuousOn_id.prodMk hpc)
  set a : ℝ → E →L[ℝ] ℝ := fun t => (Df t (xh t, yh t)).comp (ContinuousLinearMap.inl ℝ E F)
    with hadef
  set A : ℝ → E →L[ℝ] E := fun t => (Dg t (xh t, yh t)).comp (ContinuousLinearMap.inl ℝ E F)
    with hAdef
  set b : ℝ → F →L[ℝ] ℝ := fun t => (Df t (xh t, yh t)).comp (ContinuousLinearMap.inr ℝ E F)
    with hbdef
  set B : ℝ → F →L[ℝ] E := fun t => (Dg t (xh t, yh t)).comp (ContinuousLinearMap.inr ℝ E F)
    with hBdef
  have hsplitf : ∀ t (u : E) (v : F), Df t (xh t, yh t) (u, v) = a t u + b t v := by
    intro t u v
    rw [hadef, hbdef]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hsplitg : ∀ t (u : E) (v : F), Dg t (xh t, yh t) (u, v) = A t u + B t v := by
    intro t u v
    rw [hAdef, hBdef]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have ha : ContinuousOn a S := hDfp.clm_comp continuousOn_const
  have hA : ContinuousOn A S := hDgp.clm_comp continuousOn_const
  have hb : ContinuousOn b S := hDfp.clm_comp continuousOn_const
  have hB : ContinuousOn B S := hDgp.clm_comp continuousOn_const
  obtain ⟨Λ, Λ', hΛT, hΛc, hΛ'c, hΛd, hΛkey⟩ := fritzJohn_costate_operator hT ha hA
  -- the gradient variations
  set V : ℝ → (ℝ × E) →L[ℝ] F := fun t =>
    ContinuousLinearMap.smulRightL ℝ (ℝ × E) F (ContinuousLinearMap.fst ℝ ℝ E)
      ((toDual ℝ F).symm (b t)) + (ContinuousLinearMap.adjoint (B t)).comp (Λ t) with hVdef
  have hV : ContinuousOn V S :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) F
      (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp_continuousOn
        ((toDual ℝ F).symm.continuous.comp_continuousOn hb)).add
    ((((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := E)).continuous.comp_continuousOn
      hB)).clm_comp hΛc)
  have hVinner : ∀ t (ℓ : ℝ × E) (w : F),
      inner ℝ (V t ℓ) w = ℓ.1 * b t w + inner ℝ (Λ t ℓ) (B t w) := by
    intro t ℓ w
    simp [hVdef, inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      toDual_symm_apply]
  -- the augmented system `z = (w, x)`, `ẇ = f`, `ẋ = g`
  set Lp : (ℝ × E) × F →L[ℝ] E × F :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ (ℝ × E) F)).prod
      (ContinuousLinearMap.snd ℝ (ℝ × E) F) with hLp
  set G : ℝ → (ℝ × E) × F → ℝ × E := fun t q => (f t q.1.2 q.2, g t q.1.2 q.2) with hGdef
  set DG : ℝ → (ℝ × E) × F → ((ℝ × E) × F →L[ℝ] ℝ × E) := fun t q =>
    ((Df t (q.1.2, q.2)).comp Lp).prod ((Dg t (q.1.2, q.2)).comp Lp) with hDGdef
  have hLq : ∀ q : (ℝ × E) × F, Lp q = (q.1.2, q.2) := fun q => rfl
  have hG : ∀ t q, HasFDerivAt (G t) (DG t q) q := fun t q => by
    have h1 := (hfd t (Lp q)).comp q Lp.hasFDerivAt
    have h2 := (hgd t (Lp q)).comp q Lp.hasFDerivAt
    rw [hLq] at h1 h2
    exact h1.prodMk h2
  have hm : Continuous fun q : ℝ × ((ℝ × E) × F) => (q.1, (q.2.1.2, q.2.2)) := by fun_prop
  have hGc : Continuous fun q : ℝ × ((ℝ × E) × F) => G q.1 q.2 :=
    (hfc.comp hm).prodMk (hgc.comp hm)
  have hDGc : Continuous fun q : ℝ × ((ℝ × E) × F) => DG q.1 q.2 :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      (((hDfc.comp hm).clm_comp continuous_const).prodMk ((hDgc.comp hm).clm_comp
        continuous_const))
  -- the reference augmented path
  set c : ℝ → ℝ := fun t => (projIcc 0 t1 hT t : ℝ) with hcdef
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ t, c t ∈ S := fun t => (projIcc 0 t1 hT t).2
  have hct : ∀ t ∈ S, c t = t := fun t ht => by simp [hcdef, projIcc_of_mem hT ht]
  have hfp : ContinuousOn (fun t => f t (xh t) (yh t)) S :=
    hfc.comp_continuousOn (continuousOn_id.prodMk hpc)
  set φ : ℝ → ℝ := fun s => f (c s) (xh (c s)) (yh (c s)) with hφdef
  have hφc : Continuous φ := hfp.comp_continuous hcc hcm
  set zh : ℝ → ℝ × E := fun t => (∫ s in (0 : ℝ)..t, φ s, xh t) with hzhdef
  have hzh : ∀ t ∈ S, HasDerivWithinAt zh (G t (zh t, yh t)) S t := by
    intro t ht
    have h := ((hφc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := S)).prodMk
      (hxd t ht)
    refine h.congr_deriv ?_
    simp only [hGdef, hzhdef, hφdef, hct t ht]
  have hW : finiteHorizon_W f t1 xh yh = (zh t1).1 := by
    simp only [finiteHorizon_W, hzhdef]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    simp only [hφdef, hct s hs]
  obtain ⟨sol, Ξ, hΞ0, hΞ, hev, hsol0, hstrict⟩ :=
    sensitivity_hasStrictFDerivAt (P := ℝ × E) hG hGc hDGc hT hzh hyc hV
  -- the Gram identity `⟨ℓ, Q e⟩ = ∫ ⟪V ℓ, V e⟫`
  have hDGe : ∀ t (e : ℝ × E) (v : F), DG t (zh t, yh t) (Ξ t e, v) =
      (a t (Ξ t e).2 + b t v, A t (Ξ t e).2 + B t v) := by
    intro t e v
    rw [← hsplitf, ← hsplitg]
    rfl
  have hpair : ∀ ℓ e : ℝ × E, ℓ.1 * (Ξ t1 e).1 + inner ℝ ℓ.2 (Ξ t1 e).2 =
      ∫ t in (0 : ℝ)..t1, inner ℝ (V t ℓ) (V t e) := by
    intro ℓ e
    have hΞe : ∀ t ∈ S, HasDerivWithinAt (fun t => Ξ t e)
        (DG t (zh t, yh t) (Ξ t e, V t e)) S t := fun t ht => by
      simpa using (hΞ t ht).clm_apply (hasDerivWithinAt_const t S e)
    have hΛℓ : ∀ t ∈ S, HasDerivWithinAt (fun t => Λ t ℓ) (Λ' t ℓ) S t := fun t ht => by
      simpa using (hΛd t ht).clm_apply (hasDerivWithinAt_const t S ℓ)
    have hφ2 : ∀ t ∈ S, HasDerivWithinAt
        (fun t => ℓ.1 * (Ξ t e).1 + inner ℝ (Λ t ℓ) (Ξ t e).2)
        (inner ℝ (V t ℓ) (V t e)) S t := by
      intro t ht
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt t
        (hΞe t ht)).const_mul ℓ.1
      have h2 := (hΛℓ t ht).inner ℝ
        ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt t (hΞe t ht))
      refine (h1.add h2).congr_deriv ?_
      simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        hDGe, hVinner, inner_add_right, hΛkey t ht]
      ring
    have hcont : ContinuousOn (fun t => ℓ.1 * (Ξ t e).1 + inner ℝ (Λ t ℓ) (Ξ t e).2) S :=
      fun t ht => (hφ2 t ht).continuousWithinAt
    have hint : IntervalIntegrable (fun t => inner ℝ (V t ℓ) (V t e)) volume 0 t1 :=
      ((hV.clm_apply continuousOn_const).inner
        (hV.clm_apply continuousOn_const)).intervalIntegrable_of_Icc hT
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcont
      (fun t ht => ((hφ2 t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) hint
    rw [h, hΛT, hΞ0]
    simp
  by_cases hsurj : (Ξ t1).range = ⊤
  · -- `Q` onto: a continuous competitor with the same endpoint and a higher payoff
    exfalso
    obtain ⟨Bv0, hBv0⟩ := (isCompact_Icc : IsCompact S).exists_bound_of_continuousOn (f := V) hV
    set Bv := max Bv0 0 with hBvdef
    have hBv : 0 ≤ Bv := le_max_right _ _
    have hVe : ∀ t ∈ S, ∀ ε : ℝ × E, ‖V t ε‖ ≤ Bv * ‖ε‖ := fun t ht ε =>
      ((V t).le_opNorm ε).trans
        (mul_le_mul_of_nonneg_right ((hBv0 t ht).trans (le_max_left _ _)) (norm_nonneg ε))
    have hU : ∀ᶠ ε : ℝ × E in 𝓝 0, ‖ε‖ < r / (Bv + 1) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × E) (by positivity : 0 < r / (Bv + 1))]
        with ε hε
      rwa [mem_ball_zero_iff] at hε
    have himg := image_mem_map (m := fun ε => sol ε t1) (hev.and hU)
    rw [hstrict.map_nhds_eq_of_surj hsurj, hsol0 t1 ⟨hT, le_rfl⟩] at himg
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 himg
    have hq : ((zh t1).1 + ρ / 2, (zh t1).2) ∈ ball (zh t1) ρ := by
      rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (half_pos hρ)]
      exact max_lt (half_lt_self hρ) hρ
    obtain ⟨ε, ⟨⟨hε0, hεd⟩, hεr⟩, hεq⟩ := hρsub hq
    have hεq' : sol ε t1 = ((zh t1).1 + ρ / 2, (zh t1).2) := hεq
    set x : ℝ → E := fun t => (sol ε t).2 with hxdef
    set y : ℝ → F := fun t => yh t + V t ε with hydef
    have hyc' : ContinuousOn y S := hyc.add (hV.clm_apply continuousOn_const)
    have hsx : ∀ t ∈ S, HasDerivWithinAt x (g t (x t) (y t)) S t := fun t ht =>
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt t (hεd t ht)
    have hsw : ∀ t ∈ S, HasDerivWithinAt (fun t => (sol ε t).1) (f t (x t) (y t)) S t :=
      fun t ht => (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt t (hεd t ht)
    have hxc' : ContinuousOn x S := fun t ht => (hsx t ht).continuousWithinAt
    have hadm : finiteHorizon_AdmissibleFixed g Y x0 x1 t1 x y := by
      refine ⟨⟨?_, hsx, fun t ht => hball t ht ?_⟩, ?_⟩
      · rw [hxdef]
        simp only [hε0, hzhdef, hx0]
      · rw [mem_ball, dist_eq_norm, hydef, add_sub_cancel_left]
        have h1 := hVe t ht ε
        have h2 : Bv * ‖ε‖ < r := by
          have h3 : ‖ε‖ * (Bv + 1) < r := (lt_div_iff₀ (by positivity)).1 hεr
          nlinarith [norm_nonneg ε]
        linarith
      · rw [hxdef]
        simp only [hεq', hzhdef, hx1]
    have hWx : finiteHorizon_W f t1 x y = (zh t1).1 + ρ / 2 := by
      have hcw : ContinuousOn (fun t => (sol ε t).1) S := fun t ht => (hsw t ht).continuousWithinAt
      have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcw
        (fun t ht => ((hsw t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
        ((hfc.comp_continuousOn
          (continuousOn_id.prodMk (hxc'.prodMk hyc'))).intervalIntegrable_of_Icc hT)
      rw [finiteHorizon_W, h, hεq', hε0]
      simp [hzhdef]
    have := hopt x y hadm hyc'
    rw [hWx, hW] at this
    linarith
  -- `Q` not onto: a nonzero `ℓ = (λ₀, ν)` annihilates its range
  obtain ⟨φl, hφ0, hφker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hsurj)
  set lam0 : ℝ := φl (1, 0) with hlam0
  set ν : E := (toDual ℝ E).symm (LinearMap.toContinuousLinearMap (φl ∘ₗ LinearMap.inr ℝ ℝ E))
    with hν
  have hφrep : ∀ w : ℝ × E, φl w = lam0 * w.1 + inner ℝ ν w.2 := by
    intro w
    rw [hν, toDual_symm_apply]
    have hw : w = w.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), w.2) := by ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, smul_eq_mul, hlam0]
    simp [mul_comm]
  set ℓ : ℝ × E := (lam0, ν) with hℓdef
  have hℓ : ℓ ≠ 0 := by
    intro h0
    apply hφ0
    refine LinearMap.ext fun w => ?_
    rw [hφrep, LinearMap.zero_apply]
    have h1 : lam0 = 0 := congrArg Prod.fst h0
    have h2 : ν = 0 := congrArg Prod.snd h0
    rw [h1, h2, zero_mul, inner_zero_left, add_zero]
  have hann : ∫ t in (0 : ℝ)..t1, inner ℝ (V t ℓ) (V t ℓ) = 0 := by
    rw [← hpair ℓ ℓ]
    have h := hφker (LinearMap.mem_range_self (Ξ t1 : (ℝ × E) →ₗ[ℝ] (ℝ × E)) ℓ)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hφrep] at h
    exact h
  have hV0 : ∀ t ∈ S, V t ℓ = 0 := by
    have h := variational_eq_zero_of_integral_sq ht1 (h := fun t => ‖V t ℓ‖)
      (hV.clm_apply continuousOn_const).norm
      ((intervalIntegral.integral_congr fun t _ =>
          (real_inner_self_eq_norm_mul_norm (V t ℓ)).symm).trans hann)
    exact fun t ht => norm_eq_zero.1 (h t ht)
  -- normalise `λ₀ ∈ {0, 1}`
  obtain ⟨ℓ', hℓ'V, hℓ'01, hℓ'nt⟩ : ∃ ℓ' : ℝ × E, (∀ t ∈ S, V t ℓ' = 0) ∧
      (ℓ'.1 = 0 ∨ ℓ'.1 = 1) ∧ (ℓ'.1 = 1 ∨ ℓ'.2 ≠ 0) := by
    by_cases h0 : lam0 = 0
    · refine ⟨ℓ, hV0, Or.inl h0, Or.inr fun h2 => hℓ ?_⟩
      exact Prod.ext h0 h2
    · refine ⟨lam0⁻¹ • ℓ, fun t ht => by rw [map_smul, hV0 t ht, smul_zero], Or.inr ?_,
        Or.inl ?_⟩ <;>
      · rw [Prod.smul_fst, smul_eq_mul, hℓdef]
        exact inv_mul_cancel₀ h0
  obtain ⟨L, L', hL'c, hLd, hLeq⟩ := sensitivity_globalize hT (l := fun t => Λ t ℓ')
    (l' := fun t => Λ' t ℓ')
    (fun t ht => by simpa using (hΛd t ht).clm_apply (hasDerivWithinAt_const t S ℓ'))
    (hΛ'c.clm_apply continuousOn_const)
  refine ⟨ℓ'.1, L, L', hℓ'01, ?_, hL'c, hLd, fun t ht v => ?_, fun t ht u => ?_⟩
  · rcases hℓ'nt with h | h
    · exact Or.inl h
    · right
      rw [(hLeq t1 ⟨hT, le_rfl⟩).1, hΛT]
      exact h
  · rw [(hLeq t ht).1, hsplitf, hsplitg, map_zero, map_zero, zero_add, zero_add]
    have h := hVinner t ℓ' v
    rw [hℓ'V t ht, inner_zero_left] at h
    exact h.symm
  · rw [(hLeq t ht).1, (hLeq t ht).2, hsplitf, hsplitg, map_zero, map_zero, add_zero, add_zero,
      hΛkey t ht, neg_neg]

/-- Non-vacuity of `fritzJohn_C1` (scalar case): the book's `C¹` notion `variational_C1`
gives it with `Df(t, x, y)(u, v) = f_x u + f_y v`. -/
theorem fritzJohn_C1_of_variational {f fx fy : ℝ → ℝ → ℝ → ℝ} (hf : variational_C1 f fx fy) :
    fritzJohn_C1 f (fun t p => fx t p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy t p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  refine ⟨fun t p => variational_hasFDerivAt hf t p.1 p.2, hf.2.2.1, ?_⟩
  exact (hf.2.2.2.1.smul continuous_const).add (hf.2.2.2.2.smul continuous_const)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Non-vacuity of `fritzJohn_C1` (the hypothesis of Theorem 7.6): a function `C¹` in
`(t, x, y)` satisfies it with `Df(t, p) = D f(t, p) ∘ inr`. -/
theorem fritzJohn_C1_of_contDiff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → E → F → W} (hf : ContDiff ℝ 1 (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)) :
    fritzJohn_C1 f (fun t p => (fderiv ℝ (fun p : ℝ × E × F => f p.1 p.2.1 p.2.2) (t, p)).comp
      (ContinuousLinearMap.inr ℝ ℝ (E × F))) := by
  refine ⟨fun t p => ?_, hf.continuous, ?_⟩
  · exact ((hf.differentiable one_ne_zero (t, p)).hasFDerivAt).comp p
      (hasFDerivAt_prodMk_right t p)
  · exact (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const

/-- **Theorem 7.6 corrected** (Acemoglu, MS p. 272; Exercise 7.10): every optimal uniformly
interior continuous control of the vector fixed-endpoint problem (7.21)–(7.23) with `C¹` data
satisfies the multiplier form `theorem_7_6_conclusion`. -/
theorem theorem_7_6_statement_holds : theorem_7_6_statement := by
  intro E F _ _ _ _ _ _ f g Y x0 x1 t1 xh yh hf hg ht1 had hyc hint hopt
  have hf1 := fritzJohn_C1_of_contDiff hf
  have hg1 := fritzJohn_C1_of_contDiff hg
  obtain ⟨lam0, lam, lam', h01, hnt, hc, hd, hy, hx⟩ :=
    fritzJohn_fixedEndpoint hf1 hg1 ht1 had hyc hint hopt
  refine ⟨lam0, lam, lam', h01, ?_, hc, hd, fun t ht => ?_, fun t ht u => ?_⟩
  · rcases hnt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨t1, ⟨ht1.le, le_rfl⟩, h⟩
  · have hfv := (hf1.1 t (xh t, yh t)).comp (yh t) (hasFDerivAt_prodMk_right (xh t) (yh t))
    have hgv := (hg1.1 t (xh t, yh t)).comp (yh t) (hasFDerivAt_prodMk_right (xh t) (yh t))
    have h : HasFDerivAt (fun v => lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v))
        (lam0 • (_ : F →L[ℝ] ℝ) + (innerSL ℝ (lam t)).comp (_ : F →L[ℝ] E)) (yh t) :=
      (hfv.const_mul lam0).add ((innerSL ℝ (lam t)).hasFDerivAt.comp (yh t) hgv)
    rw [h.fderiv]
    ext v
    have := hy t ht v
    simpa using this
  · have hfu := (hf1.1 t (xh t, yh t)).comp (xh t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (xh t) (yh t))
    have hgu := (hg1.1 t (xh t, yh t)).comp (xh t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (xh t) (yh t))
    have h : HasFDerivAt (fun w => lam0 * f t w (yh t) + inner ℝ (lam t) (g t w (yh t)))
        (lam0 • (_ : E →L[ℝ] ℝ) + (innerSL ℝ (lam t)).comp (_ : E →L[ℝ] E)) (xh t) :=
      (hfu.const_mul lam0).add ((innerSL ℝ (lam t)).hasFDerivAt.comp (xh t) hgu)
    rw [h.fderiv]
    have := hx t ht u
    simpa using this

/-- **Theorem 7.2 corrected** (Acemoglu, MS p. 265; Exercise 7.5): every optimal uniformly
interior continuous control of the scalar fixed-endpoint problem (7.11) satisfies
`theorem_7_2_conclusion` (`λ₀ ∈ {0, 1}`, `λ₀ = 1` or `λ ≢ 0`, (7.9) and (7.10) with `λ₀`). -/
theorem theorem_7_2_statement_holds : theorem_7_2_statement := by
  intro f g fx fy gx gy Y x0 x1 t1 xh yh hf hg ht1 had hyc hint hopt
  obtain ⟨lam0, lam, lam', h01, hnt, hc, hd, hy, hx⟩ :=
    fritzJohn_fixedEndpoint (fritzJohn_C1_of_variational hf) (fritzJohn_C1_of_variational hg)
      ht1 had hyc hint hopt
  refine ⟨lam0, lam, lam', h01, ?_, hc, hd, fun t ht => ?_, fun t ht => ?_⟩
  · rcases hnt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨t1, ⟨ht1.le, le_rfl⟩, h⟩
  · have := hy t ht 1
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      finiteHorizon_inner_real] at this
    linarith
  · have := hx t ht 1
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      finiteHorizon_inner_real] at this
    linarith

end FritzJohn

end Acemoglu.OptimalControl
