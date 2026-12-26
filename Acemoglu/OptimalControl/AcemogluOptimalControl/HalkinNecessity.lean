/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.FritzJohn
import AcemogluOptimalControl.InfHorizonNecessity

/-! # Halkin's infinite-horizon necessary conditions: corrected Theorem 7.9 proved

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.9 (MS p. 276), corrected with the
abnormal multiplier (Halkin 1974; `InfHorizonMaxPrincipleMult`, correction 15).

* `halkin_state_C1`: along an admissible pair with continuous control the state is `C¹` on
  `[0, T]` (the countable exceptional set of `InfHorizonAdmissible` is removable).
* `halkin_restrict`: an optimal infinite-horizon pair (optimal among *all* admissible pairs, the
  project's notion `InfHorizonOptimal`, a finite improper integral) is optimal on `[0, T]` among
  continuous-control competitors with the endpoint `x(T) = x̂(T)` fixed (glue the competitor
  with the tail of `x̂`).
* `halkin_linear_unique`: uniqueness for the scalar linear costate equation.
* `theorem_7_9_multiplier`: Halkin's theorem without the maximum condition. For each `T` the
  fixed-endpoint Theorem 7.2 (`theorem_7_2_statement_holds`) gives `(λ₀ᵀ, λᵀ)`; the costate is
  linear in `(λ₀ᵀ, λᵀ(0))`, so after normalising `‖(λ₀ᵀ, λᵀ(0))‖ = 1` the sets of admissible
  normalised multipliers on `[0, n]` are a decreasing sequence of nonempty compact sets, and a
  point of their intersection gives `λ₀ ≥ 0`, `(λ₀, λ(0)) ≠ 0`, `λ₀ f_y + λ g_y = 0` and
  `λ̇ = −(λ₀ f_x + λ g_x)` on `[0, ∞)`.
* `theorem_7_9_concave`: the full `InfHorizonMaxPrincipleMult` (with the maximum condition)
  when `f` is concave and `g` affine in the control.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory Acemoglu.DifferentialEquations

section HalkinNecessity

variable {f g fx fy gx gy : ℝ → ℝ → ℝ → ℝ} {x0 x1 : ℝ} {xh yh : ℝ → ℝ}

/-- Along an admissible pair from `(0, x₀)` with continuous control, the state has the one-sided
derivative `g(t, x̂, ŷ)` at every point of `[0, T]`. -/
theorem halkin_state_C1 (hg : variational_C1 g gx gy)
    (hh : InfHorizonAdmissible f g 0 x0 x1 xh yh) (hy : Continuous yh) {T : ℝ} :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt xh (g t (xh t) (yh t)) (Icc 0 T) t := by
  obtain ⟨S, hSc, hSd⟩ := hh.deriv
  have hcl : Continuous fun t : ℝ => max t 0 := by fun_prop
  have hclm : ∀ t, max t 0 ∈ Ici (0 : ℝ) := fun t => mem_Ici.2 (le_max_right _ _)
  have hxc : Continuous fun t => xh (max t 0) := hh.cont.comp_continuous hcl hclm
  set G : ℝ → ℝ := fun t => g (max t 0) (xh (max t 0)) (yh (max t 0)) with hGdef
  have hGc : Continuous G :=
    hg.2.2.1.comp (hcl.prodMk (hxc.prodMk (hy.comp hcl)))
  have hGt : ∀ t, 0 ≤ t → G t = g t (xh t) (yh t) := fun t ht => by
    simp only [hGdef, max_eq_left ht]
  have heq : ∀ t ∈ Icc 0 T, xh t = x0 + ∫ s in (0 : ℝ)..t, G s := by
    intro t ht
    have h := integral_eq_of_hasDerivAt_off_countable_of_le xh G ht.1 hSc
      (hh.cont.mono Icc_subset_Ici_self) (fun s hs => by
        rw [hGt s hs.1.1.le]
        exact hSd s hs.1.1 hs.2) (hGc.intervalIntegrable _ _)
    rw [h, hh.init]
    ring
  intro t ht
  have hd := ((hGc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x0).hasDerivWithinAt
    (s := Icc 0 T)
  rw [hGt t ht.1] at hd
  exact hd.congr (fun s hs => heq s hs) (heq t ht)

/-- **Restriction to a finite horizon**: an optimal pair of the infinite-horizon problem, with
continuous control, is optimal on `[0, T]` among pairs with continuous controls and the fixed
endpoint `x(T) = x̂(T)`. -/
theorem halkin_restrict (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hopt : InfHorizonOptimal f g 0 x0 x1 xh yh) (hy : Continuous yh) {T : ℝ} (hT : 0 ≤ T) :
    finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 (xh T) T xh yh ∧
      ∀ x y, finiteHorizon_AdmissibleFixed g (fun _ => univ) x0 (xh T) T x y →
        ContinuousOn y (Icc 0 T) → finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh := by
  classical
  have hh := hopt.1
  refine ⟨⟨⟨hh.init, halkin_state_C1 hg hh hy, fun _ _ => mem_univ _⟩, rfl⟩,
    fun x y hxy hyc => ?_⟩
  obtain ⟨⟨hx0, hxd, -⟩, hxT⟩ := hxy
  set I := Icc (0 : ℝ) T with hIdef
  have hxc : ContinuousOn x I := fun t ht => (hxd t ht).continuousWithinAt
  have hxhc : ContinuousOn xh I := hh.cont.mono Icc_subset_Ici_self
  set X : ℝ → ℝ := fun t => if t ∈ I then x t else xh t with hXdef
  set Yc : ℝ → ℝ := fun t => if t ∈ I then y t else yh t with hYdef
  -- the integrands differ from those of `(x̂, ŷ)` by an integrable function supported on `[0, T]`
  have hsplit : ∀ φ : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1 p.2.2) →
      (fun t => φ t (X t) (Yc t)) = fun t => φ t (xh t) (yh t) +
        I.indicator (fun t => φ t (x t) (y t) - φ t (xh t) (yh t)) t := by
    intro φ _
    funext t
    by_cases ht : t ∈ I <;> simp [hXdef, hYdef, ht]
  have hdiff_int : ∀ φ : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1 p.2.2) →
      ∀ a b : ℝ, IntervalIntegrable
        (I.indicator fun t => φ t (x t) (y t) - φ t (xh t) (yh t)) volume a b := by
    intro φ hφ a b
    have hon : IntegrableOn (fun t => φ t (x t) (y t) - φ t (xh t) (yh t)) I volume :=
      ((variational_continuousOn_comp hφ hxc hyc).sub (variational_continuousOn_comp hφ hxhc
        hy.continuousOn)).integrableOn_Icc
    exact (hon.integrable_indicator measurableSet_Icc).intervalIntegrable
  have hint : ∀ φ : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1 p.2.2) →
      (∀ T', IntervalIntegrable (fun t => φ t (xh t) (yh t)) volume 0 T') →
      ∀ T', IntervalIntegrable (fun t => φ t (X t) (Yc t)) volume 0 T' := by
    intro φ hφ hφh T'
    rw [hsplit φ hφ]
    exact (hφh T').add (hdiff_int φ hφ 0 T')
  have hind : ∀ T', T ≤ T' → ∫ t in (0 : ℝ)..T',
      I.indicator (fun t => f t (x t) (y t) - f t (xh t) (yh t)) t =
      finiteHorizon_W f T x y - finiteHorizon_W f T xh yh := by
    intro T' hT'
    rw [← intervalIntegral.integral_add_adjacent_intervals (hdiff_int f hf.2.2.1 0 T)
      (hdiff_int f hf.2.2.1 T T')]
    have h1 : ∫ t in (0 : ℝ)..T, I.indicator
        (fun t => f t (x t) (y t) - f t (xh t) (yh t)) t =
        ∫ t in (0 : ℝ)..T, (f t (x t) (y t) - f t (xh t) (yh t)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hT] at ht
        exact indicator_of_mem ht _
    have h2 : ∫ t in T..T', I.indicator
        (fun t => f t (x t) (y t) - f t (xh t) (yh t)) t = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Eventually.of_forall fun t ht => ?_)]
      · simp
      rw [uIoc_of_le hT'] at ht
      exact indicator_of_notMem (fun h => by linarith [h.2, ht.1]) _
    rw [h1, h2, add_zero, intervalIntegral.integral_sub
      ((variational_continuousOn_comp hf.2.2.1 hxc hyc).intervalIntegrable_of_Icc hT)
      ((variational_continuousOn_comp hf.2.2.1 hxhc hy.continuousOn).intervalIntegrable_of_Icc
        hT)]
    rfl
  -- the glued pair is admissible
  obtain ⟨S, hSc, hSd⟩ := hh.deriv
  have hXT : ∀ t, T < t → X t = xh t := fun t ht => by
    simp [hXdef, hIdef, not_le.2 ht]
  have hYT : ∀ t, T < t → Yc t = yh t := fun t ht => by
    simp [hYdef, hIdef, not_le.2 ht]
  have hadm : InfHorizonAdmissible f g 0 x0 x1 X Yc := by
    refine ⟨?_, ?_, ⟨S ∪ {T}, hSc.union (countable_singleton T), fun t ht hts => ?_⟩, ?_,
      hint f hf.2.2.1 hh.intf, hint g hg.2.2.1 hh.intg, ?_⟩
    · simp [hXdef, hIdef, hT, hx0]
    · have hIci : Ici (0 : ℝ) = I ∪ Ici T := by
        ext t; simp only [mem_Ici, mem_union, hIdef, mem_Icc]
        constructor
        · intro h; by_cases h' : t ≤ T
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (le_of_lt (not_le.1 h'))
        · rintro (h | h)
          · exact h.1
          · linarith
      rw [hIci]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
      · exact hxc.congr fun t ht => by simp [hXdef, ht]
      · refine (hh.cont.mono (Ici_subset_Ici.2 hT)).congr fun t ht => ?_
        rcases (mem_Ici.1 ht).eq_or_lt with h | h
        · subst h
          simp [hXdef, hIdef, hT, hxT]
        · exact hXT t h
    · simp only [mem_union, mem_singleton_iff, not_or] at hts
      rcases lt_or_gt_of_ne hts.2 with hlt | hgt
      · have hev : X =ᶠ[𝓝 t] x := Filter.eventually_of_mem (Ioo_mem_nhds ht hlt) fun s hs => by
          simp [hXdef, hIdef, hs.1.le, hs.2.le]
        have hxt : HasDerivAt x (g t (x t) (y t)) t :=
          (hxd t ⟨ht.le, hlt.le⟩).hasDerivAt (Icc_mem_nhds ht hlt)
        have hXt : X t = x t := by simp [hXdef, hIdef, ht.le, hlt.le]
        have hYt : Yc t = y t := by simp [hYdef, hIdef, ht.le, hlt.le]
        rw [hXt, hYt]
        exact hxt.congr_of_eventuallyEq hev
      · have hev : X =ᶠ[𝓝 t] xh := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs =>
          hXT s hs
        rw [hXT t hgt, hYT t hgt]
        exact (hSd t ht hts.1).congr_of_eventuallyEq hev
    · intro ε hε
      filter_upwards [hh.limGe ε hε, eventually_gt_atTop T] with t h1 h2
      rw [hXT t h2]
      exact h1
    · refine ⟨infHorizonPayoff f 0 xh yh + (finiteHorizon_W f T x y - finiteHorizon_W f T xh yh),
        ?_⟩
      refine (hh.tendsto_payoff.add_const _).congr' ?_
      filter_upwards [eventually_ge_atTop T] with T' hT'
      rw [hsplit f hf.2.2.1, intervalIntegral.integral_add (hh.intf T')
        (hdiff_int f hf.2.2.1 0 T'), hind T' hT']
  -- compare payoffs
  have hpay : infHorizonPayoff f 0 X Yc = infHorizonPayoff f 0 xh yh +
      (finiteHorizon_W f T x y - finiteHorizon_W f T xh yh) := by
    refine infHorizonPayoff_eq_of_tendsto ((hh.tendsto_payoff.add_const _).congr' ?_)
    filter_upwards [eventually_ge_atTop T] with T' hT'
    rw [hsplit f hf.2.2.1, intervalIntegral.integral_add (hh.intf T')
      (hdiff_int f hf.2.2.1 0 T'), hind T' hT']
  have := hopt.2 X Yc hadm
  linarith

/-- Uniqueness for the scalar linear equation `δ̇ = a(t) δ` on `[0, T]` with `δ(0) = 0`
(Grönwall). -/
theorem halkin_linear_unique {a δ : ℝ → ℝ} {T : ℝ} (ha : ContinuousOn a (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt δ (a t * δ t) (Icc 0 T) t) (h0 : δ 0 = 0) :
    ∀ t ∈ Icc 0 T, δ t = 0 := by
  obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  set K := max K0 0
  have hbd := existUniq_norm_sub_le_right (c := 0) (b := T) (x₀ := 0) (α := δ)
    (v := fun t => a t * δ t) (K := K) (M := 0) hd h0 fun t ht => by
      rw [sub_zero, add_zero, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hK0 t ht).trans (le_max_left _ _)) (norm_nonneg _)
  intro t ht
  have h := hbd t ht
  rw [sub_zero, variational_gronwallBound_linear, zero_mul] at h
  exact norm_le_zero_iff.1 h

/-- **Theorem 7.9 corrected, without the maximum condition** (Halkin 1974; Acemoglu, MS
p. 276). Let `f, g` be `C¹` (`variational_C1`) and `(x̂, ŷ)` optimal for the infinite-horizon
problem from `(0, x₀)` (`InfHorizonOptimal`), with `ŷ` continuous. Then there are `λ₀ ≥ 0` and
a costate `λ`, with `(λ₀, λ(0)) ≠ 0`, such that `λ₀ f_y + λ g_y = 0` and
`λ̇ = −(λ₀ f_x + λ g_x)` along `(x̂, ŷ)` for all `t ≥ 0`. -/
theorem theorem_7_9_multiplier (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hopt : InfHorizonOptimal f g 0 x0 x1 xh yh) (hy : Continuous yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → ℝ), 0 ≤ lam0 ∧ (lam0 ≠ 0 ∨ lam 0 ≠ 0) ∧
      (∀ t, 0 ≤ t → lam0 * fy t (xh t) (yh t) + lam t * gy t (xh t) (yh t) = 0) ∧
      (∀ t, 0 ≤ t →
        HasDerivAt lam (-(lam0 * fx t (xh t) (yh t) + lam t * gx t (xh t) (yh t))) t) := by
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
  set Stat : ℝ → ℝ × ℝ → ℝ := fun t p =>
    p.1 * fy t (xh t) (yh t) + (p.2 * φ t + p.1 * ψ t) * gy t (xh t) (yh t) with hStat
  have hStatc : ∀ t, Continuous (Stat t) := fun t => by
    simp only [hStat]
    fun_prop
  -- the normalised multipliers admissible on `[0, n + 1]`
  set Kn : ℕ → Set (ℝ × ℝ) := fun n => {p | ‖p‖ = 1} ∩ {p | 0 ≤ p.1} ∩
    ⋂ t ∈ Icc (0 : ℝ) (n + 1), {p | Stat t p = 0} with hKn
  have hKcl : ∀ n, IsClosed (Kn n) := fun n =>
    ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_fst)).inter
      (isClosed_biInter fun t _ => isClosed_eq (hStatc t) continuous_const)
  have hKmono : ∀ n, Kn (n + 1) ⊆ Kn n := by
    intro n p hp
    simp only [hKn, mem_inter_iff, mem_iInter₂, mem_ofPred_eq] at hp ⊢
    refine ⟨hp.1, fun t ht => hp.2 t ⟨ht.1, ht.2.trans ?_⟩⟩
    push_cast
    linarith
  have hKne : ∀ n, (Kn n).Nonempty := by
    intro n
    set T : ℝ := n + 1 with hTdef
    have hT : 0 < T := by positivity
    obtain ⟨hadm, hoptT⟩ := halkin_restrict hf hg hopt hy hT.le
    obtain ⟨lam0, lam, lam', h01, hnt, -, hld, h79, h710⟩ :=
      theorem_7_2_statement_holds f g fx fy gx gy (fun _ => univ) x0 (xh T) T xh yh hf hg hT
        hadm hy.continuousOn ⟨1, one_pos, fun _ _ => subset_univ _⟩ hoptT
    have hδd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => lam t - (lam 0 * φ t + lam0 * ψ t))
        (-A t * (lam t - (lam 0 * φ t + lam0 * ψ t))) (Icc 0 T) t := by
      intro t ht
      have hd := ((hld t).sub (((hφd t).const_mul (lam 0)).add ((hψd t).const_mul lam0)))
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [h710 t ht, hAt t ht.1, hBt t ht.1]
      ring
    have hrep : ∀ t ∈ Icc 0 T, lam t = lam 0 * φ t + lam0 * ψ t := by
      have h := halkin_linear_unique (T := T) hAc.neg.continuousOn hδd (by simp [hφ0, hψ0])
      exact fun t ht => sub_eq_zero.1 (h t ht)
    have hp0 : (lam0, lam 0) ≠ 0 := by
      intro h0
      have h1 : lam0 = 0 := congrArg Prod.fst h0
      have h2 : lam 0 = 0 := congrArg Prod.snd h0
      rcases hnt with h | ⟨t, ht, hne⟩
      · rw [h] at h1; exact one_ne_zero h1
      · apply hne
        rw [hrep t ht, h1, h2]
        ring
    have hN : 0 < ‖(lam0, lam 0)‖ := norm_pos_iff.2 hp0
    refine ⟨‖(lam0, lam 0)‖⁻¹ • (lam0, lam 0), ?_⟩
    simp only [hKn, mem_inter_iff, mem_iInter₂, mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, fun t ht => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
    · simp only [Prod.smul_fst, smul_eq_mul]
      rcases h01 with h | h <;> rw [h] <;> positivity
    · simp only [hStat, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h1 := h79 t ht
      rw [hrep t ht] at h1
      linear_combination ‖(lam0, lam 0)‖⁻¹ * h1
  have hK0 : IsCompact (Kn 0) :=
    (isCompact_sphere (0 : ℝ × ℝ) 1).of_isClosed_subset (hKcl 0) fun p hp => by
      simpa using hp.1.1
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Kn hKmono
    hKne hK0 hKcl
  simp only [mem_iInter, hKn, mem_inter_iff, mem_ofPred_eq] at hp
  refine ⟨p.1, fun t => p.2 * φ t + p.1 * ψ t, (hp 0).1.2, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 : p = 0 := Prod.ext hcon.1 (by simpa [hφ0, hψ0] using hcon.2)
    have h2 := (hp 0).1.1
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  · obtain ⟨n, hn⟩ := exists_nat_ge t
    have h := (hp n).2 t ⟨ht, by linarith⟩
    simpa [hStat] using h
  · have hd := ((hφd t).const_mul p.2).add ((hψd t).const_mul p.1)
    refine hd.congr_deriv ?_
    rw [hAt t ht, hBt t ht]
    ring

/-- **Theorem 7.9 corrected, full form** (`InfHorizonMaxPrincipleMult`, with the maximum
condition) when `f(t, x̂, ·)` is concave and `g(t, x̂, ·)` affine in the control: the maximum
condition then follows from `λ₀ f_y + λ g_y = 0` and `λ₀ ≥ 0`. -/
theorem theorem_7_9_concave (hf : variational_C1 f fx fy) (hg : variational_C1 g gx gy)
    (hopt : InfHorizonOptimal f g 0 x0 x1 xh yh) (hy : Continuous yh)
    (hfconc : ∀ t, 0 ≤ t → ConcaveOn ℝ univ (fun v => f t (xh t) v))
    (hgaff : ∀ t, 0 ≤ t → ∀ v, g t (xh t) v =
      g t (xh t) (yh t) + gy t (xh t) (yh t) * (v - yh t)) :
    InfHorizonMaxPrincipleMult f g fx fy gx gy 0 xh yh := by
  obtain ⟨lam0, lam, h0, hnt, h734, h735⟩ := theorem_7_9_multiplier hf hg hopt hy
  refine ⟨lam0, lam, h0, hnt, fun t ht v => ?_, h734, h735⟩
  have hc := DPExtensions.EulerTransversality.concave_tangent (hfconc t ht) (mem_univ (yh t))
    (mem_univ v) (hf.2.1 t (xh t) (yh t))
  have hst := h734 t ht
  rw [hgaff t ht v]
  have : lam0 * (f t (xh t) v - f t (xh t) (yh t) - fy t (xh t) (yh t) * (v - yh t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
  have heq : lam0 * fy t (xh t) (yh t) * (v - yh t) +
      lam t * gy t (xh t) (yh t) * (v - yh t) = 0 := by
    rw [← add_mul, hst, zero_mul]
  nlinarith

end HalkinNecessity

end Acemoglu.OptimalControl
