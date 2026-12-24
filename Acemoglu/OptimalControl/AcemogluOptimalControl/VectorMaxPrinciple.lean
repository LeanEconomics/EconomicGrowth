/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.ConeAttainment

/-! # The maximum principle: vector states, piecewise-continuous controls, terminal constraints

Acemoglu, *Introduction to Modern Economic Growth*, Theorems 7.1–7.3 and 7.6 (MS pp. 264–272),
in one general theorem. States live in a finite-dimensional inner product space `E`, controls in
a proper normed space `F` (e.g. `ℝᵐ`) and take values in an arbitrary set `Y(t)`; the optimal
control is piecewise continuous and optimal among piecewise-continuous competitors; the terminal
condition is `C x(t₁) = c` for any linear map `C` (`C = 1`: fixed endpoint; `C = 0`: free
endpoint; a projection: some components fixed, some free).

* `mayer_maxPrinciple`: the statement in Mayer form (no direction `e` of improvement can be
  attained at the terminal date).
* `PiecewiseAdmissible`: the book's admissible pairs with piecewise-continuous controls.
* `PiecewiseMaxPrinciple`: multiplier `λ₀`, continuous costate `λ`, `λ̇ = −D_x H` at every
  continuity point of `ŷ`, and the maximum condition at both one-sided limits of `ŷ`.
* `piecewise_maxPrinciple`: the general theorem, with `λ₀ ∈ {0, 1}`, `(λ₀, λ(t₁)) ≠ 0` and
  transversality `λ(t₁) ⊥ ker C`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory
open scoped NNReal

section VectorMaxPrinciple

/-- **The maximum principle in Mayer form.** `ż = G(t, z, u)` on `[0, T]`, reference `(ẑ, û)`
with `û` piecewise continuous, terminal observation `Θ z(T)` (`Θ` linear and onto) and a direction
`e`; suppose no admissible pair with piecewise-continuous control reaches `Θ ẑ(T) + τ e` with
`τ > 0`. Then there are `ℓ ≠ 0` with `ℓ e ≥ 0` and an adjoint path `p` with `p(T) = ℓ ∘ Θ`,
`ṗ = −p ∘ D_z G` at the continuity points of `û`, and `p(σ) G(σ, ẑ, v) ≤ p(σ) G(σ, ẑ, û(σ⁺))` for
every `σ ∈ [0, T)` and every `v` that is feasible just after `σ`. -/
theorem mayer_maxPrinciple {Z F V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [ProperSpace Z] [NormedAddCommGroup F] [ProperSpace F] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {G : ℝ → Z → F → Z}
    {DG : ℝ → Z → F → Z →L[ℝ] Z} (hG : Continuous fun p : ℝ × Z × F => G p.1 p.2.1 p.2.2)
    (hD : ∀ t z u, HasFDerivAt (fun z => G t z u) (DG t z u) z)
    (hDG : Continuous fun p : ℝ × Z × F => DG p.1 p.2.1 p.2.2) {T : ℝ} (hT : 0 ≤ T) {z0 : Z}
    {zh : ℝ → Z} {uh : ℝ → F} (hs : PiecewiseSolves G z0 T zh uh) (huh : PiecewiseCont uh 0 T)
    {Y : ℝ → Set F} (hY : ∀ t ∈ Icc 0 T, uh t ∈ Y t) (Θ : Z →L[ℝ] V) (e : V)
    (hopt : ∀ z u, PiecewiseCont u 0 T → PiecewiseSolves G z0 T z u →
      (∀ t ∈ Icc 0 T, u t ∈ Y t) → ∀ τ : ℝ, 0 < τ → Θ (z T) ≠ Θ (zh T) + τ • e) :
    ∃ (ℓ : V →L[ℝ] ℝ) (p : ℝ → Z →L[ℝ] ℝ), ℓ ≠ 0 ∧ 0 ≤ ℓ e ∧ ContinuousOn p (Icc 0 T) ∧
      p T = ℓ.comp Θ ∧ (∀ t ∈ Ioo 0 T, ContinuousAt uh t →
        HasDerivAt p (-(p t).comp (DG t (zh t) (uh t))) t) ∧
      ∀ σ ∈ Ico 0 T, ∀ r, Tendsto uh (𝓝[>] σ) (𝓝 r) → ∀ v, (∀ᶠ t in 𝓝[>] σ, v ∈ Y t) →
        p σ (G σ (zh σ) v) ≤ p σ (G σ (zh σ) r) := by
  classical
  obtain ⟨M, hMc, hMT, hMd⟩ := piecewise_adjoint_exists hT (piecewiseCont_field hDG hs.1 huh)
  set S : Set V := {s | ∃ σ ∈ Ico 0 T, ∃ r v, Tendsto uh (𝓝[>] σ) (𝓝 r) ∧
    (∀ᶠ t in 𝓝[>] σ, v ∈ Y t) ∧ s = Θ (M σ (G σ (zh σ) v - G σ (zh σ) r))} with hS
  have hfield : ∀ t ∈ Ioo 0 T, ContinuousAt uh t →
      ContinuousAt (fun t => DG t (zh t) (uh t)) t := fun t ht hc =>
    hDG.continuousAt.comp (continuousAt_id.prodMk
      (((hs.1 t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)).prodMk hc))
  rcases cone_separation_or_interior S e with ⟨ℓ, hℓ0, hℓe, hℓS⟩ | ⟨n, s, a, hsS, ha, hae, hsp⟩
  · have hcomp : Continuous fun L : Z →L[ℝ] Z => (ℓ.comp Θ).comp L := by fun_prop
    refine ⟨ℓ, fun t => (ℓ.comp Θ).comp (M t), hℓ0, hℓe, hcomp.comp_continuousOn hMc, ?_,
      fun t ht hc => ?_, fun σ hσ r hr v hv => ?_⟩
    · ext x; simp [hMT]
    · have h := (((ContinuousLinearMap.compL ℝ Z Z ℝ) (ℓ.comp Θ)).hasFDerivAt (x := M t)
        ).comp_hasDerivAt t (hMd t ht (hfield t ht hc))
      refine h.congr_deriv ?_
      ext x
      simp
    · have := hℓS _ ⟨σ, hσ, r, v, hr, hv, rfl⟩
      rw [map_sub, map_sub, map_sub, sub_nonpos] at this
      exact this
  · exfalso
    choose σ hσ r v hr hv hsdef using hsS
    -- move the needle times to distinct continuity points
    set σ' : ℝ → Fin n → ℝ := fun τ i => σ i + τ * ((i : ℕ) + 1) with hσ'
    have hσ'lim : ∀ i, Tendsto (fun τ => σ' τ i) (𝓝[>] 0) (𝓝[>] σ i) := by
      intro i
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun τ : ℝ => σ i + τ * ((i : ℕ) + 1)) (𝓝[>] 0)
            (𝓝 (σ i + 0 * ((i : ℕ) + 1))) :=
          (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        have hτ : 0 < τ := hτ
        change σ i < σ i + τ * ((i : ℕ) + 1)
        have : 0 < τ * ((i : ℕ) + 1) := by positivity
        linarith
    obtain ⟨⟨Sf, hSf⟩, -, -⟩ := huh.prod huh
    have huh' : ∀ t ∈ Ioo 0 T, t ∉ Sf → ContinuousAt uh t := fun t ht hts =>
      continuousAt_fst.comp (hSf t ht hts)
    have hgood : ∀ i, ∀ᶠ t in 𝓝[>] σ i, t ∈ Ioo 0 T ∧ ContinuousAt uh t := by
      intro i
      have h1 : ∀ᶠ t in 𝓝[>] σ i, t ∈ Ioo (σ i) T := Ioo_mem_nhdsGT (hσ i).2
      have h2 : ∀ᶠ t in 𝓝[>] σ i, t ∉ Sf := by
        have : ((Sf : Set ℝ) \ {σ i})ᶜ ∈ 𝓝 (σ i) :=
          (Sf.finite_toSet.subset sdiff_subset).isClosed.compl_mem_nhds (by simp)
        filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with t ht ht' hmem
        exact ht ⟨hmem, ne_of_gt ht'⟩
      filter_upwards [h1, h2] with t ht1 ht2
      have : t ∈ Ioo 0 T := ⟨(hσ i).1.trans_lt ht1.1, ht1.2⟩
      exact ⟨this, huh' t this ht2⟩
    have hYw : ∀ i, ∃ w > σ i, ∀ t ∈ Ioc (σ i) w, v i ∈ Y t := by
      intro i
      obtain ⟨w, hw, hwsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hv i)
      exact ⟨w, hw, fun t ht => hwsub ht⟩
    choose w hw hwY using hYw
    have hσw : ∀ i, ∀ᶠ t in 𝓝[>] σ i, t < w i := fun i =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hw i))
    have hinj : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Function.Injective (σ' τ) := by
      have : ∀ i j, ∀ᶠ τ in 𝓝[>] (0 : ℝ), σ' τ i = σ' τ j → i = j := by
        intro i j
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ _ => hij
        by_cases hσij : σ i = σ j
        · filter_upwards [self_mem_nhdsWithin] with τ hτ h
          have hτ : 0 < τ := hτ
          simp only [hσ', hσij, add_right_inj, mul_eq_mul_left_iff, hτ.ne', or_false,
            add_left_inj, Nat.cast_inj] at h
          exact Fin.ext h
        · have h1 := ((hσ'lim i).mono_right nhdsWithin_le_nhds).sub
            ((hσ'lim j).mono_right nhdsWithin_le_nhds)
          filter_upwards [h1.eventually_ne (sub_ne_zero.2 hσij)] with τ hτ h
          exact absurd (sub_eq_zero.2 h) hτ
      filter_upwards [eventually_all.2 fun i => eventually_all.2 (this i)] with τ hτ i j h
      exact hτ i j h
    set s' : ℝ → Fin n → V := fun τ i => Θ (M (σ' τ i)
      (G (σ' τ i) (zh (σ' τ i)) (v i) - G (σ' τ i) (zh (σ' τ i)) (uh (σ' τ i)))) with hs'
    have hs'lim : ∀ i, Tendsto (fun τ => s' τ i) (𝓝[>] 0) (𝓝 (s i)) := by
      intro i
      have hσI : σ i ∈ Icc 0 T := Ico_subset_Icc_self (hσ i)
      have hIcc : 𝓝[>] σ i ≤ 𝓝[Icc 0 T] σ i := nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsGT (hσ i).2) fun s hs' =>
          ⟨(hσ i).1.trans hs'.1.le, hs'.2.le⟩)
      have h1 : Tendsto M (𝓝[>] σ i) (𝓝 (M (σ i))) := (hMc _ hσI).mono_left hIcc
      have h2 : Tendsto zh (𝓝[>] σ i) (𝓝 (zh (σ i))) := (hs.1 _ hσI).mono_left hIcc
      have h3 : Tendsto (fun t : ℝ => t) (𝓝[>] σ i) (𝓝 (σ i)) := nhdsWithin_le_nhds
      have hc : Continuous fun q : (Z →L[ℝ] Z) × ℝ × Z × F × F =>
          Θ (q.1 (G q.2.1 q.2.2.1 q.2.2.2.1 - G q.2.1 q.2.2.1 q.2.2.2.2)) := by
        refine Θ.continuous.comp ?_
        have ha1 : Continuous fun q : (Z →L[ℝ] Z) × ℝ × Z × F × F =>
            G q.2.1 q.2.2.1 q.2.2.2.1 := hG.comp
          (f := fun q : (Z →L[ℝ] Z) × ℝ × Z × F × F => (q.2.1, q.2.2.1, q.2.2.2.1))
          (by fun_prop)
        have ha2 : Continuous fun q : (Z →L[ℝ] Z) × ℝ × Z × F × F =>
            G q.2.1 q.2.2.1 q.2.2.2.2 := hG.comp
          (f := fun q : (Z →L[ℝ] Z) × ℝ × Z × F × F => (q.2.1, q.2.2.1, q.2.2.2.2))
          (by fun_prop)
        exact continuous_fst.clm_apply (ha1.sub ha2)
      have h4 := (hc.tendsto (M (σ i), σ i, zh (σ i), v i, r i)).comp
        (h1.prodMk_nhds (h3.prodMk_nhds (h2.prodMk_nhds
          ((tendsto_const_nhds (x := v i)).prodMk_nhds (hr i)))))
      rw [hsdef i]
      exact h4.comp (hσ'lim i)
    obtain ⟨τ, ⟨hsurj, a', ha', hae'⟩, hinjτ, hg, hwτ⟩ := ((cone_perturb ha hae hsp hs'lim).and
      (hinj.and ((eventually_all.2 fun i => (hσ'lim i).eventually (hgood i)).and
        (eventually_all.2 fun i => (hσ'lim i).eventually
          ((hσw i).and self_mem_nhdsWithin))))).exists
    obtain ⟨c, hc, hreach⟩ := cone_reach hsurj ha' hae'
    obtain ⟨ρ0, hρ0, hρ0w⟩ : ∃ ρ0 > 0, ∀ i, σ' τ i + ρ0 ≤ w i := by
      have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, σ' τ i + ρ ≤ w i := eventually_all.2 fun i => by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hwτ i).1)] with ρ hρ
        linarith [hρ.2]
      obtain ⟨ρ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨ρ, h2, h1⟩
    have hcΘ : 0 < c / (‖Θ‖₊ + 1) := by positivity
    obtain ⟨ρ, hρ, hρρ0, hdisj, -, sol, hsol, hsol0, happ⟩ := needle_endpoint hG hD hDG hT hs huh
      hMc hMT (fun t ht hc => hMd t ht hc) (σ := σ' τ) (fun i => Ioo_subset_Ico_self (hg i).1)
      hinjτ v (fun i => uh (σ' τ i)) (fun i => (hg i).2.tendsto.mono_left nhdsWithin_le_nhds)
      hcΘ hρ0
    have happ' : ApproximatesLinearOn (fun ε => Θ (sol ε T)) (needleLinear (s' τ))
        (Icc (0 : Fin n → ℝ) (fun _ => ρ)) c := by
      intro ε hε ε' hε'
      have h1 := happ ε hε ε' hε'
      have h2 : Θ (sol ε T) - Θ (sol ε' T) - needleLinear (s' τ) (ε - ε') =
          Θ (sol ε T - sol ε' T - needleLinear (fun i => M (σ' τ i)
            (G (σ' τ i) (zh (σ' τ i)) (v i) - G (σ' τ i) (zh (σ' τ i)) (uh (σ' τ i))))
            (ε - ε')) := by
        rw [needleLinear_apply, needleLinear_apply, map_sub, map_sub, map_sum]
        simp only [hs', map_smul]
      rw [h2]
      refine (Θ.le_opNorm _).trans ?_
      calc ‖Θ‖ * _ ≤ (‖Θ‖ + 1) * ((c / (‖Θ‖₊ + 1) : ℝ≥0) * ‖ε - ε'‖) := by
            gcongr
            linarith
        _ = c * ‖ε - ε'‖ := by
            push_cast
            field_simp
    obtain ⟨ε, hε, κ, hκ, hval⟩ := hreach ρ hρ _ happ'
    have hεi : ∀ i, ε i ≤ ρ := fun i => hε.2 i
    rw [hsol0] at hval
    refine hopt (sol ε) _ (needleCtrl_piecewiseCont hdisj hεi huh) (hsol ε hε)
      (fun t ht => ?_) κ hκ hval
    rcases needleCtrl_cases (v := v) (uh := uh) hdisj hεi t with h | ⟨i, hti, h⟩
    · rw [h]; exact hY t ht
    · rw [h]
      refine hwY i t ⟨lt_trans (hwτ i).2 hti.1, hti.2.trans ?_⟩
      linarith [hρ0w i, hεi i]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]

section PiecewiseAdmissibleDef

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace F] (g : ℝ → E → F → E) (Y : ℝ → Set F) (x0 : E) (T : ℝ) (x : ℝ → E)
  (y : ℝ → F)

/-- An admissible pair in the book's sense (Acemoglu, (7.2)–(7.3), (7.22)–(7.23)) with a
piecewise-continuous control: `y` is piecewise continuous with `y(t) ∈ Y(t)`, `x` is continuous,
`x(0) = x₀`, and `ẋ = g(t, x, y)` except at finitely many times. -/
structure PiecewiseAdmissible : Prop where
  ctrl : PiecewiseCont y 0 T
  mem : ∀ t ∈ Icc 0 T, y t ∈ Y t
  init : x 0 = x0
  cont : ContinuousOn x (Icc 0 T)
  deriv : ∃ S : Finset ℝ, ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt x (g t (x t) (y t)) t

end PiecewiseAdmissibleDef

/-- Admissibility in integral form. -/
theorem piecewiseAdmissible_iff_solves {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] {g : ℝ → E → F → E}
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) {Y : ℝ → Set F} {x0 : E} {T : ℝ}
    (hT : 0 ≤ T) {x : ℝ → E} {y : ℝ → F} :
    PiecewiseAdmissible g Y x0 T x y ↔ PiecewiseCont y 0 T ∧ (∀ t ∈ Icc 0 T, y t ∈ Y t) ∧
      PiecewiseSolves g x0 T x y := by
  constructor
  · intro h
    exact ⟨h.ctrl, h.mem, (piecewiseSolves_iff_hasDerivAt hg hT h.ctrl).2
      ⟨h.init, h.cont, h.deriv⟩⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5, h6⟩ := (piecewiseSolves_iff_hasDerivAt hg hT h1).1 h3
    exact ⟨h1, h2, h4, h5, h6⟩

/-- An admissible pair of the earlier modules (state differentiable on all of `[0, T]`) with a
continuous control is admissible here. -/
theorem piecewiseAdmissible_of_continuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] {g : ℝ → E → F → E} {Y : ℝ → Set F} {x0 : E} {T : ℝ} {x : ℝ → E}
    {y : ℝ → F} (h : finiteHorizon_Admissible g Y x0 T x y) (hy : ContinuousOn y (Icc 0 T)) :
    PiecewiseAdmissible g Y x0 T x y :=
  ⟨piecewiseCont_of_continuousOn hy, h.2.2, h.1, fun t ht => (h.2.1 t ht).continuousWithinAt,
    ∅, fun t ht _ => (h.2.1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

section PiecewiseMaxPrincipleDef

variable (f : ℝ → E → F → ℝ) (g : ℝ → E → F → E)
  (fx : ℝ → E → F → E →L[ℝ] ℝ) (gx : ℝ → E → F → E →L[ℝ] E) (Y : ℝ → Set F) (T : ℝ)
  (xh : ℝ → E) (yh : ℝ → F) (lam0 : ℝ) (lam : ℝ → E)

/-- **The conditions of the maximum principle** on `[0, T]` for a piecewise-continuous `ŷ`, with
`H(t, x, y) = λ₀ f(t, x, y) + ⟪λ(t), g(t, x, y)⟫`: the costate `λ` is continuous and satisfies
`λ̇ = −D_x H` ((7.14), (7.26), (7.35)) at every continuity point of `ŷ`; `H(t, x̂(t), ·)` is
maximised by `ŷ(t⁺)` over the `v` that are feasible just after `t`, and by `ŷ(t⁻)` over the `v`
that are feasible just before `t`. -/
structure PiecewiseMaxPrinciple : Prop where
  cont : ContinuousOn lam (Icc 0 T)
  adj : ∀ t ∈ Ioo 0 T, ContinuousAt yh t → HasDerivAt lam
    (-(lam0 • (InnerProductSpace.toDual ℝ E).symm (fx t (xh t) (yh t)) +
      (gx t (xh t) (yh t)).adjoint (lam t))) t
  max_right : ∀ t ∈ Ico 0 T, ∀ r, Tendsto yh (𝓝[>] t) (𝓝 r) → ∀ v, (∀ᶠ s in 𝓝[>] t, v ∈ Y s) →
    lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v) ≤
      lam0 * f t (xh t) r + inner ℝ (lam t) (g t (xh t) r)
  max_left : ∀ t ∈ Ioc 0 T, ∀ l, Tendsto yh (𝓝[<] t) (𝓝 l) → ∀ v, (∀ᶠ s in 𝓝[<] t, v ∈ Y s) →
    lam0 * f t (xh t) v + inner ℝ (lam t) (g t (xh t) v) ≤
      lam0 * f t (xh t) l + inner ℝ (lam t) (g t (xh t) l)

end PiecewiseMaxPrincipleDef

variable {f : ℝ → E → F → ℝ} {g : ℝ → E → F → E} {fx : ℝ → E → F → E →L[ℝ] ℝ}
  {gx : ℝ → E → F → E →L[ℝ] E} {Y : ℝ → Set F} {T : ℝ} {xh : ℝ → E} {yh : ℝ → F} {lam0 : ℝ}
  {lam : ℝ → E}

/-- The maximum principle is homogeneous in the multipliers. -/
theorem PiecewiseMaxPrinciple.const_smul
    (h : PiecewiseMaxPrinciple f g fx gx Y T xh yh lam0 lam) {c : ℝ} (hc : 0 ≤ c) :
    PiecewiseMaxPrinciple f g fx gx Y T xh yh (c * lam0) (fun t => c • lam t) := by
  refine ⟨h.cont.const_smul c, fun t ht hy => ?_, fun t ht r hr v hv => ?_,
    fun t ht r hr v hv => ?_⟩
  · refine ((h.adj t ht hy).const_smul c).congr_deriv ?_
    rw [map_smul]
    module
  · have := mul_le_mul_of_nonneg_left (h.max_right t ht r hr v hv) hc
    simp only [inner_smul_left, RCLike.conj_to_real]
    linarith
  · have := mul_le_mul_of_nonneg_left (h.max_left t ht r hr v hv) hc
    simp only [inner_smul_left, RCLike.conj_to_real]
    linarith

/-- The payoff as an extra state: integral form of the augmented system `(ẇ, ẋ) = (f, g)`. -/
theorem piecewiseSolves_payoff_state (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2) {x0 : E}
    {z : ℝ → ℝ × E} {y : ℝ → F} (hy : PiecewiseCont y 0 T) :
    PiecewiseSolves (fun t (z : ℝ × E) u => (f t z.2 u, g t z.2 u)) (0, x0) T z y ↔
      (ContinuousOn z (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
        (z t).1 = ∫ s in (0 : ℝ)..t, f s (z s).2 (y s)) ∧
      PiecewiseSolves g x0 T (fun t => (z t).2) y := by
  have key : ContinuousOn z (Icc 0 T) → ∀ t ∈ Icc 0 T,
      ∫ s in (0 : ℝ)..t, (f s (z s).2 (y s), g s (z s).2 (y s)) =
        (∫ s in (0 : ℝ)..t, f s (z s).2 (y s), ∫ s in (0 : ℝ)..t, g s (z s).2 (y s)) := by
    intro hz t ht
    have h2 : ContinuousOn (fun t => (z t).2) (Icc 0 T) := continuous_snd.comp_continuousOn hz
    have hI := (((piecewiseCont_field hf h2 hy).prod (piecewiseCont_field hg h2 hy)).mono le_rfl
      ht.2).intervalIntegrable ht.1
    refine Prod.ext ?_ ?_
    · exact ((ContinuousLinearMap.fst ℝ ℝ E).intervalIntegral_comp_comm hI).symm
    · exact ((ContinuousLinearMap.snd ℝ ℝ E).intervalIntegral_comp_comm hI).symm
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨⟨hz, fun t ht => ?_⟩, continuous_snd.comp_continuousOn hz, fun t ht => ?_⟩
    · rw [h t ht, key hz t ht]; simp
    · change (z t).2 = _
      rw [h t ht, key hz t ht]; simp
  · rintro ⟨⟨hz, h1⟩, -, h2⟩
    refine ⟨hz, fun t ht => ?_⟩
    rw [key hz t ht]
    refine Prod.ext ?_ ?_
    · simpa using h1 t ht
    · simpa using h2 t ht

/-- **The maximum principle for vector states and piecewise-continuous controls** (Acemoglu,
Theorems 7.1–7.3 and 7.6, MS pp. 264–272, corrected with the multiplier `λ₀`). Let `f, g` and
their `x`-derivatives `fx, gx` be jointly continuous, `(x̂, ŷ)` admissible with `ŷ` piecewise
continuous, and optimal among admissible pairs with piecewise-continuous controls and
`C x(T) = C x̂(T)`, for a linear map `C` on the state space. Then there are `λ₀ ∈ {0, 1}` and a
costate `λ`, `(λ₀, λ(T)) ≠ 0`, satisfying `PiecewiseMaxPrinciple`, with the transversality
condition that `λ(T)` is orthogonal to `ker C`. No convexity of `Y(t)`, interiority of `ŷ`, or
differentiability in `y` is needed. -/
theorem piecewise_maxPrinciple [ProperSpace F] {E1 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] (hf : Continuous fun p : ℝ × E × F => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × E × F => g p.1 p.2.1 p.2.2)
    (hfx : ∀ t x y, HasFDerivAt (fun x => f t x y) (fx t x y) x)
    (hgx : ∀ t x y, HasFDerivAt (fun x => g t x y) (gx t x y) x)
    (hfxc : Continuous fun p : ℝ × E × F => fx p.1 p.2.1 p.2.2)
    (hgxc : Continuous fun p : ℝ × E × F => gx p.1 p.2.1 p.2.2) (hT : 0 ≤ T) {x0 : E}
    (C : E →L[ℝ] E1) (had : PiecewiseAdmissible g Y x0 T xh yh)
    (hopt : ∀ x y, PiecewiseAdmissible g Y x0 T x y → C (x T) = C (xh T) →
      finiteHorizon_W f T x y ≤ finiteHorizon_W f T xh yh) :
    ∃ (lam0 : ℝ) (lam : ℝ → E), (lam0 = 0 ∨ lam0 = 1) ∧ (lam0 ≠ 0 ∨ lam T ≠ 0) ∧
      (∀ u, C u = 0 → inner ℝ (lam T) u = 0) ∧
      PiecewiseMaxPrinciple f g fx gx Y T xh yh lam0 lam := by
  classical
  obtain ⟨hyh, hYh, hxs⟩ := (piecewiseAdmissible_iff_solves hg hT).1 had
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  -- the augmented system
  set G : ℝ → ℝ × E → F → ℝ × E := fun t z u => (f t z.2 u, g t z.2 u) with hGdef
  set DG : ℝ → ℝ × E → F → ℝ × E →L[ℝ] ℝ × E := fun t z u =>
    ((fx t z.2 u).prod (gx t z.2 u)).comp (ContinuousLinearMap.snd ℝ ℝ E) with hDGdef
  have hre : Continuous fun p : ℝ × (ℝ × E) × F => (p.1, p.2.1.2, p.2.2) := by fun_prop
  have hG : Continuous fun p : ℝ × (ℝ × E) × F => G p.1 p.2.1 p.2.2 :=
    (hf.comp hre).prodMk (hg.comp hre)
  have hD : ∀ t z u, HasFDerivAt (fun z => G t z u) (DG t z u) z := fun t z u =>
    ((hfx t z.2 u).prodMk (hgx t z.2 u)).comp z hasFDerivAt_snd
  have hprodc : Continuous fun q : (E →L[ℝ] ℝ) × (E →L[ℝ] E) =>
      (q.1.prod q.2).comp (ContinuousLinearMap.snd ℝ ℝ E) := by
    have : Continuous fun L : E →L[ℝ] ℝ × E => L.comp (ContinuousLinearMap.snd ℝ ℝ E) := by
      fun_prop
    exact this.comp (ContinuousLinearMap.prodₗᵢ ℝ).continuous
  have hDG : Continuous fun p : ℝ × (ℝ × E) × F => DG p.1 p.2.1 p.2.2 :=
    hprodc.comp ((hfxc.comp hre).prodMk (hgxc.comp hre))
  set zh : ℝ → ℝ × E := fun t => (∫ s in (0 : ℝ)..t, f s (xh s) (yh s), xh t) with hzh
  have hzhs : PiecewiseSolves G (0, x0) T zh yh :=
    (piecewiseSolves_payoff_state hf hg hyh).2 ⟨⟨(piecewise_continuousOn_integral
      (piecewiseCont_field hf had.cont hyh) hT).prodMk had.cont, fun _ _ => rfl⟩, hxs⟩
  set RC := (C : E →ₗ[ℝ] E1).range with hRC
  set CR : E →L[ℝ] RC := C.codRestrict RC fun x => ⟨x, rfl⟩ with hCR
  set Θ : ℝ × E →L[ℝ] ℝ × RC := (ContinuousLinearMap.fst ℝ ℝ E).prod
    (CR.comp (ContinuousLinearMap.snd ℝ ℝ E)) with hΘ
  have hΘ1 : ∀ q, (Θ q).1 = q.1 := fun _ => rfl
  have hΘ2 : ∀ q, ((Θ q).2 : E1) = C q.2 := fun _ => rfl
  obtain ⟨ℓ, p, hℓ0, hℓe, hpc, hpT, hpd, hpmax⟩ := mayer_maxPrinciple hG hD hDG hT hzhs hyh hYh Θ
    (1, 0) (by
      intro z u hu hz huY τ hτ heq
      obtain ⟨⟨hzc, hz1⟩, hz2⟩ := (piecewiseSolves_payoff_state hf hg hu).1 hz
      have h1 : (z T).1 = (zh T).1 + τ := by simpa [hΘ] using congrArg Prod.fst heq
      have h2 : C (z T).2 = C (zh T).2 := by
        have := congrArg (fun q : ℝ × RC => (q.2 : E1)) heq
        simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, hΘ2] at this
        exact this
      have h3 := hopt (fun t => (z t).2) u
        ((piecewiseAdmissible_iff_solves hg hT).2 ⟨hu, huY, hz2⟩) h2
      have h4 : (z T).1 ≤ (zh T).1 := by rw [hz1 T hTT]; exact h3
      linarith)
  -- the Riesz map as a real linear map
  let Rz : (ℝ × E →L[ℝ] ℝ) →ₗ[ℝ] E :=
    { toFun := fun q => (InnerProductSpace.toDual ℝ E).symm (q.comp
        (ContinuousLinearMap.inr ℝ ℝ E))
      map_add' := fun q q' => by rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun c q => by rw [ContinuousLinearMap.smul_comp, map_smulₛₗ]; rfl }
  have hRz : ∀ q x, inner ℝ (Rz q) x = q (0, x) := fun q x => by
    change inner ℝ ((InnerProductSpace.toDual ℝ E).symm (q.comp
        (ContinuousLinearMap.inr ℝ ℝ E))) x = _
    rw [InnerProductSpace.toDual_symm_apply]
    simp
  set Rc := LinearMap.toContinuousLinearMap Rz with hRc
  set mu : ℝ → E := fun t => Rc (p t) with hmu
  set mu0 : ℝ := ℓ (1, 0) with hmu0
  have hconst : ∀ t ∈ Icc 0 T, p t (1, 0) = mu0 := by
    have h0 : ∀ t ∈ Icc 0 T, p t (1, 0) = p 0 (1, 0) := by
      intro t ht
      have hev : Continuous fun q : ℝ × E →L[ℝ] ℝ => q (1, 0) := by fun_prop
      obtain ⟨S, hS⟩ := hyh.1
      have := piecewise_integral_eq_sub (x := fun t => p t (1, 0)) (q := fun _ => (0 : ℝ))
        (piecewiseCont_of_continuousOn continuousOn_const) (hev.comp_continuousOn hpc) (S := S)
        (fun s hs hsS => by
          have h := (hpd s hs (hS s hs hsS)).clm_apply (hasDerivAt_const s ((1 : ℝ), (0 : E)))
          refine h.congr_deriv ?_
          simp only [hDGdef, map_zero, add_zero, neg_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_snd', neg_zero]) ht
      rw [intervalIntegral.integral_zero] at this
      linarith
    intro t ht
    rw [h0 t ht, ← h0 T hTT, hpT]
    simp [hΘ, hmu0]
  have hpair : ∀ t ∈ Icc 0 T, ∀ (w : ℝ) (x : E), p t (w, x) = mu0 * w + inner ℝ (mu t) x := by
    intro t ht w x
    have h1 : ((w, x) : ℝ × E) = w • ((1 : ℝ), (0 : E)) + (0, x) := by simp
    rw [h1, map_add, map_smul, hconst t ht, smul_eq_mul, mul_comm, ← hRz]
    rfl
  have hmuc : ContinuousOn mu (Icc 0 T) := Rc.continuous.comp_continuousOn hpc
  have hright : ∀ t ∈ Ico 0 T, ∀ r, Tendsto yh (𝓝[>] t) (𝓝 r) → ∀ v,
      (∀ᶠ s in 𝓝[>] t, v ∈ Y s) → mu0 * f t (xh t) v + inner ℝ (mu t) (g t (xh t) v) ≤
        mu0 * f t (xh t) r + inner ℝ (mu t) (g t (xh t) r) := by
    intro t ht r hr v hv
    have h := hpmax t ht r hr v hv
    simp only [hGdef, hpair t (Ico_subset_Icc_self ht)] at h
    exact h
  have hP : PiecewiseMaxPrinciple f g fx gx Y T xh yh mu0 mu := by
    refine ⟨hmuc, fun t ht hy => ?_, hright, fun t ht l hl v hv => ?_⟩
    · refine (Rc.hasFDerivAt.comp_hasDerivAt t (hpd t ht hy)).congr_deriv ?_
      refine ext_inner_right ℝ fun x => ?_
      change inner ℝ (Rz _) x = _
      rw [hRz, inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.adjoint_inner_left,
        neg_apply, ContinuousLinearMap.comp_apply]
      congr 1
      have := hpair t (Ioo_subset_Icc_self ht) (fx t (xh t) (yh t) x) (gx t (xh t) (yh t) x)
      simpa [hDGdef, hzh] using this
    · -- the left limit, from the continuity points just before `t`
      obtain ⟨w, hw, hwsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 hv
      have hw : w < t := hw
      have htI : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
      obtain ⟨S, hS⟩ := hyh.1
      have hSe : ∀ᶠ s in 𝓝[<] t, s ∉ S := by
        have : ((S : Set ℝ) \ {t})ᶜ ∈ 𝓝 t :=
          (S.finite_toSet.subset sdiff_subset).isClosed.compl_mem_nhds (by simp)
        filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s hs hs' hmem
        exact hs ⟨hmem, ne_of_lt hs'⟩
      have hIcc : 𝓝[<] t ≤ 𝓝[Icc 0 T] t := nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT ht.1) fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      have hc : Continuous fun q : E × ℝ × E × F =>
          mu0 * f q.2.1 q.2.2.1 q.2.2.2 + inner ℝ q.1 (g q.2.1 q.2.2.1 q.2.2.2) := by
        have h1 := hf.comp (continuous_snd (X := E) (Y := ℝ × E × F))
        have h2 := hg.comp (continuous_snd (X := E) (Y := ℝ × E × F))
        exact (continuous_const.mul h1).add (continuous_fst.inner h2)
      have h1 : Tendsto mu (𝓝[<] t) (𝓝 (mu t)) := (hmuc t htI).mono_left hIcc
      have h2 : Tendsto xh (𝓝[<] t) (𝓝 (xh t)) := (had.cont t htI).mono_left hIcc
      have h3 : Tendsto (fun s : ℝ => s) (𝓝[<] t) (𝓝 t) := nhdsWithin_le_nhds
      have hl1 := (hc.tendsto (mu t, t, xh t, v)).comp
        (h1.prodMk_nhds (h3.prodMk_nhds (h2.prodMk_nhds (tendsto_const_nhds (x := v)))))
      have hl2 := (hc.tendsto (mu t, t, xh t, l)).comp
        (h1.prodMk_nhds (h3.prodMk_nhds (h2.prodMk_nhds hl)))
      refine le_of_tendsto_of_tendsto hl1 hl2 ?_
      filter_upwards [hSe, Ioo_mem_nhdsLT ht.1, Ioo_mem_nhdsLT hw] with s hs hs0 hsw
      have hsI : s ∈ Ioo 0 T := ⟨hs0.1, hs0.2.trans_le ht.2⟩
      refine hright s ⟨hsI.1.le, hsI.2⟩ (yh s)
        ((hS s hsI hs).tendsto.mono_left nhdsWithin_le_nhds) v ?_
      filter_upwards [Ioo_mem_nhdsGT hsw.2] with s' hs'
      exact hwsub ⟨hsw.1.le.trans hs'.1.le, hs'.2⟩
  have hnt : mu0 ≠ 0 ∨ mu T ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hℓ0
    refine ContinuousLinearMap.ext fun q => ?_
    obtain ⟨w, ⟨_, x, rfl⟩⟩ := q
    have h1 := hpair T hTT w x
    rw [hcon.1, hcon.2, hpT] at h1
    rw [zero_mul, inner_zero_left, add_zero] at h1
    exact h1
  have htr : ∀ u, C u = 0 → inner ℝ (mu T) u = 0 := by
    intro u hu
    have h1 := hpair T hTT 0 u
    rw [hpT] at h1
    have h2 : Θ (0, u) = 0 := by
      refine Prod.ext (by simp [hΘ]) (Subtype.ext ?_)
      rw [hΘ2]
      exact hu
    rw [ContinuousLinearMap.comp_apply, h2, map_zero, mul_zero, zero_add] at h1
    exact h1.symm
  rcases hℓe.eq_or_lt with h0 | h0
  · have h0' : mu0 = 0 := h0.symm
    exact ⟨mu0, mu, Or.inl h0', hnt, htr, hP⟩
  · refine ⟨1, fun t => mu0⁻¹ • mu t, Or.inr rfl, Or.inl one_ne_zero, fun u hu => ?_, ?_⟩
    · rw [inner_smul_left, htr u hu, mul_zero]
    · have := hP.const_smul (inv_nonneg.2 h0.le)
      rwa [inv_mul_cancel₀ h0.ne'] at this

end VectorMaxPrinciple

end Acemoglu.OptimalControl
