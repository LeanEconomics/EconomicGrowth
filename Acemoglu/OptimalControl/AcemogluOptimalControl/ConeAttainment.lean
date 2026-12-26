/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOptimalControl.NeedleEndpoint

/-! # Cones of first-order effects: separation or attainment

The finite-dimensional step in the proof of the maximum principle with terminal constraints
(Acemoglu, *Introduction to Modern Economic Growth*, Theorems 7.2, 7.6, 7.9, MS pp. 265–276),
for any number of states. No fixed-point theorem is used: the endpoint map of
`needle_endpoint` is Lipschitz-close to a linear map, so the quantitative open-mapping argument
(`ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`) replaces Brouwer's theorem.

* `cone_separation_or_interior`: for a set `S` of effects and a direction `e`, either a nonzero
  functional is `≤ 0` on `S` and `≥ 0` at `e`, or `e` is a strictly positive combination of
  finitely many elements of `S` that span the space.
* `cone_perturb`: the second alternative is stable under small perturbations of the effects.
* `cone_reach`: a map close to the linear map on the orthant reaches `f(0) + τ e`, `τ > 0`.
-/

namespace Acemoglu.OptimalControl

open Set Filter Topology MeasureTheory
open scoped NNReal

section ConeAttainment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Separation or interior representation.** Either some `ℓ ≠ 0` has `ℓ e ≥ 0` and `ℓ ≤ 0` on
`S`, or `e = ∑ aᵢ sᵢ` with finitely many `sᵢ ∈ S` spanning `V` and all `aᵢ > 0`. -/
theorem cone_separation_or_interior (S : Set V) (e : V) :
    (∃ ℓ : V →L[ℝ] ℝ, ℓ ≠ 0 ∧ 0 ≤ ℓ e ∧ ∀ s ∈ S, ℓ s ≤ 0) ∨
      ∃ (n : ℕ) (s : Fin n → V) (a : Fin n → ℝ), (∀ i, s i ∈ S) ∧ (∀ i, 0 < a i) ∧
        ∑ i, a i • s i = e ∧ Submodule.span ℝ (range s) = ⊤ := by
  classical
  by_cases hspan : Submodule.span ℝ S = ⊤
  swap
  · left
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hspan)
    have hfS : ∀ s ∈ S, f s = 0 := fun s hs => hf (Submodule.subset_span hs)
    have hne : LinearMap.toContinuousLinearMap f ≠ 0 := by simpa using hf0
    rcases le_total 0 (f e) with h | h
    · exact ⟨LinearMap.toContinuousLinearMap f, hne, h, fun s hs => (hfS s hs).le⟩
    · refine ⟨-LinearMap.toContinuousLinearMap f, neg_ne_zero.2 hne, ?_, fun s hs => ?_⟩
      · simpa using h
      · simp [hfS s hs]
  set K : Submodule ℝ≥0 V := Submodule.span ℝ≥0 S with hK
  have hSK : S ⊆ K := Submodule.subset_span
  have hKsm : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K := fun c hc x hx =>
    K.smul_mem ⟨c, hc⟩ hx
  have hconv : Convex ℝ (K : Set V) := fun x hx y hy a b ha hb _ =>
    K.add_mem (hKsm a ha x hx) (hKsm b hb y hy)
  have hint : (interior (K : Set V)).Nonempty := by
    rw [hconv.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V
        ⟨0, K.zero_mem⟩, vectorSpan_eq_span_vsub_set_right ℝ (p := (0 : V)) K.zero_mem,
      eq_top_iff, ← hspan]
    refine Submodule.span_mono fun s hs => ⟨s, hSK hs, by simp⟩
  by_cases he : e ∈ interior (K : Set V)
  · right
    obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℝ S
    have hbfin : b.Finite := hbli.setFinite
    set u : V := ∑ x ∈ hbfin.toFinset, x with hu
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, e - δ • u ∈ K := by
      have hc : Tendsto (fun δ : ℝ => e - δ • u) (𝓝[>] 0) (𝓝 (e - (0 : ℝ) • u)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      rw [zero_smul, sub_zero] at hc
      exact hc.eventually (mem_interior_iff_mem_nhds.1 he)
    obtain ⟨δ, hδK, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
    have hδ : 0 < δ := hδ
    obtain ⟨m, c, w, hw⟩ := Submodule.mem_span_set'.1 hδK
    set J := {i : Fin m // 0 < c i}
    have hsum : ∑ i : J, (c i : ℝ) • (w i : V) = e - δ • u := by
      rw [← hw, ← Finset.sum_subtype (Finset.univ.filter fun i => 0 < c i)
        (p := fun i => 0 < c i) (by simp) (fun i => (c i : ℝ) • (w i : V))]
      refine (Finset.sum_filter_of_ne fun i _ hi => ?_)
      refine pos_iff_ne_zero.2 fun h0 => hi ?_
      rw [h0]
      simp
    set I := hbfin.toFinset ⊕ J with hI
    set s : I → V := Sum.elim (fun x => (x : V)) fun i => (w i : V) with hs
    set a : I → ℝ := Sum.elim (fun _ => δ) fun i => (c i : ℝ) with ha
    let E := (Fintype.equivFin I).symm
    refine ⟨Fintype.card I, s ∘ E, a ∘ E, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have : ∀ j : I, s j ∈ S := by
        rintro (x | i)
        · exact hbS (hbfin.mem_toFinset.1 x.2)
        · exact (w i).2
      exact this _
    · have : ∀ j : I, 0 < a j := by
        rintro (x | i)
        · exact hδ
        · exact i.2
      exact this _
    · rw [show ∑ i, (a ∘ E) i • (s ∘ E) i = ∑ j, a j • s j from
        E.sum_comp fun j => a j • s j, Fintype.sum_sum_type]
      simp only [ha, hs, Sum.elim_inl, Sum.elim_inr]
      rw [hsum, ← Finset.smul_sum, Finset.sum_coe_sort hbfin.toFinset fun x => x]
      abel
    · rw [EquivLike.range_comp, eq_top_iff, ← hspan, ← hbspan]
      exact Submodule.span_mono fun x hx => ⟨Sum.inl ⟨x, hbfin.mem_toFinset.2 hx⟩, rfl⟩
  · left
    obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior he
    have hle : ∀ x ∈ K, ℓ x ≤ ℓ e := by
      intro x hx
      have hcl : x ∈ closure (interior (K : Set V)) := by
        rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
        exact subset_closure hx
      exact closure_minimal (fun y hy => (hℓ y hy).le)
        (isClosed_le ℓ.continuous continuous_const) hcl
    refine ⟨ℓ, ?_, by simpa using hle 0 K.zero_mem, fun s hs => ?_⟩
    · rintro rfl
      obtain ⟨y, hy⟩ := hint
      simpa using hℓ y hy
    · by_contra hpos
      push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (ℓ e / ℓ s)
      have := hle _ (hKsm n (Nat.cast_nonneg n) s (hSK hs))
      rw [map_smul, smul_eq_mul] at this
      rw [div_lt_iff₀ hpos] at hn
      linarith

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ V] in
/-- The linear map of a spanning family is onto. -/
theorem needleLinear_surjective {s : ι → V} (h : Submodule.span ℝ (range s) = ⊤) :
    Function.Surjective (needleLinear s) := by
  intro y
  have hy : y ∈ Submodule.span ℝ (range s) := h ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  exact ⟨c, by rw [needleLinear_apply, hc]⟩

/-- **Stability of an interior representation**: if `e = ∑ aᵢ sᵢ` with `aᵢ > 0` and the `sᵢ`
span, then nearby families `s'` also represent `e` with positive weights and span. -/
theorem cone_perturb {α : Type*} {l : Filter α} {s : ι → V} {a : ι → ℝ} {e : V}
    (ha : ∀ i, 0 < a i) (he : ∑ i, a i • s i = e) (hspan : Submodule.span ℝ (range s) = ⊤)
    {s' : α → ι → V} (hs' : ∀ i, Tendsto (fun τ => s' τ i) l (𝓝 (s i))) :
    ∀ᶠ τ in l, Function.Surjective (needleLinear (s' τ)) ∧
      ∃ a' : ι → ℝ, (∀ i, 0 < a' i) ∧ needleLinear (s' τ) a' = e := by
  obtain ⟨R, hR⟩ := (needleLinear s : (ι → ℝ) →ₗ[ℝ] V).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (needleLinear_surjective hspan))
  set Rc : V →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap R with hRc
  have hLR : (needleLinear s).comp Rc = 1 := by
    ext x
    exact LinearMap.congr_fun hR x
  have hcont : Tendsto (fun τ => needleLinear (s' τ)) l (𝓝 (needleLinear s)) := by
    unfold needleLinear
    refine tendsto_finsetSum _ fun i _ => ?_
    have : Continuous fun v : V => (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ι => ℝ) i).smulRight v :=
      ((ContinuousLinearMap.smulRightL ℝ (ι → ℝ) V)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)).continuous
    exact (this.tendsto _).comp (hs' i)
  set Q : α → V →L[ℝ] V := fun τ => (needleLinear (s' τ)).comp Rc with hQ
  have hcomp : Continuous fun L : (ι → ℝ) →L[ℝ] V => L.comp Rc := by fun_prop
  have hQ1 : Tendsto Q l (𝓝 1) := by
    have := (hcomp.tendsto (needleLinear s)).comp hcont
    rwa [hLR] at this
  have hinv : Tendsto (fun τ => Ring.inverse (Q τ)) l (𝓝 1) := by
    have h := (NormedRing.inverse_continuousAt (1 : (V →L[ℝ] V)ˣ)).tendsto
    rw [Ring.inverse_unit] at h
    rw [Units.val_one, inv_one, Units.val_one] at h
    exact h.comp hQ1
  have hunit : ∀ᶠ τ in l, IsUnit (Q τ) :=
    hQ1.eventually (Units.isOpen.mem_nhds isUnit_one)
  have hap : Continuous fun p : (V →L[ℝ] V) × V => Rc (p.1 p.2) := by fun_prop
  have hap' : Continuous fun L : (ι → ℝ) →L[ℝ] V => L a := by fun_prop
  have hLa : Tendsto (fun τ => needleLinear (s' τ) a) l (𝓝 e) := by
    have := (hap'.tendsto _).comp hcont
    rwa [needleLinear_apply, he] at this
  have hlim : Tendsto (fun τ => a + Rc (Ring.inverse (Q τ) (e - needleLinear (s' τ) a))) l
      (𝓝 a) := by
    have h1 := (hap.tendsto _).comp (hinv.prodMk_nhds (hLa.const_sub e))
    have h2 := h1.const_add a
    simpa using h2
  have hpos : ∀ᶠ τ in l, ∀ i, 0 < (a + Rc (Ring.inverse (Q τ)
      (e - needleLinear (s' τ) a))) i :=
    eventually_all.2 fun i => (tendsto_pi_nhds.1 hlim i).eventually (lt_mem_nhds (ha i))
  filter_upwards [hunit, hpos] with τ hu hp
  have hQi : ∀ y, needleLinear (s' τ) (Rc (Ring.inverse (Q τ) y)) = y := fun y => by
    have := Ring.mul_inverse_cancel _ hu
    exact congrArg (fun L : V →L[ℝ] V => L y) this
  refine ⟨fun y => ⟨_, hQi y⟩, _, hp, ?_⟩
  rw [map_add, hQi]
  abel

/-- **Attainment**: let `L a = e` with `a > 0` and `L` onto. There is `c > 0` such that any `f`
that is `c`-close to `L` on a box `[0, ρ]^ι` takes the value `f(0) + τ e` for some `τ > 0`. -/
theorem cone_reach {L : (ι → ℝ) →L[ℝ] V} (hL : Function.Surjective L) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) {e : V} (hLa : L a = e) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ ρ > 0, ∀ f : (ι → ℝ) → V,
      ApproximatesLinearOn f L (Icc 0 fun _ => ρ) c →
      ∃ ε ∈ Icc (0 : ι → ℝ) (fun _ => ρ), ∃ τ : ℝ, 0 < τ ∧ f ε = f 0 + τ • e := by
  have hLr : L.range = ⊤ := LinearMap.range_eq_top.2 hL
  set N := L.nonlinearRightInverseOfSurjective hLr with hN
  have hNpos : 0 < N.nnnorm := L.nonlinearRightInverseOfSurjective_nnnorm_pos hLr
  set κ : ℝ := (N.nnnorm : ℝ)⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hNpos
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ i, m ≤ a i := by
    have : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ i, m ≤ a i := eventually_all.2 fun i => by
      filter_upwards [Ioo_mem_nhdsGT (ha i)] with m hm using hm.2.le
    obtain ⟨m, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨m, h2, h1⟩
  have hA0 : 0 ≤ ‖a‖ := norm_nonneg a
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = κ * m / (‖a‖ + m) :=
    ⟨Real.toNNReal _, Real.coe_toNNReal _ (by positivity)⟩
  refine ⟨c, ?_, fun ρ hρ f hf => ?_⟩
  · rw [← NNReal.coe_pos, hc]
    positivity
  set τ : ℝ := ρ / (‖a‖ + m) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτρ : τ * (‖a‖ + m) = ρ := by rw [hτ]; field_simp
  have hai : ∀ i, a i ≤ ‖a‖ := fun i => (le_abs_self _).trans (norm_le_pi_norm a i)
  have h0 : (0 : ι → ℝ) ∈ Icc (0 : ι → ℝ) (fun _ => ρ) := ⟨le_rfl, fun _ => hρ.le⟩
  have hball : Metric.closedBall (τ • a) (τ * m) ⊆ Icc (0 : ι → ℝ) (fun _ => ρ) := by
    intro ε hε
    have h1 : ∀ i, |ε i - τ * a i| ≤ τ * m := fun i => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hε
      simpa using (norm_le_pi_norm (ε - τ • a) i).trans hε
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (abs_le.1 (h1 i)).1
      have h2 := mul_le_mul_of_nonneg_left (hm i) hτ0.le
      change 0 ≤ ε i
      linarith
    · have := (abs_le.1 (h1 i)).2
      have h2 := mul_le_mul_of_nonneg_left (hai i) hτ0.le
      change ε i ≤ ρ
      linarith
  have hsurj := hf.surjOn_closedBall_of_nonlinearRightInverse N (b := τ • a)
    (ε := τ * m) (by positivity) hball
  have hmem : f 0 + τ • e ∈ Metric.closedBall (f (τ • a))
      (((N.nnnorm : ℝ)⁻¹ - c) * (τ * m)) := by
    have h1 := hf (τ • a) (hball (Metric.mem_closedBall_self (by positivity))) 0 h0
    rw [sub_zero, map_smul, hLa, norm_smul, Real.norm_eq_abs, abs_of_pos hτ0] at h1
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, ← sub_sub]
    refine h1.trans (le_of_eq ?_)
    rw [← hκ, hc]
    field_simp
    ring
  obtain ⟨ε, hε, hfε⟩ := hsurj hmem
  exact ⟨ε, hball hε, τ, hτ0, hfε⟩

end ConeAttainment

end Acemoglu.OptimalControl
