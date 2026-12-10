/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Acemoglu Appendix A.10: the Kuhn–Tucker theorem

Book items (Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 1155–1156, 1159):

* Theorem A.28 (Kuhn–Tucker under linear independence of the active constraint gradients),
  including the sign `λ ≥ 0` that the text's proof sketch does not establish, and (A.11):
  `kuhnTucker_of_eventually` (local maximum), `theorem_A_28` (book form), non-vacuity
  `theorem_A_28_instance`. Differentiability must be strict (e.g. `C¹`):
  `theorem_A_28_differentiable_false` with `kktKinkConstraint`.
* Exercise A.35 (failure of the constraint qualification): `exercise_A_35_unique_solution`,
  `exercise_A_35_hasStrictFDerivAt_g`, `exercise_A_35_no_multiplier`, `exercise_A_35_not_licq`.
-/

namespace Acemoglu.RealAnalysis

open Filter Set Topology

/-- Helper for Theorem A.28: finitely many linearly independent functionals map onto
`ℝ^ι` (full row rank). -/
theorem kkt_pi_range_eq_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Finite ι] (ℓ : ι → StrongDual ℝ E)
    (hℓ : LinearIndependent ℝ ℓ) : (ContinuousLinearMap.pi ℓ).range = ⊤ := by
  classical
  cases nonempty_fintype ι
  by_contra hne
  obtain ⟨Λ, hΛ0, hΛ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hΛ0
  have hsum : ∑ i, Λ (fun j => if i = j then 1 else 0) • ℓ i = 0 := by
    ext x
    have hx : Λ (ContinuousLinearMap.pi ℓ x) = 0 := hΛ ⟨x, rfl⟩
    rw [LinearMap.pi_apply_eq_sum_univ] at hx
    simpa [mul_comm] using hx
  have hc := Fintype.linearIndependent_iff.1 hℓ _ hsum
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp [hc]

/-- Helper for Theorem A.28: a function with a one-sided maximum at `0` on `[0, ∞)`
has nonpositive derivative there. -/
theorem kkt_deriv_nonpos_of_right_max {u : ℝ → ℝ} {d : ℝ} (hu : HasDerivAt u d 0)
    (hmax : ∀ᶠ t in 𝓝 0, 0 ≤ t → u t ≤ u 0) : d ≤ 0 := by
  have hloc : IsLocalMaxOn u (Ici 0) 0 := by
    change ∀ᶠ t in 𝓝[Ici 0] 0, u t ≤ u 0
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hmax] with t ht hts using ht hts
  have h1 : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [segment_eq_Icc (by norm_num)]
    exact Icc_subset_Ici_self
  have := hloc.hasFDerivWithinAt_nonpos hu.hasFDerivAt.hasFDerivWithinAt h1
  simpa using this

/-- Acemoglu, Theorem A.28 (Kuhn–Tucker), MS p. 1155, local form: at a local maximum
of `f` subject to `g ≤ 0`, `h = 0`, with all functions strictly differentiable at `x*` and the
active inequality and equality gradients linearly independent, there are `λ ≥ 0` and `μ` with
(A.11) and complementary slackness. Multipliers from Mathlib's Lagrange theorem on the active
constraints; `λ ≥ 0` (missing from the text's proof sketch) from a curve, built with the implicit
function theorem, along which one active constraint decreases and the others stay at zero. -/
theorem kuhnTucker_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N M : ℕ} {f : E → ℝ} {g : Fin N → E → ℝ} {h : Fin M → E → ℝ}
    {f' : StrongDual ℝ E} {g' : Fin N → StrongDual ℝ E} {h' : Fin M → StrongDual ℝ E} {xs : E}
    (hf : HasStrictFDerivAt f f' xs) (hg : ∀ j, HasStrictFDerivAt (g j) (g' j) xs)
    (hh : ∀ k, HasStrictFDerivAt (h k) (h' k) xs)
    (hgx : ∀ j, g j xs ≤ 0) (hhx : ∀ k, h k xs = 0)
    (hmax : ∀ᶠ y in 𝓝 xs, (∀ j, g j y ≤ 0) → (∀ k, h k y = 0) → f y ≤ f xs)
    (hLI : LinearIndependent ℝ (Sum.elim (fun j : {j // g j xs = 0} => g' j.1) h')) :
    ∃ (lam : Fin N → ℝ) (mu : Fin M → ℝ), (∀ j, 0 ≤ lam j) ∧
      f' - ∑ j, lam j • g' j - ∑ k, mu k • h' k = 0 ∧ ∑ j, lam j * g j xs = 0 := by
  classical
  set A := {j // g j xs = 0}
  let Hb : A ⊕ Fin M → E → ℝ := Sum.elim (fun a => g a.1) h
  let Hb' : A ⊕ Fin M → StrongDual ℝ E := Sum.elim (fun a => g' a.1) h'
  have hHb : ∀ i, HasStrictFDerivAt (Hb i) (Hb' i) xs := by
    rintro (a | k)
    exacts [hg a.1, hh k]
  have hHb0 : ∀ i, Hb i xs = 0 := by
    rintro (a | k)
    exacts [a.2, hhx k]
  have hinact : ∀ᶠ y in 𝓝 xs, ∀ j, g j xs ≠ 0 → g j y < 0 := by
    rw [eventually_all]
    intro j
    by_cases hj : g j xs = 0
    · exact Eventually.of_forall (fun _ hj' => absurd hj hj')
    · have hlt : g j xs < 0 := lt_of_le_of_ne (hgx j) hj
      filter_upwards [(hg j).continuousAt.eventually_lt continuousAt_const hlt] with y hy
      exact fun _ => hy
  have hfeas : ∀ y, (∀ j, g j xs ≠ 0 → g j y < 0) → (∀ a : A, g a.1 y ≤ 0) →
      ∀ j, g j y ≤ 0 := by
    intro y hin ha j
    by_cases hj : g j xs = 0
    · exact ha ⟨j, hj⟩
    · exact (hin j hj).le
  -- equality-constrained local maximum on the level set of the active constraints
  have hextr : IsLocalExtrOn f {y | ∀ i, Hb i y = Hb i xs} xs := by
    refine Or.inr ?_
    change ∀ᶠ y in 𝓝[{y | ∀ i, Hb i y = Hb i xs}] xs, f y ≤ f xs
    filter_upwards [nhdsWithin_le_nhds hmax, nhdsWithin_le_nhds hinact, self_mem_nhdsWithin]
      with y h1 h2 h3
    refine h1 (hfeas y h2 fun a => ?_) fun k => ?_
    · have := h3 (Sum.inl a)
      simp only [Hb, Sum.elim_inl] at this
      rw [this, a.2]
    · have := h3 (Sum.inr k)
      simp only [Hb, Sum.elim_inr] at this
      rw [this, hhx k]
  obtain ⟨Λ, Λ₀, hne, hsum⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt hHb hf
  have hΛ₀ : Λ₀ ≠ 0 := by
    intro h0
    apply hne
    have h2 : ∑ i, Λ i • Hb' i = 0 := by simpa [h0] using hsum
    have hΛ := Fintype.linearIndependent_iff.1 hLI Λ h2
    exact Prod.ext (funext hΛ) h0
  set mb : A ⊕ Fin M → ℝ := fun i => -Λ i / Λ₀ with hmb
  have hrep : ∀ x, f' x = ∑ i, mb i * Hb' i x := by
    intro x
    have hx := congrArg (fun φ : StrongDual ℝ E => φ x) hsum
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply] at hx
    have hmul : Λ₀ * ∑ i, mb i * Hb' i x = -∑ i, Λ i * Hb' i x := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hmb]
      field_simp
    apply mul_left_cancel₀ hΛ₀
    linarith
  -- the sign of the multipliers of the active inequality constraints
  have hL : (ContinuousLinearMap.pi Hb').range = ⊤ := kkt_pi_range_eq_top Hb' hLI
  have hH : HasStrictFDerivAt (fun y i => Hb i y) (ContinuousLinearMap.pi Hb') xs :=
    hasStrictFDerivAt_pi.2 hHb
  have hsign : ∀ a : A, 0 ≤ mb (Sum.inl a) := by
    intro a
    let φd := HasStrictFDerivAt.implicitFunctionDataOfComplemented _ _ hH hL
      (ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _)
    have hΦ := φd.hasStrictFDerivAt
    set e := φd.leftDeriv.equivProdOfSurjectiveOfIsCompl φd.rightDeriv φd.range_leftDeriv
      φd.range_rightDeriv φd.isCompl_ker with he
    set ψ := hΦ.localInverse _ _ _ with hψ
    set p0 := φd.prodFun xs with hp0
    set w : (A ⊕ Fin M → ℝ) × (ContinuousLinearMap.pi Hb').ker :=
      (-(Pi.single (Sum.inl a) 1), 0) with hw
    set γ : ℝ → E := fun t => ψ (p0 + t • w) with hγ
    have hγ0 : γ 0 = xs := by
      change ψ (p0 + (0 : ℝ) • w) = xs
      rw [zero_smul, add_zero]
      exact hΦ.localInverse_apply_image
    have hlin : HasDerivAt (fun t : ℝ => p0 + t • w) w 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p0
      simpa only [one_smul, id] using this
    have hγd : HasDerivAt γ (e.symm w) 0 :=
      hΦ.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 hlin
        (by rw [zero_smul, add_zero]; rfl)
    have hcont : Tendsto (fun t : ℝ => p0 + t • w) (𝓝 0) (𝓝 p0) := by
      have := hlin.continuousAt.tendsto
      rwa [zero_smul, add_zero] at this
    have hright : ∀ᶠ t in 𝓝 (0 : ℝ), φd.prodFun (γ t) = p0 + t • w :=
      hcont.eventually hΦ.eventually_right_inverse
    have hγx : Tendsto γ (𝓝 0) (𝓝 xs) := by
      simpa [hγ0] using hγd.continuousAt.tendsto
    have hu : HasDerivAt (fun t => f (γ t)) (f' (e.symm w)) 0 :=
      hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγd hγ0.symm
    have hmax' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → f (γ t) ≤ f (γ 0) := by
      filter_upwards [hright, hγx.eventually hmax, hγx.eventually hinact] with t ht h1 h2 ht0
      have hHt : ∀ i, Hb i (γ t) = Hb i xs + t * w.1 i := by
        intro i
        have := congrArg (fun q => q.1 i) ht
        rw [Prod.fst_add, Prod.smul_fst] at this
        simpa [φd, hp0, ImplicitFunctionData.prodFun] using this
      rw [hγ0]
      refine h1 (hfeas _ h2 fun b => ?_) fun k => ?_
      · have := hHt (Sum.inl b)
        simp only [Hb, Sum.elim_inl, hw] at this
        rw [this, b.2]
        by_cases hb : b = a
        · subst hb; simp [ht0]
        · simp [hb]
      · have := hHt (Sum.inr k)
        simp only [Hb, Sum.elim_inr, hw] at this
        rw [this, hhx k]
        simp
    have hd := kkt_deriv_nonpos_of_right_max hu hmax'
    have hv : ∀ i, Hb' i (e.symm w) = w.1 i := by
      intro i
      have := congrArg (fun q => q.1 i) (e.apply_symm_apply w)
      simp only [he, φd, HasStrictFDerivAt.implicitFunctionDataOfComplemented] at this ⊢
      rw [ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl_apply] at this
      simpa using this
    rw [hrep] at hd
    simp only [hv] at hd
    simp only [ContinuousLinearMap.coe_pi, hw, Pi.neg_apply, Pi.single_apply, mul_neg, mul_ite,
      mul_one, mul_zero, Finset.sum_neg_distrib, Fintype.sum_sum_type, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero, Left.neg_nonpos_iff] at hd
    rw [Finset.sum_ite_eq'] at hd
    simpa using hd
  -- assemble the multipliers
  let lam : Fin N → ℝ := fun j => if hj : g j xs = 0 then mb (Sum.inl ⟨j, hj⟩) else 0
  let mu : Fin M → ℝ := fun k => mb (Sum.inr k)
  refine ⟨lam, mu, fun j => ?_, ?_, ?_⟩
  · by_cases hj : g j xs = 0
    · simpa [lam, hj] using hsign ⟨j, hj⟩
    · simp [lam, hj]
  · have hlam : ∑ j, lam j • g' j = ∑ a : A, mb (Sum.inl a) • g' a.1 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => g j xs = 0)]
      have h0 : ∑ j : {j // ¬ g j xs = 0}, lam j.1 • g' j.1 = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [lam, j.2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [lam, j.2]
    ext x
    rw [hlam]
    simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply, hrep x,
      Fintype.sum_sum_type]
    simp [Hb', mu]
  · refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : g j xs = 0
    · simp [hj]
    · simp [lam, hj]

/-- Acemoglu, Theorem A.28 (Kuhn–Tucker), MS p. 1155, in the book's form: `x* ∈ Int X`
solves the problem; the rank condition is the linear independence of the `N₁ + M` gradients.
Differentiability is read as strict differentiability at `x*` (implied by `C¹`). -/
theorem theorem_A_28 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N M : ℕ} (X : Set E) {f : E → ℝ} {g : Fin N → E → ℝ}
    {h : Fin M → E → ℝ} {f' : StrongDual ℝ E} {g' : Fin N → StrongDual ℝ E}
    {h' : Fin M → StrongDual ℝ E} {xs : E}
    (hf : HasStrictFDerivAt f f' xs) (hg : ∀ j, HasStrictFDerivAt (g j) (g' j) xs)
    (hh : ∀ k, HasStrictFDerivAt (h k) (h' k) xs) (hint : xs ∈ interior X)
    (hgx : ∀ j, g j xs ≤ 0) (hhx : ∀ k, h k xs = 0)
    (hsol : ∀ y ∈ X, (∀ j, g j y ≤ 0) → (∀ k, h k y = 0) → f y ≤ f xs)
    (hLI : LinearIndependent ℝ (Sum.elim (fun j : {j // g j xs = 0} => g' j.1) h')) :
    ∃ (lam : Fin N → ℝ) (mu : Fin M → ℝ), (∀ j, 0 ≤ lam j) ∧
      f' - ∑ j, lam j • g' j - ∑ k, mu k • h' k = 0 ∧ ∑ j, lam j * g j xs = 0 :=
  kuhnTucker_of_eventually hf hg hh hgx hhx
    (by filter_upwards [mem_interior_iff_mem_nhds.1 hint] with y hy using hsol y hy) hLI

/-- Non-vacuity of Theorem A.28: maximise `x` subject to `x - 1 ≤ 0` on `ℝ`. -/
theorem theorem_A_28_instance :
    ∃ (lam : Fin 1 → ℝ) (mu : Fin 0 → ℝ), (∀ j, 0 ≤ lam j) ∧
      ContinuousLinearMap.id ℝ ℝ - ∑ j, lam j • ContinuousLinearMap.id ℝ ℝ
        - ∑ k, mu k • (0 : StrongDual ℝ ℝ) = 0 ∧
      ∑ j : Fin 1, lam j * ((fun _ x => x - 1) j (1 : ℝ)) = 0 := by
  have hLI : LinearIndependent ℝ (Sum.elim
      (fun _ : {j : Fin 1 // (fun (_ : Fin 1) (x : ℝ) => x - 1) j 1 = 0} =>
        ContinuousLinearMap.id ℝ ℝ) (fun _ : Fin 0 => (0 : StrongDual ℝ ℝ))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have a0 : {j : Fin 1 // (fun (_ : Fin 1) (x : ℝ) => x - 1) j 1 = 0} := ⟨0, by norm_num⟩
    have hsub : Subsingleton {j : Fin 1 // (fun (_ : Fin 1) (x : ℝ) => x - 1) j 1 = 0} :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have h1 := congrArg (fun φ : StrongDual ℝ ℝ => φ 1) hc
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero] at h1
    rw [Fintype.sum_subsingleton _ a0] at h1
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, zero_apply] at h1
    rintro (a | k)
    · rw [Subsingleton.elim a a0]
      exact h1
    · exact k.elim0
  exact theorem_A_28 (N := 1) (M := 0) (f := fun x : ℝ => x) (g := fun _ x => x - 1)
    (h := fun _ _ => 0) (xs := 1) Set.univ (hasStrictFDerivAt_id 1)
    (fun _ => (hasStrictFDerivAt_id (1 : ℝ)).sub_const 1) (fun k => k.elim0) (by simp)
    (fun _ => by norm_num) (fun k => k.elim0)
    (fun y _ hy _ => by have := hy 0; linarith) hLI

/-- Acemoglu, Exercise A.35, MS p. 1159: `x₁² ≤ x₂`, `x₂ = 0` only at `(0, 0)`. -/
theorem exercise_A_35_unique_solution (y : ℝ × ℝ) (hg : y.1 ^ 2 - y.2 ≤ 0) (hh : y.2 = 0) :
    y = 0 := by
  have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.1]
  exact Prod.ext h1 hh

/-- Acemoglu, Exercise A.35, MS p. 1159: `D(x₁² - x₂)(0, 0) = (0, -1)`. -/
theorem exercise_A_35_hasStrictFDerivAt_g :
    HasStrictFDerivAt (fun y : ℝ × ℝ => y.1 ^ 2 - y.2)
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : ℝ × ℝ) := by
  have h1 := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).mul
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ)))
  have h2 := h1.sub (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ)))
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · ext <;> simp
  · simp [sq]

/-- Acemoglu, Exercise A.35, MS p. 1159: no `(λ, μ)` satisfies (A.11) at `(0, 0)`. -/
theorem exercise_A_35_no_multiplier :
    ¬ ∃ lam mu : ℝ, -ContinuousLinearMap.fst ℝ ℝ ℝ - lam • (-ContinuousLinearMap.snd ℝ ℝ ℝ)
      - mu • ContinuousLinearMap.snd ℝ ℝ ℝ = 0 := by
  rintro ⟨lam, mu, h⟩
  have := congrArg (fun φ : StrongDual ℝ (ℝ × ℝ) => φ (1, 0)) h
  simp at this

/-- Acemoglu, Exercise A.35, MS p. 1159: the active gradients `(0, -1)` and `(0, 1)`
are linearly dependent, so the constraint qualification of Theorem A.28 fails. -/
theorem exercise_A_35_not_licq :
    ¬ LinearIndependent ℝ ![-ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] := by
  rw [LinearIndependent.pair_iff]
  intro h
  have := h 1 1 (by simp)
  norm_num at this

/-- An equality constraint which is differentiable at the origin with derivative `(0, 1)` but
whose zero set is the single point `0`. -/
noncomputable def kktKinkConstraint (p : ℝ × ℝ) : ℝ :=
  if -p.1 ^ 2 / 2 < p.2 then p.2 + p.1 ^ 2 else p.2 - p.1 ^ 2

/-- The zero set of `kktKinkConstraint` is `{0}`. -/
theorem kktKinkConstraint_eq_zero (p : ℝ × ℝ) (hp : kktKinkConstraint p = 0) : p = 0 := by
  unfold kktKinkConstraint at hp
  split_ifs at hp with h
  · nlinarith [sq_nonneg p.1]
  · push Not at h
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1]
    refine Prod.ext h1 ?_
    simp only [Prod.snd_zero]
    rw [h1] at hp
    linarith

/-- `kktKinkConstraint` is differentiable at `0` with derivative `(x, y) ↦ y`. -/
theorem kktKinkConstraint_hasFDerivAt :
    HasFDerivAt kktKinkConstraint (ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : ℝ × ℝ) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_norm_pow_id
    (E' := ℝ × ℝ) (by norm_num : 1 < 2))
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)
  have h0 : kktKinkConstraint 0 = 0 := by simp [kktKinkConstraint]
  have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have hsq : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [Real.norm_eq_abs] at hp1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hp1 2
  simp only [zero_add, h0, sub_zero, ContinuousLinearMap.coe_snd', one_mul, norm_pow,
    norm_norm]
  unfold kktKinkConstraint
  split_ifs
  · simp only [add_sub_cancel_left, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq
  · simp only [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq

/-- Acemoglu, Theorem A.28, MS p. 1155: mere (Fréchet) differentiability is not enough;
`max x₁` subject to `kktKinkConstraint = 0` (differentiable at `0` with full-rank derivative)
has the solution `0` but no multiplier. -/
theorem theorem_A_28_differentiable_false :
    ¬ ∀ (f h : ℝ × ℝ → ℝ) (f' h' : StrongDual ℝ (ℝ × ℝ)), HasFDerivAt f f' 0 →
      HasFDerivAt h h' 0 → h 0 = 0 → (∀ y, h y = 0 → f y ≤ f 0) →
      LinearIndependent ℝ ![h'] → ∃ mu : ℝ, f' - mu • h' = 0 := by
  intro H
  have hLI : LinearIndependent ℝ ![ContinuousLinearMap.snd ℝ ℝ ℝ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (fun φ : StrongDual ℝ (ℝ × ℝ) => φ (0, 1)) hc
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at this
    simp only [Fin.isValue, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one,
      zero_apply] at this
    rw [Subsingleton.elim i 0]
    exact this
  obtain ⟨mu, hmu⟩ := H Prod.fst kktKinkConstraint (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (hasFDerivAt_fst) kktKinkConstraint_hasFDerivAt
    (by simp [kktKinkConstraint]) (fun y hy => by rw [kktKinkConstraint_eq_zero y hy]) hLI
  have := congrArg (fun φ : StrongDual ℝ (ℝ × ℝ) => φ (1, 0)) hmu
  simp at this

end Acemoglu.RealAnalysis
