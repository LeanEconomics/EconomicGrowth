/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import AcemogluSolow

/-!
# Linear saddle paths and stable manifolds (Acemoglu §7.8, Theorems 7.18–7.19)

Acemoglu, *Introduction to Modern Economic Growth*, §7.8, MS pp. 294–295.

* `stableEigenCount A`: the number of eigenvalues of `A` with negative real part, counted with
  algebraic multiplicity (complex roots of the characteristic polynomial).
* `saddleStableSpace A`: the real stable subspace, the real points of the sum of the generalised
  eigenspaces of eigenvalues with negative real part. Its dimension is `stableEigenCount A`
  (`saddle_finrank_real`, `saddle_finrank_complex`: the complex subspace is closed under
  conjugation, and `LinearMap.finrank_maxGenEigenspace_eq` gives the algebraic multiplicities).
* Theorem 7.18: `theorem_7_18` (an `m`-dimensional invariant subspace `E` such that from every
  `x(0) ∈ x* + E` the unique solution of `ẋ = Ax + b` converges to `x*`), the affine form
  `theorem_7_18_affine`, and the hyperbolic case `theorem_7_18_hyperbolic` (a solution converges
  if and only if `x(0) - x* ∈ E`; via `saddle_decomposition` and `saddle_unstable_eq_zero`).
  As printed the stable set is a linear subspace: `theorem_7_18_printed_false`.
* Theorem 7.19: the conclusion `StableManifoldConclusion` (an `m`-dimensional graph over a
  subspace, inside an open neighbourhood, of initial values with unique convergent solutions) and
  the statement `StableManifoldStatement` (programme decision 6: not proved in general). Proved for
  linear systems (`theorem_7_19_linear`, `theorem_7_19_affine_instance`) and for the nonlinear
  system `ẋ₀ = -x₀`, `ẋ₁ = x₁ + x₀²` with the curved stable manifold `x₁ = -x₀²/3`
  (`theorem_7_19_example`, `theorem_7_19_example_instance`, hypotheses checked).
* `2 × 2` saddles: a real `2 × 2` matrix with negative determinant has real eigenvalues
  `l₁ < 0 < l₂` (`saddle2_eigen`), one stable eigenvalue (`saddle2_stableEigenCount`) and is
  hyperbolic (`saddle2_hyperbolic`); used for Exercise 7.24(3).
-/

namespace Acemoglu.OptimalControl

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations Acemoglu.Solow

section LinearSaddle

variable {n : ℕ}

/-- The complexification of `A`, acting on `ℂⁿ`. -/
noncomputable abbrev saddleEnd (A : Matrix (Fin n) (Fin n) ℝ) : Module.End ℂ (Fin n → ℂ) :=
  Matrix.toLin' (A.map (algebraMap ℝ ℂ))

noncomputable def saddleStableSpaceC (A : Matrix (Fin n) (Fin n) ℝ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ : {μ : ℂ // μ.re < 0}, (saddleEnd A).maxGenEigenspace μ.1

theorem saddle_mem_maxGen_iff (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (w : Fin n → ℂ) :
    w ∈ Module.End.maxGenEigenspace (Matrix.toLin' M) μ ↔ ∃ k : ℕ, ((M - μ • 1) ^ k) *ᵥ w = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  have e : ∀ k : ℕ, (Matrix.toLin' M - μ • 1) ^ k = Matrix.toLin' ((M - μ • 1) ^ k) := by
    intro k
    rw [Matrix.toLin'_pow, map_sub, map_smul, Matrix.toLin'_one]
    rfl
  simp only [e, Matrix.toLin'_apply]

theorem saddle_conj_maxGen (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (w : Fin n → ℂ)
    (hw : w ∈ (saddleEnd A).maxGenEigenspace μ) :
    star w ∈ (saddleEnd A).maxGenEigenspace (star μ) := by
  rw [saddle_mem_maxGen_iff] at hw ⊢
  obtain ⟨k, hk⟩ := hw
  refine ⟨k, ?_⟩
  have hM : (A.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = A.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  have hmap : ((A.map (algebraMap ℝ ℂ) - μ • 1) ^ k).map (starRingEnd ℂ) =
      (A.map (algebraMap ℝ ℂ) - star μ • 1) ^ k := by
    change (starRingEnd ℂ).mapMatrix ((A.map (algebraMap ℝ ℂ) - μ • 1) ^ k) = _
    rw [map_pow, map_sub, RingHom.mapMatrix_apply, hM]
    congr 2
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  funext i
  have := RingHom.map_mulVec (starRingEnd ℂ) ((A.map (algebraMap ℝ ℂ) - μ • 1) ^ k) w i
  rw [hk, hmap] at this
  have hs : star w = (starRingEnd ℂ) ∘ w := rfl
  rw [hs]
  simpa using this.symm

noncomputable def saddleStableSpace (A : Matrix (Fin n) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  ((saddleStableSpaceC A).restrictScalars ℝ).comap
    (hurwitzComplexify : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ)).toLinearMap

theorem saddle_star_mem (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℂ}
    (hw : w ∈ saddleStableSpaceC A) : star w ∈ saddleStableSpaceC A := by
  unfold saddleStableSpaceC at *
  refine Submodule.iSup_induction _ (motive := fun w => star w ∈ _) hw ?_ ?_ ?_
  · intro μ v hv
    exact Submodule.mem_iSup_of_mem ⟨star μ.1, by simpa using μ.2⟩ (saddle_conj_maxGen A μ.1 v hv)
  · simp
  · intro x y hx hy
    rw [star_add]
    exact add_mem hx hy

theorem saddle_mem_iff (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ∈ saddleStableSpace A ↔ hurwitzComplexify v ∈ saddleStableSpaceC A := Iff.rfl

theorem saddle_finrank_real (A : Matrix (Fin n) (Fin n) ℝ) :
    finrank ℝ (saddleStableSpace A) = finrank ℂ (saddleStableSpaceC A) := by
  set W := saddleStableSpaceC A
  set E := saddleStableSpace A
  set C : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) :=
    (hurwitzComplexify : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ)).toLinearMap with hCdef
  have hC : ∀ u : Fin n → ℝ, C u = hurwitzComplexify u := fun _ => rfl
  set g : (E × E) →ₗ[ℝ] (Fin n → ℂ) :=
    C ∘ₗ E.subtype ∘ₗ LinearMap.fst ℝ E E + Complex.I • (C ∘ₗ E.subtype ∘ₗ LinearMap.snd ℝ E E)
    with hgdef
  have hg : ∀ p : E × E, g p = hurwitzComplexify (p.1 : Fin n → ℝ) +
      Complex.I • hurwitzComplexify (p.2 : Fin n → ℝ) := fun _ => rfl
  have hgmem : ∀ p, g p ∈ W.restrictScalars ℝ := by
    intro p
    rw [hg]
    exact add_mem p.1.2 (W.smul_mem Complex.I p.2.2)
  set Φ := g.codRestrict (W.restrictScalars ℝ) hgmem
  have hinj : Function.Injective Φ := by
    intro p q hpq
    have h1 : g p = g q := congrArg Subtype.val hpq
    rw [hg, hg] at h1
    have hre : ∀ i, (p.1 : Fin n → ℝ) i = (q.1 : Fin n → ℝ) i := by
      intro i
      have := congrArg (fun w : Fin n → ℂ => (w i).re) h1
      simpa [hurwitzComplexify_apply] using this
    have him : ∀ i, (p.2 : Fin n → ℝ) i = (q.2 : Fin n → ℝ) i := by
      intro i
      have := congrArg (fun w : Fin n → ℂ => (w i).im) h1
      simpa [hurwitzComplexify_apply] using this
    exact Prod.ext (Subtype.ext (funext hre)) (Subtype.ext (funext him))
  have hsurj : Function.Surjective Φ := by
    rintro ⟨w, hw⟩
    have hw' : w ∈ W := hw
    have hs := saddle_star_mem A hw'
    have hu : hurwitzComplexify (fun i => (w i).re) = (1 / 2 : ℂ) • (w + star w) := by
      funext i
      apply Complex.ext <;> simp [hurwitzComplexify_apply]
      ring
    have hv : hurwitzComplexify (fun i => (w i).im) = (-(Complex.I / 2)) • (w - star w) := by
      funext i
      apply Complex.ext <;> simp [hurwitzComplexify_apply]
      ring
    have huE : (fun i => (w i).re) ∈ E := by
      change hurwitzComplexify _ ∈ W
      rw [hu]
      exact W.smul_mem _ (add_mem hw' hs)
    have hvE : (fun i => (w i).im) ∈ E := by
      change hurwitzComplexify _ ∈ W
      rw [hv]
      exact W.smul_mem _ (sub_mem hw' hs)
    refine ⟨(⟨_, huE⟩, ⟨_, hvE⟩), Subtype.ext ?_⟩
    change g _ = w
    rw [hg]
    funext i
    apply Complex.ext <;> simp [hurwitzComplexify_apply]
  have e1 := (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq
  have e2 := ((Submodule.restrictScalarsEquiv ℝ ℂ (Fin n → ℂ) W).restrictScalars ℝ).finrank_eq
  have e3 := Module.finrank_mul_finrank ℝ ℂ W
  rw [Module.finrank_prod, e2, ← e3, Complex.finrank_real_complex] at e1
  omega

/-- The number of eigenvalues of `A` (complex roots of its characteristic polynomial, counted with
algebraic multiplicity) with negative real part. -/
noncomputable def stableEigenCount (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun μ => μ.re < 0)).card

theorem saddle_finrank_biSup {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (T : Finset ℂ) :
    finrank ℂ (⨆ μ ∈ T, f.maxGenEigenspace μ : Submodule ℂ V) =
      ∑ μ ∈ T, finrank ℂ (f.maxGenEigenspace μ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
    have hdisj : Disjoint (f.maxGenEigenspace a) (⨆ μ ∈ s, f.maxGenEigenspace μ) := by
      have := (Module.End.independent_maxGenEigenspace f).disjoint_biSup (y := (s : Set ℂ))
        (by simpa using ha)
      simpa using this
    have h := Submodule.finrank_sup_add_finrank_inf_eq (f.maxGenEigenspace a)
      (⨆ μ ∈ s, f.maxGenEigenspace μ)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    exact h

theorem saddle_finrank_complex (A : Matrix (Fin n) (Fin n) ℝ) :
    finrank ℂ (saddleStableSpaceC A) = stableEigenCount A := by
  classical
  set M := A.map (algebraMap ℝ ℂ)
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' M
  set P := A.charpoly.map (algebraMap ℝ ℂ) with hPdef
  have hP : f.charpoly = P := by
    rw [Matrix.charpoly_toLin', hPdef, Matrix.charpoly_map]
  set T := (P.roots.filter (fun μ => μ.re < 0)).toFinset
  have hfin : ∀ μ, finrank ℂ (f.maxGenEigenspace μ) = P.roots.count μ := by
    intro μ
    rw [LinearMap.finrank_maxGenEigenspace_eq, hP, Polynomial.count_roots]
  have hW : saddleStableSpaceC A = ⨆ μ ∈ T, f.maxGenEigenspace μ := by
    apply le_antisymm
    · refine iSup_le fun μ => ?_
      by_cases hμ : μ.1 ∈ T
      · exact le_iSup₂_of_le (f := fun μ (_ : μ ∈ T) => f.maxGenEigenspace μ) μ.1 hμ le_rfl
      · have h0 : f.maxGenEigenspace μ.1 = ⊥ := by
          rw [← Submodule.finrank_eq_zero, hfin, Multiset.count_eq_zero]
          intro hr
          exact hμ (Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨hr, μ.2⟩))
        change f.maxGenEigenspace μ.1 ≤ _
        rw [h0]
        exact bot_le
    · refine iSup₂_le fun μ hμ => ?_
      exact le_iSup_of_le (f := fun μ : {μ : ℂ // μ.re < 0} => f.maxGenEigenspace μ.1)
        ⟨μ, (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hμ)).2⟩ le_rfl
  rw [hW, saddle_finrank_biSup, stableEigenCount, ← hPdef,
    ← Multiset.toFinset_sum_count_eq]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [hfin, Multiset.count_filter_of_pos (p := fun μ : ℂ => μ.re < 0)
    (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hμ)).2]

/-- The real and complex flows agree: `C (exp(tA) v) = exp(t A_ℂ) (C v)`. -/
theorem saddle_complexify_exp (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) :
    hurwitzComplexify (exp (t • matrixCLM A) v) =
      exp ((t : ℂ) • hurwitzCLMc (A.map (algebraMap ℝ ℂ))) (hurwitzComplexify v) := by
  set M := A.map (algebraMap ℝ ℂ)
  set C := (hurwitzComplexify : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ))
  have hC : ∀ u, C (A *ᵥ u) = M *ᵥ C u := by
    intro u
    funext i
    exact RingHom.map_mulVec (algebraMap ℝ ℂ) A u i
  set Lc := (hurwitzCLMc M).restrictScalars ℝ
  set z := fun t : ℝ => C (exp (t • matrixCLM A) v) with hzdef
  set Z := fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc M) (C v) with hZdef
  have hz : ∀ t, HasDerivAt z (Lc (z t)) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (matrixCLM A) t).clm_apply
      (hasDerivAt_const t v)
    have h2 := C.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    simp [Lc, z, matrixCLM_apply, hC, hurwitzCLMc_apply]
  have hZ : ∀ t, HasDerivAt Z (Lc (Z t)) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (hurwitzCLMc M) (t : ℂ)).clm_apply
      (hasDerivAt_const (t : ℂ) (C v))
    have h2 := h1.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
    have hcs : ((t : ℂ) • hurwitzCLMc M) = (t • hurwitzCLMc M) := by
      ext u i
      simp
    refine h2.congr_deriv ?_
    simp [Lc, Z, hcs]
  have heq : z = Z :=
    linearODE_unique (fun _ => Lc) continuous_const hz hZ (t₀ := 0) (by
      have h0 : ((0 : ℝ) : ℂ) • hurwitzCLMc M = 0 := by
        ext u i
        simp
      simp only [z, Z, zero_smul, NormedSpace.exp_zero, h0]
      rfl)
  exact congrFun heq t

theorem saddle_tendsto_complex (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℂ}
    (hw : w ∈ saddleStableSpaceC A) :
    Tendsto (fun t : ℝ => exp ((t : ℂ) • hurwitzCLMc (A.map (algebraMap ℝ ℂ))) w) atTop
      (𝓝 0) := by
  unfold saddleStableSpaceC at hw
  refine Submodule.iSup_induction _ (motive := fun w => Tendsto (fun t : ℝ =>
    exp ((t : ℂ) • hurwitzCLMc (A.map (algebraMap ℝ ℂ))) w) atTop (𝓝 0)) hw ?_ ?_ ?_
  · intro μ v hv
    obtain ⟨k, hk⟩ := (saddle_mem_maxGen_iff _ _ _).1 hv
    exact hurwitz_genEigen_tendsto _ μ.2 k v hk
  · simp
  · intro x y hx hy
    simpa using hx.add hy

/-- On the stable subspace the linear flow decays: `exp(tA) v → 0`. -/
theorem saddle_tendsto (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : v ∈ saddleStableSpace A) :
    Tendsto (fun t : ℝ => exp (t • matrixCLM A) v) atTop (𝓝 0) := by
  have hR : Continuous (fun w : Fin n → ℂ => fun i => (w i).re) := by fun_prop
  have hlim := (hR.tendsto 0).comp (saddle_tendsto_complex A hv)
  have hRC : ∀ u : Fin n → ℝ, (fun i => (hurwitzComplexify u i).re) = u := by
    intro u
    funext i
    simp [hurwitzComplexify_apply]
  refine (hlim.congr fun t => ?_).trans (le_of_eq (congrArg 𝓝 (funext fun i => by simp)))
  change (fun i => (exp ((t : ℂ) • hurwitzCLMc (A.map (algebraMap ℝ ℂ)))
    (hurwitzComplexify v) i).re) = _
  rw [← saddle_complexify_exp]
  exact hRC _

/-- The stable subspace is invariant under `A`. -/
theorem saddle_mulVec_mem (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : v ∈ saddleStableSpace A) : A *ᵥ v ∈ saddleStableSpace A := by
  set M := A.map (algebraMap ℝ ℂ)
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' M
  have hC : hurwitzComplexify (A *ᵥ v) = f (hurwitzComplexify v) := by
    funext i
    exact RingHom.map_mulVec (algebraMap ℝ ℂ) A v i
  have hle : saddleStableSpaceC A ≤ (saddleStableSpaceC A).comap f := by
    refine iSup_le fun μ => ?_
    intro w hw
    have := Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ.1 hw
    exact Submodule.mem_iSup_of_mem μ this
  change hurwitzComplexify (A *ᵥ v) ∈ saddleStableSpaceC A
  rw [hC]
  exact hle hv

/-- The stable subspace is invariant under the flow `exp(tA)`. -/
theorem saddle_exp_mem (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : v ∈ saddleStableSpace A) (t : ℝ) : exp (t • matrixCLM A) v ∈ saddleStableSpace A := by
  set E := saddleStableSpace A
  set L := t • matrixCLM A
  have hL : ∀ w ∈ E, L w ∈ E := by
    intro w hw
    change t • (A *ᵥ w) ∈ E
    exact E.smul_mem t (saddle_mulVec_mem A hw)
  have hpow : ∀ k : ℕ, (L ^ k) v ∈ E := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ']
      exact hL _ ih
  have hsum := ((exp_series_hasSum_exp' (𝕂 := ℝ) L).mapL
    (ContinuousLinearMap.apply ℝ (Fin n → ℝ) v)).tendsto_sum_nat
  refine (Submodule.closed_of_finiteDimensional E).mem_of_tendsto hsum
    (Eventually.of_forall fun N => ?_)
  refine E.sum_mem fun k _ => ?_
  simpa using E.smul_mem _ (hpow k)

/-- Solutions of `ẋ = Ax + b` on `[0, ∞)` are `x(t) = x* + exp(tA)(x(0) - x*)`. -/
theorem saddle_solution_eq (A : Matrix (Fin n) (Fin n) ℝ) {b xs : Fin n → ℝ}
    (hxs : A *ᵥ xs + b = 0) {y : ℝ → Fin n → ℝ}
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (A *ᵥ y t + b) t) {t : ℝ} (ht : 0 ≤ t) :
    y t = xs + exp (t • matrixCLM A) (y 0 - xs) := by
  have hz : ∀ s, 0 ≤ s → HasDerivAt (fun s => y s - xs) (matrixCLM A (y s - xs)) s := by
    intro s hs
    refine ((hy s hs).sub_const xs).congr_deriv ?_
    rw [matrixCLM_apply, Matrix.mulVec_sub, eq_neg_of_add_eq_zero_right hxs]
    abel
  have := hurwitz_solution_eq_exp (matrixCLM A) hz ht
  rw [← this]
  abel

/-- The explicit solution `x(t) = x* + exp(tA)(x(0) - x*)` of `ẋ = Ax + b`. -/
theorem saddle_solution_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) {b xs : Fin n → ℝ}
    (hxs : A *ᵥ xs + b = 0) (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => xs + exp (s • matrixCLM A) v)
      (A *ᵥ (xs + exp (t • matrixCLM A) v) + b) t := by
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (matrixCLM A) t).clm_apply
    (hasDerivAt_const t v)
  refine (h1.const_add xs).congr_deriv ?_
  rw [Matrix.mulVec_add, add_right_comm, hxs, zero_add]
  simp [matrixCLM_apply]

/-- Acemoglu, Theorem 7.18, MS p. 294 (linear saddle-path theorem), with the stable set as the
affine subspace `x* + E` (as printed, a linear "subspace `M`"; see
`theorem_7_18_printed_false`). For `ẋ = Ax + b` with steady state `Ax* + b = 0`, let `m` be the
number of eigenvalues of `A` with negative real part, counted with algebraic multiplicity
(`stableEigenCount A`). Then there is an `m`-dimensional subspace `E` of `ℝⁿ`, invariant under
`A`, such that from every `x(0) ∈ x* + E` the system has a solution that stays in `x* + E` and
converges to `x*`, and every solution on `[0, ∞)` from `x(0)` coincides with it. `E` is the
real part of the sum of the generalised eigenspaces of eigenvalues with negative real part. -/
theorem theorem_7_18 (A : Matrix (Fin n) (Fin n) ℝ) (b xs : Fin n → ℝ)
    (hxs : A *ᵥ xs + b = 0) :
    ∃ E : Submodule ℝ (Fin n → ℝ), finrank ℝ E = stableEigenCount A ∧
      (∀ v ∈ E, A *ᵥ v ∈ E) ∧
      ∀ x0, x0 - xs ∈ E → ∃ x : ℝ → Fin n → ℝ, x 0 = x0 ∧
        (∀ t, HasDerivAt x (A *ᵥ x t + b) t) ∧ (∀ t, x t - xs ∈ E) ∧
        Tendsto x atTop (𝓝 xs) ∧
        ∀ y : ℝ → Fin n → ℝ, y 0 = x0 → (∀ t, 0 ≤ t → HasDerivAt y (A *ᵥ y t + b) t) →
          ∀ t, 0 ≤ t → y t = x t := by
  refine ⟨saddleStableSpace A, by rw [saddle_finrank_real, saddle_finrank_complex],
    fun v hv => saddle_mulVec_mem A hv, fun x0 hx0 => ?_⟩
  refine ⟨fun t => xs + exp (t • matrixCLM A) (x0 - xs), by simp,
    saddle_solution_hasDerivAt A hxs _, fun t => by simpa using saddle_exp_mem A hx0 t, ?_, ?_⟩
  · simpa using (saddle_tendsto A hx0).const_add xs
  · intro y hy0 hy t ht
    rw [saddle_solution_eq A hxs hy ht, hy0]

/-- Acemoglu, Theorem 7.18, MS p. 294, in the book's affine form: the set of convergent initial
conditions contains an affine subspace through `x*` whose direction has dimension `m`. -/
theorem theorem_7_18_affine (A : Matrix (Fin n) (Fin n) ℝ) (b xs : Fin n → ℝ)
    (hxs : A *ᵥ xs + b = 0) :
    ∃ S : AffineSubspace ℝ (Fin n → ℝ), xs ∈ S ∧ finrank ℝ S.direction = stableEigenCount A ∧
      ∀ x0 ∈ S, ∃ x : ℝ → Fin n → ℝ, x 0 = x0 ∧ (∀ t, HasDerivAt x (A *ᵥ x t + b) t) ∧
        (∀ t, x t ∈ S) ∧ Tendsto x atTop (𝓝 xs) := by
  obtain ⟨E, hE, -, hconv⟩ := theorem_7_18 A b xs hxs
  refine ⟨AffineSubspace.mk' xs E, AffineSubspace.self_mem_mk' xs E, by
    rw [AffineSubspace.direction_mk']; exact hE, fun x0 hx0 => ?_⟩
  rw [AffineSubspace.mem_mk'] at hx0
  obtain ⟨x, h0, hd, hmem, hlim, -⟩ := hconv x0 hx0
  refine ⟨x, h0, hd, fun t => ?_, hlim⟩
  rw [AffineSubspace.mem_mk']
  exact hmem t

/-- The identity `1 × 1` matrix has no eigenvalue with negative real part. -/
theorem saddle_stableEigenCount_one : stableEigenCount (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
  rw [stableEigenCount, Matrix.charpoly_one, Fintype.card_fin, pow_one, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one, ← Polynomial.C_1, Polynomial.roots_X_sub_C]
  simp

/-- Acemoglu, Theorem 7.18, MS p. 294, as printed: the set of convergent initial values is claimed
to be an `m`-dimensional (linear) subspace `M`. False when `x* ≠ 0`: for `ẋ = x - 1` (`n = 1`,
`A = 1`, `b = -1`, `x* = 1`) no eigenvalue is stable, so `M = {0}`, but the solution from
`x(0) = 0` is `1 - e^t`, which diverges. The correct set is the affine subspace `x* + E`
(`theorem_7_18`, `theorem_7_18_affine`). -/
theorem theorem_7_18_printed_false :
    ¬ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b xs : Fin n → ℝ), A *ᵥ xs + b = 0 →
      ∃ M : Submodule ℝ (Fin n → ℝ), finrank ℝ M = stableEigenCount A ∧
        ∀ x0 ∈ M, ∃ x : ℝ → Fin n → ℝ, x 0 = x0 ∧ (∀ t, HasDerivAt x (A *ᵥ x t + b) t) ∧
          Tendsto x atTop (𝓝 xs) := by
  intro h
  obtain ⟨M, hM, hconv⟩ := h 1 1 (fun _ => -1) (fun _ => 1) (by funext i; simp)
  rw [saddle_stableEigenCount_one, Submodule.finrank_eq_zero] at hM
  obtain ⟨x, hx0, hx, hlim⟩ := hconv 0 (by rw [hM]; exact Submodule.zero_mem _)
  set u : ℝ → ℝ := fun t => x t 0 - 1
  have hu : ∀ t, HasDerivAt u (1 * u t) t := by
    intro t
    have := (hasDerivAt_pi.1 (hx t) 0).sub_const 1
    refine this.congr_deriv ?_
    simp [u, sub_eq_add_neg]
  have hsol : ∀ t, u t = -Real.exp t := by
    intro t
    rw [equation_B_6_unique 1 u hu t]
    simp [u, hx0]
  have hulim : Tendsto u atTop (𝓝 0) := by
    have := ((continuous_apply 0).tendsto _).comp hlim
    simpa [u] using this.sub_const 1
  have hneg : Tendsto u atTop atBot := by
    have he : u = fun t => -Real.exp t := funext hsol
    rw [he]
    exact tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop
  exact not_tendsto_nhds_of_tendsto_atBot hneg 0 hulim

theorem saddle_matrixCLM_neg (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixCLM (-A) = -matrixCLM A := by
  ext v i
  simp [matrixCLM_apply, Matrix.neg_mulVec]

/-- Uniform decay on the stable subspace: there is `s(t) → 0` with
`‖exp(tA) w‖ ≤ s(t) ‖w‖` for every `w` in it (expand `w` in a basis). -/
theorem saddle_uniform_decay (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ s : ℝ → ℝ, Tendsto s atTop (𝓝 0) ∧ ∀ t, ∀ w ∈ saddleStableSpace A,
      ‖exp (t • matrixCLM A) w‖ ≤ s t * ‖w‖ := by
  set F := saddleStableSpace A
  set bF := Module.finBasis ℝ F
  set K : Fin (finrank ℝ F) → ℝ := fun j => ‖LinearMap.toContinuousLinearMap (bF.coord j)‖
  refine ⟨fun t => ∑ j, K j * ‖exp (t • matrixCLM A) (bF j : Fin n → ℝ)‖, ?_, ?_⟩
  · have := tendsto_finsetSum (Finset.univ : Finset (Fin (finrank ℝ F))) fun j _ =>
      ((saddle_tendsto A (bF j).2).norm).const_mul (K j)
    simpa using this
  · intro t w hw
    have hsum : w = ∑ j, (bF.coord j ⟨w, hw⟩) • (bF j : Fin n → ℝ) := by
      have h2 := congrArg Subtype.val (bF.sum_repr ⟨w, hw⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      simp only [Module.Basis.coord_apply]
      exact h2.symm
    have hcoord : ∀ j, |bF.coord j ⟨w, hw⟩| ≤ K j * ‖w‖ := by
      intro j
      have := (LinearMap.toContinuousLinearMap (bF.coord j)).le_opNorm ⟨w, hw⟩
      simpa [Real.norm_eq_abs] using this
    calc ‖exp (t • matrixCLM A) w‖
        = ‖∑ j, (bF.coord j ⟨w, hw⟩) • exp (t • matrixCLM A) (bF j : Fin n → ℝ)‖ := by
          conv_lhs => rw [hsum]
          simp [map_sum, map_smul]
      _ ≤ ∑ j, ‖(bF.coord j ⟨w, hw⟩) • exp (t • matrixCLM A) (bF j : Fin n → ℝ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j, (K j * ‖w‖) * ‖exp (t • matrixCLM A) (bF j : Fin n → ℝ)‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hcoord j) (norm_nonneg _)
      _ = (∑ j, K j * ‖exp (t • matrixCLM A) (bF j : Fin n → ℝ)‖) * ‖w‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring

/-- On the unstable subspace (the stable subspace of `-A`) no nonzero vector decays under
`exp(tA)`. -/
theorem saddle_unstable_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) {u : Fin n → ℝ}
    (hu : u ∈ saddleStableSpace (-A))
    (hlim : Tendsto (fun t : ℝ => exp (t • matrixCLM A) u) atTop (𝓝 0)) : u = 0 := by
  let : NormedAlgebra ℚ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
  obtain ⟨s, hs, hbound⟩ := saddle_uniform_decay (-A)
  have hkey : ∀ t, ‖u‖ ≤ s t * ‖exp (t • matrixCLM A) u‖ := by
    intro t
    have hw := saddle_exp_mem (-A) hu (-t)
    have hneg : (-t) • matrixCLM (-A) = t • matrixCLM A := by
      rw [saddle_matrixCLM_neg, smul_neg, neg_smul, neg_neg]
    rw [hneg] at hw
    have hinv : exp (t • matrixCLM (-A)) * exp (t • matrixCLM A) = 1 := by
      rw [saddle_matrixCLM_neg, smul_neg, ← NormedSpace.exp_add_of_commute
        ((Commute.refl (t • matrixCLM A)).neg_left), neg_add_cancel, NormedSpace.exp_zero]
    have h := hbound t _ hw
    have he : exp (t • matrixCLM (-A)) (exp (t • matrixCLM A) u) = u := by
      change (exp (t • matrixCLM (-A)) * exp (t • matrixCLM A)) u = u
      rw [hinv]
      rfl
    rwa [he] at h
  have hprod : Tendsto (fun t => s t * ‖exp (t • matrixCLM A) u‖) atTop (𝓝 0) := by
    simpa using hs.mul hlim.norm
  have : ‖u‖ ≤ 0 := ge_of_tendsto hprod (Eventually.of_forall hkey)
  exact norm_le_zero_iff.mp this

theorem saddle_re_mem (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℂ}
    (hw : w ∈ saddleStableSpaceC A) : (fun i => (w i).re) ∈ saddleStableSpace A := by
  have hu : hurwitzComplexify (fun i => (w i).re) = (1 / 2 : ℂ) • (w + star w) := by
    funext i
    apply Complex.ext <;> simp [hurwitzComplexify_apply]
    ring
  change hurwitzComplexify _ ∈ saddleStableSpaceC A
  rw [hu]
  exact Submodule.smul_mem _ _ (add_mem hw (saddle_star_mem A hw))

theorem saddle_maxGen_neg (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    (saddleEnd A).maxGenEigenspace μ ≤
      (saddleEnd (-A)).maxGenEigenspace (-μ) := by
  intro w hw
  rw [saddle_mem_maxGen_iff] at hw ⊢
  obtain ⟨k, hk⟩ := hw
  refine ⟨k, ?_⟩
  have e : (-A).map (algebraMap ℝ ℂ) - (-μ) • 1 = -(A.map (algebraMap ℝ ℂ) - μ • 1) := by
    rw [Matrix.map_neg _ (fun a => map_neg _ a), neg_smul, neg_sub, sub_neg_eq_add,
      neg_add_eq_sub]
  rw [e, neg_pow, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]

/-- With no eigenvalue on the imaginary axis, `ℝⁿ` is the sum of the stable subspace of `A` and
the stable subspace of `-A` (the unstable subspace of `A`). -/
theorem saddle_decomposition (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DifferentialEquations.IsHyperbolic A)
    (v : Fin n → ℝ) :
    ∃ e ∈ saddleStableSpace A, ∃ u ∈ saddleStableSpace (-A), v = e + u := by
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (A.map (algebraMap ℝ ℂ))
  have htop : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤
      saddleStableSpaceC A ⊔ saddleStableSpaceC (-A) := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun μ => ?_
    by_cases h0 : f.maxGenEigenspace μ = ⊥
    · rw [h0]
      exact bot_le
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨k, hk⟩ := (saddle_mem_maxGen_iff _ _ _).1 hw
    have hdet : (A.map (algebraMap ℝ ℂ) - μ • 1).det = 0 := by
      have h1 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hk⟩
      rw [Matrix.det_pow] at h1
      exact pow_eq_zero_iff'.mp h1 |>.1
    rcases lt_or_gt_of_ne (hA μ hdet) with hlt | hgt
    · exact (le_iSup_of_le (f := fun μ : {μ : ℂ // μ.re < 0} => f.maxGenEigenspace μ.1)
        ⟨μ, hlt⟩ le_rfl).trans le_sup_left
    · refine (saddle_maxGen_neg A μ).trans ?_
      exact (le_iSup_of_le (f := fun μ : {μ : ℂ // μ.re < 0} =>
        (saddleEnd (-A)).maxGenEigenspace μ.1)
        ⟨-μ, by simpa using hgt⟩ le_rfl).trans le_sup_right
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top
    (x := hurwitzComplexify v)))
  refine ⟨_, saddle_re_mem A hy, _, saddle_re_mem (-A) hz, ?_⟩
  funext i
  have := congrArg (fun w : Fin n → ℂ => (w i).re) hyz
  simpa [hurwitzComplexify_apply] using this.symm

/-- Acemoglu, Theorem 7.18, MS p. 294, with the remaining eigenvalues off the imaginary axis (the
saddle case used in §7.8): a solution of `ẋ = Ax + b` on `[0, ∞)` converges to `x*` if and only
if `x(0) - x*` lies in the stable subspace of `theorem_7_18`; every other initial value gives a
divergent (non-convergent) solution. -/
theorem theorem_7_18_hyperbolic (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DifferentialEquations.IsHyperbolic A)
    {b xs : Fin n → ℝ} (hxs : A *ᵥ xs + b = 0) {y : ℝ → Fin n → ℝ}
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (A *ᵥ y t + b) t) :
    Tendsto y atTop (𝓝 xs) ↔ y 0 - xs ∈ saddleStableSpace A := by
  constructor
  · intro hlim
    obtain ⟨e, he, u, hu, hv⟩ := saddle_decomposition A hA (y 0 - xs)
    have hdiff : Tendsto (fun t : ℝ => (y t - xs) - exp (t • matrixCLM A) e) atTop (𝓝 0) := by
      simpa using (hlim.sub_const xs).sub (saddle_tendsto A he)
    have hu0 : Tendsto (fun t : ℝ => exp (t • matrixCLM A) u) atTop (𝓝 0) := by
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [saddle_solution_eq A hxs hy ht, hv, map_add]
      abel
    have := saddle_unstable_eq_zero A hu hu0
    rw [hv, this, add_zero]
    exact he
  · intro hmem
    have := (saddle_tendsto A hmem).const_add xs
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [saddle_solution_eq A hxs hy ht]

/-- A real eigenvector of a negative real eigenvalue lies in the stable subspace. -/
theorem saddle_eigenvector_mem (A : Matrix (Fin n) (Fin n) ℝ) {l : ℝ} (hl : l < 0)
    {v : Fin n → ℝ} (hv : A *ᵥ v = l • v) : v ∈ saddleStableSpace A := by
  change hurwitzComplexify v ∈ saddleStableSpaceC A
  refine Submodule.mem_iSup_of_mem (⟨(l : ℂ), by simpa using hl⟩ : {μ : ℂ // μ.re < 0}) ?_
  rw [saddle_mem_maxGen_iff]
  refine ⟨1, ?_⟩
  rw [pow_one, Matrix.sub_mulVec]
  funext i
  have := RingHom.map_mulVec (algebraMap ℝ ℂ) A v i
  have h2 := congrFun hv i
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  simp only [Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  change (A.map (algebraMap ℝ ℂ) *ᵥ ((algebraMap ℝ ℂ) ∘ v)) i - (l : ℂ) * (v i : ℂ) = 0
  rw [← this, h2]
  simp

end LinearSaddle

section SaddleTwo

/-- A real `2 × 2` matrix with negative determinant has two real eigenvalues of opposite sign:
`charpoly = (X - l₁)(X - l₂)` with `l₁ < 0 < l₂`. -/
theorem saddle2_eigen (J : Matrix (Fin 2) (Fin 2) ℝ) (hdet : J.det < 0) :
    ∃ l1 l2 : ℝ, l1 < 0 ∧ 0 < l2 ∧ l1 + l2 = J.trace ∧ l1 * l2 = J.det ∧
      J.charpoly = (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2) := by
  set τ := J.trace
  set D := J.det
  have hdisc : 0 ≤ τ ^ 2 - 4 * D := by nlinarith [sq_nonneg τ]
  set s := Real.sqrt (τ ^ 2 - 4 * D)
  have hs : s ^ 2 = τ ^ 2 - 4 * D := Real.sq_sqrt hdisc
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsτ : |τ| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨(τ - s) / 2, (τ + s) / 2, ?_, ?_, by ring, ?_, ?_⟩
  · linarith [le_abs_self τ]
  · linarith [neg_abs_le τ]
  · nlinarith
  · rw [Matrix.charpoly_fin_two]
    have ht : Polynomial.C J.trace = Polynomial.C ((τ - s) / 2) + Polynomial.C ((τ + s) / 2) := by
      rw [← map_add]; congr 1; ring
    have hd : Polynomial.C J.det = Polynomial.C ((τ - s) / 2) * Polynomial.C ((τ + s) / 2) := by
      rw [← map_mul]; congr 1; nlinarith
    rw [ht, hd]
    ring

/-- A real `2 × 2` matrix with negative determinant has exactly one stable eigenvalue. -/
theorem saddle2_stableEigenCount (J : Matrix (Fin 2) (Fin 2) ℝ) (hdet : J.det < 0) :
    stableEigenCount J = 1 := by
  obtain ⟨l1, l2, h1, h2, -, -, hJ⟩ := saddle2_eigen J hdet
  rw [stableEigenCount, hJ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [h1, h2.le]

/-- A real `2 × 2` matrix with negative determinant is hyperbolic. -/
theorem saddle2_hyperbolic (J : Matrix (Fin 2) (Fin 2) ℝ) (hdet : J.det < 0) :
    DifferentialEquations.IsHyperbolic J := by
  obtain ⟨l1, l2, h1, h2, hsum, hprod, -⟩ := saddle2_eigen J hdet
  intro μ hμ
  have e : (J.map (algebraMap ℝ ℂ) - μ • 1).det = (μ - l1) * (μ - l2) := by
    rw [Matrix.det_fin_two]
    have hs : (l1 : ℂ) + l2 = J 0 0 + J 1 1 := by
      have := hsum
      rw [Matrix.trace_fin_two] at this
      exact_mod_cast this
    have hp : (l1 : ℂ) * l2 = J 0 0 * J 1 1 - J 0 1 * J 1 0 := by
      have := hprod
      rw [Matrix.det_fin_two] at this
      exact_mod_cast this
    simp
    linear_combination μ * hs - hp
  rw [e] at hμ
  rcases mul_eq_zero.1 hμ with h | h
  · rw [sub_eq_zero.1 h]; simp; linarith
  · rw [sub_eq_zero.1 h]; simp; linarith

end SaddleTwo

section StableManifold

variable {n : ℕ}

/-- Acemoglu, Theorem 7.19, MS p. 295, conclusion made precise. There are an open neighbourhood
`B` of `x*`, an `m`-dimensional subspace `E`, a subspace `F` with `E ∩ F = 0` and a continuous
`h : ℝⁿ → F` with `h 0 = 0`, such that from every point `x* + e + h(e)` (`e ∈ E`) of the
`m`-dimensional manifold `M = {x* + e + h(e) : e ∈ E} ∩ B` (the graph of `h` over `E`, an open
piece of it) the system `ẋ = G(x)` has a solution converging to `x*`, and every solution on
`[0, ∞)` from that point coincides with it. -/
def StableManifoldConclusion {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (m : ℕ) :
    Prop :=
  ∃ (B : Set (Fin n → ℝ)) (E F : Submodule ℝ (Fin n → ℝ)) (h : (Fin n → ℝ) → Fin n → ℝ),
    IsOpen B ∧ xs ∈ B ∧ finrank ℝ E = m ∧ Disjoint E F ∧ Continuous h ∧ h 0 = 0 ∧
    (∀ e, h e ∈ F) ∧
    ∀ e ∈ E, xs + e + h e ∈ B → ∃ x : ℝ → Fin n → ℝ, x 0 = xs + e + h e ∧
      (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧ Tendsto x atTop (𝓝 xs) ∧
      ∀ y : ℝ → Fin n → ℝ, y 0 = xs + e + h e → (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) →
        ∀ t, 0 ≤ t → y t = x t

/-- Acemoglu, Theorem 7.19, MS p. 295 (local stable manifold theorem for flows), as a statement
on `ℝⁿ`: for `C¹` `G` with `G(x*) = 0` whose Jacobian `A = DG(x*)` has `m` eigenvalues with
negative real part and the rest with positive real part, the conclusion
`StableManifoldConclusion G x* m` holds. (Printed "`F(x*) = 0`" means `G(x*) = 0`.) Not proved
here in general (programme decision 6); proved for linear systems (`theorem_7_19_linear`,
`theorem_7_19_affine_instance`) and for a nonlinear example (`theorem_7_19_example`). -/
def StableManifoldStatement (n : ℕ) : Prop :=
  ∀ (G : (Fin n → ℝ) → Fin n → ℝ) (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (xs : Fin n → ℝ), (∀ x, HasFDerivAt G (DG x) x) → Continuous DG → G xs = 0 →
    DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) →
    StableManifoldConclusion G xs
      (stableEigenCount (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))

/-- Acemoglu, Theorem 7.19, MS p. 295, linear case (from Theorem 7.18): for `G(x) = A(x - x*)`
the conclusion holds with `B = ℝⁿ`, `E` the stable subspace and `h = 0` (no hyperbolicity
needed). -/
theorem theorem_7_19_linear (A : Matrix (Fin n) (Fin n) ℝ) (xs : Fin n → ℝ) :
    StableManifoldConclusion (fun x => A *ᵥ (x - xs)) xs (stableEigenCount A) := by
  obtain ⟨F, hF⟩ := (saddleStableSpace A).exists_isCompl
  have hxs : A *ᵥ xs + -(A *ᵥ xs) = 0 := add_neg_cancel _
  have hG : ∀ x, A *ᵥ (x - xs) = A *ᵥ x + -(A *ᵥ xs) := by
    intro x
    rw [Matrix.mulVec_sub, sub_eq_add_neg]
  refine ⟨univ, saddleStableSpace A, F, 0, isOpen_univ, trivial,
    by rw [saddle_finrank_real, saddle_finrank_complex], hF.disjoint, continuous_const, rfl,
    fun _ => F.zero_mem, fun e he _ => ?_⟩
  have hmem : xs + e + (0 : (Fin n → ℝ) → Fin n → ℝ) e - xs ∈ saddleStableSpace A := by
    simpa using he
  refine ⟨fun t => xs + exp (t • matrixCLM A) (xs + e + (0 : (Fin n → ℝ) → Fin n → ℝ) e - xs),
    by simp, fun t _ => ?_, by simpa using (saddle_tendsto A hmem).const_add xs, ?_⟩
  · simp only [hG]
    exact saddle_solution_hasDerivAt A hxs _ t
  · intro y hy0 hy t ht
    have hy' : ∀ t, 0 ≤ t → HasDerivAt y (A *ᵥ y t + -(A *ᵥ xs)) t := fun t ht => by
      rw [← hG]; exact hy t ht
    rw [saddle_solution_eq A hxs hy' ht, hy0]

/-- `x(0)`-uniqueness for the scalar linear equation `ḋ = c d` on `[0, ∞)`. -/
theorem stableManifold_scalar_unique {c : ℝ} {d : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt d (c * d t) t) (h0 : d 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    d t = 0 := by
  set g := fun s => Real.exp (-c * s) * d s
  have hg : ∀ s, 0 ≤ s → HasDerivAt g 0 s := by
    intro s hs
    have h1 := ((hasDerivAt_id s).const_mul (-c)).exp.mul (hd s hs)
    refine h1.congr_deriv ?_
    simp only [id]
    ring
  have hconst := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := t)
    (HasDerivAt.continuousOn fun s hs => hg s hs.1)
    (fun s hs => (hg s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have : g t = 0 := by rw [hconst]; simp [g, h0]
  simpa [g, (Real.exp_pos _).ne'] using this

/-- The nonlinear system `ẋ₀ = -x₀`, `ẋ₁ = x₁ + x₀²` (steady state `0`, Jacobian
`diag(-1, 1)`); its stable manifold is the parabola `x₁ = -x₀²/3`. -/
def stableManifoldExampleG (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 0, x 1 + x 0 ^ 2]

/-- Acemoglu, Theorem 7.19, MS p. 295, a genuinely nonlinear instance: for
`stableManifoldExampleG` the conclusion holds with `m = 1`, `E = span{e₀}`, `F = span{e₁}` and the
curved graph `h(e) = (0, -e₀²/3)`; from `(a, -a²/3)` the solution is
`(a e^{-t}, -(a²/3) e^{-2t})`. -/
theorem theorem_7_19_example : StableManifoldConclusion stableManifoldExampleG 0 1 := by
  set e0 : Fin 2 → ℝ := Pi.single 0 1
  set e1 : Fin 2 → ℝ := Pi.single 1 1
  have he0 : e0 ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e0] at this
  refine ⟨univ, Submodule.span ℝ {e0}, Submodule.span ℝ {e1},
    fun e => ![0, -(e 0) ^ 2 / 3], isOpen_univ, trivial, finrank_span_singleton he0, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hv0 hv1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv0
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hv1
    have h0 := congrFun hb 0
    have h1 := congrFun hb 1
    simp [e0, e1] at h0 h1
    funext i
    fin_cases i <;> simp [e0, ← h0]
  · refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact ((continuous_apply 0).pow 2).neg.div_const 3
  · funext i
    fin_cases i <;> simp
  · intro e
    refine Submodule.mem_span_singleton.2 ⟨-(e 0) ^ 2 / 3, ?_⟩
    funext i
    fin_cases i <;> simp [e1]
  · intro e he _
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 he
    set x : ℝ → Fin 2 → ℝ := fun t => ![a * Real.exp (-t), -(a ^ 2 / 3) * Real.exp (-t) ^ 2]
    have hx0 : x 0 = 0 + a • e0 + ![0, -((a • e0) 0) ^ 2 / 3] := by
      funext i
      fin_cases i
      · simp [x, e0]
      · simp [x, e0]
        ring
    have hx : ∀ t, HasDerivAt x (stableManifoldExampleG (x t)) t := by
      intro t
      have hE : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [x, stableManifoldExampleG] using hE.const_mul a
      · refine ((hE.pow 2).const_mul (-(a ^ 2 / 3))).congr_deriv ?_
        simp [x, stableManifoldExampleG]
        ring
    refine ⟨x, hx0, fun t _ => hx t, ?_, ?_⟩
    · refine tendsto_pi_nhds.2 fun i => ?_
      have hE := Real.tendsto_exp_neg_atTop_nhds_zero
      fin_cases i
      · simpa [x] using hE.const_mul a
      · simpa [x] using (hE.pow 2).const_mul (-(a ^ 2 / 3))
    · intro y hy0 hy t ht
      have hy0' : y 0 = x 0 := by rw [hy0, hx0]
      have hd0 : ∀ s, 0 ≤ s → y s 0 = x s 0 := by
        intro s hs
        have := stableManifold_scalar_unique (c := -1) (d := fun s => y s 0 - x s 0)
          (fun s hs => by
            refine ((hasDerivAt_pi.1 (hy s hs) 0).sub (hasDerivAt_pi.1 (hx s) 0)).congr_deriv ?_
            simp [stableManifoldExampleG]
            ring)
          (by simp [hy0']) hs
        linarith
      have hd1 : y t 1 = x t 1 := by
        have := stableManifold_scalar_unique (c := 1) (d := fun s => y s 1 - x s 1)
          (fun s hs => by
            refine ((hasDerivAt_pi.1 (hy s hs) 1).sub (hasDerivAt_pi.1 (hx s) 1)).congr_deriv ?_
            simp only [stableManifoldExampleG, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [hd0 s hs]
            ring)
          (by simp [hy0']) ht
        linarith
      funext i
      fin_cases i
      · exact hd0 t ht
      · exact hd1

theorem saddle_toMatrix'_matrixCLM (A : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.toMatrix' (matrixCLM A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = A :=
  LinearMap.toMatrix'_toLin' A

/-- Acemoglu, Theorem 7.19, MS p. 295, for affine `G(x) = A(x - x*)`: whatever derivative `DG`
is supplied, `DG(x*) = A`, and the conclusion of `StableManifoldStatement` holds. -/
theorem theorem_7_19_affine_instance (A : Matrix (Fin n) (Fin n) ℝ) (xs : Fin n → ℝ)
    (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hDG : ∀ x, HasFDerivAt (fun x => A *ᵥ (x - xs)) (DG x) x) :
    StableManifoldConclusion (fun x => A *ᵥ (x - xs)) xs
      (stableEigenCount (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) := by
  have h1 : HasFDerivAt (fun x => A *ᵥ (x - xs)) (matrixCLM A) xs := by
    have := (matrixCLM A).hasFDerivAt.comp xs ((hasFDerivAt_id xs).sub_const xs)
    simpa [Function.comp_def, matrixCLM_apply] using this
  rw [(hDG xs).unique h1, saddle_toMatrix'_matrixCLM]
  exact theorem_7_19_linear A xs

/-- The derivative of `stableManifoldExampleG`: the matrix `[[-1, 0], [2x₀, 1]]`. -/
noncomputable def stableManifoldExampleDG (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  matrixCLM !![-1, 0; 0, 1] + (2 * x 0) • matrixCLM !![0, 0; 1, 0]

theorem stableManifold_example_hasFDerivAt (x : Fin 2 → ℝ) :
    HasFDerivAt stableManifoldExampleG (stableManifoldExampleDG x) x := by
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · refine (hasFDerivAt_apply (𝕜 := ℝ) 0 x).neg.congr_fderiv ?_
    ext v
    simp [stableManifoldExampleDG, matrixCLM_apply, dotProduct, Fin.sum_univ_two]
  · have h := (hasFDerivAt_apply (𝕜 := ℝ) 1 x).add ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).pow 2)
    refine h.congr_fderiv ?_
    ext v
    simp [stableManifoldExampleDG, matrixCLM_apply, dotProduct, Fin.sum_univ_two]

theorem stableManifold_example_stableEigenCount :
    stableEigenCount !![(-1 : ℝ), 0; 0, 1] = 1 :=
  saddle2_stableEigenCount _ (by rw [Matrix.det_fin_two]; norm_num)

theorem stableManifold_example_hyperbolic :
    DifferentialEquations.IsHyperbolic !![(-1 : ℝ), 0; 0, 1] :=
  saddle2_hyperbolic _ (by rw [Matrix.det_fin_two]; norm_num)

/-- Acemoglu, Theorem 7.19, MS p. 295, nonlinear instance with the hypotheses checked: for
`stableManifoldExampleG` the derivative exists everywhere and is continuous, `G(0) = 0`, the
Jacobian `diag(-1, 1)` is hyperbolic with one stable eigenvalue, and for every derivative `DG`
the conclusion of `StableManifoldStatement` holds. -/
theorem theorem_7_19_example_instance :
    (∀ x, HasFDerivAt stableManifoldExampleG (stableManifoldExampleDG x) x) ∧
      Continuous stableManifoldExampleDG ∧ stableManifoldExampleG 0 = 0 ∧
      DifferentialEquations.IsHyperbolic (LinearMap.toMatrix'
        (stableManifoldExampleDG 0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) ∧
      ∀ DG : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        (∀ x, HasFDerivAt stableManifoldExampleG (DG x) x) →
        StableManifoldConclusion stableManifoldExampleG 0
          (stableEigenCount (LinearMap.toMatrix' (DG 0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))) := by
  have h0 : stableManifoldExampleDG 0 = matrixCLM !![-1, 0; 0, 1] := by
    simp [stableManifoldExampleDG]
  refine ⟨stableManifold_example_hasFDerivAt, ?_, ?_, ?_, fun DG hDG => ?_⟩
  · unfold stableManifoldExampleDG
    exact continuous_const.add (((continuous_const.mul (continuous_apply 0))).smul
      continuous_const)
  · funext i
    fin_cases i <;> simp [stableManifoldExampleG]
  · rw [h0, saddle_toMatrix'_matrixCLM]
    exact stableManifold_example_hyperbolic
  · rw [(hDG 0).unique (stableManifold_example_hasFDerivAt 0), h0, saddle_toMatrix'_matrixCLM,
      stableManifold_example_stableEigenCount]
    exact theorem_7_19_example

end StableManifold

end Acemoglu.OptimalControl
