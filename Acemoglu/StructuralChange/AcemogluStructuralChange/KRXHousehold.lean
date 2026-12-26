/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXStatic
import AcemogluNeoclassicalGrowth

/-!
# Kongsamut–Rebelo–Xie: the representative household (Acemoglu §20.1, Prop 20.2)

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 815–819, Proposition 20.2 and
Exercise 20.3.

**The household problem (Exercise 20.3 (1)).** Per-capita assets `a` obey
`ȧ = (r − n)a + w − (p^A c^A + c^M + p^S c^S)` with the no-Ponzi condition (8.10)
(`krx_HouseholdFeasible`); the objective is (20.2), `∫ e^{−(ρ−n)t}u(c(t))`, `u` CRRA, `c` the
Stone–Geary aggregator (20.3) (`krx_objective`); optimality is catching-up, as in Chapter 8
(`krx_HouseholdOptimal`). The services domain is `c^S + γ^S > 0` (it contains the book's
`c^S ≥ 0`; all the paths built in this chapter have `c^S > 0`).

**Reduction to one good.** With constant prices the problem reduces to a one-good Ramsey
household choosing supernumerary expenditure `Z = p^A(c^A − γ^A) + c^M + p^S(c^S + γ^S)`, with
wage `w − (p^Aγ^A − p^Sγ^S)` and utility `v(Z) = u(κZ^{Ση}) = A·u_ε(Z) + B`, a positive affine
transform of CRRA utility with elasticity `ε = 1 − (1 − θ)Ση` (`stoneGeary_reducedUtility_eq`).
* `krx_household_sufficiency` (Proposition 20.2, sufficiency; Exercise 20.3 (2)): if `Z` solves
  the reduced Hamiltonian conditions `μ = A Z^{−ε}`, `μ̇ = −(r − ρ)μ` and the transversality
  condition, the Stone–Geary bundle at `Z(t)` is optimal. Proved from Chapter 8's
  `household_sufficiency` and the static `stoneGeary_aggregator_le`.
* `proposition_20_2_intratemporal` ((20.19)–(20.20); Exercise 20.3 (3)): in *every* optimal plan
  (no maximum principle needed), at every date, `p^A(c^A − γ^A)/η^A = c^M/η^M` and
  `p^S(c^S + γ^S)/η^S = c^M/η^M`.
* `equation_20_18` (corrected Euler equation): under the costate conditions,
  `ċ^M/c^M = Ż/Z = (r − ρ)/(1 − (1 − θ)Ση)`; this is the printed `(r − ρ)/θ` iff `r = ρ`,
  `θ = 1` or `Ση = 1` (`equation_20_18_iff_printed`). The book never states `Ση = 1`.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth

section KRXHousehold

/-- Acemoglu, §20.1, MS pp. 815–817 (Exercise 20.3 (1)): a per-capita household plan
`(a, c^A, c^M, c^S)` from `a(0) = a₀`, with consumption in the domain of (20.3), continuous
consumption paths, the flow budget `ȧ = (r − n)a + w − (p^A c^A + c^M + p^S c^S)` (the per-capita
form of (20.4)–(20.8), manufactures the numeraire) and the no-Ponzi-game condition (8.10). -/
structure krx_HouseholdFeasible (γA γS n a0 : ℝ) (r w pA pS a cA cM cS : ℝ → ℝ) : Prop where
  init : a 0 = a0
  cA_pos : ∀ t, 0 ≤ t → γA < cA t
  cM_pos : ∀ t, 0 ≤ t → 0 < cM t
  cS_pos : ∀ t, 0 ≤ t → 0 < cS t + γS
  cA_cont : ContinuousOn cA (Ici 0)
  cM_cont : ContinuousOn cM (Ici 0)
  cS_cont : ContinuousOn cS (Ici 0)
  budget : ∀ t, 0 ≤ t →
    HasDerivAt a ((r t - n) * a t + w t - (pA t * cA t + cM t + pS t * cS t)) t
  npg : ∀ η > 0, ∀ᶠ T in atTop, -η ≤ household_discount n r T * a T

/-- Acemoglu, (20.2), MS p. 815: the objective truncated at `T`,
`∫_0^T e^{−(ρ−n)t} (c(t)^{1−θ} − 1)/(1 − θ) dt` with `c` the Stone–Geary aggregator. -/
noncomputable def krx_objective (θ ρ n ηA ηM ηS γA γS : ℝ) (cA cM cS : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-(ρ - n) * t) *
    crraUtility θ (stoneGeary_aggregator ηA ηM ηS γA γS (cA t) (cM t) (cS t))

/-- Acemoglu, §20.1, MS p. 818: the plan maximises (20.2) subject to the budget, in the
catching-up sense of Chapter 8 (`HouseholdOptimal`). -/
def krx_HouseholdOptimal (θ ρ n ηA ηM ηS γA γS : ℝ) (r w pA pS : ℝ → ℝ) (a0 : ℝ)
    (a cA cM cS : ℝ → ℝ) : Prop :=
  krx_HouseholdFeasible γA γS n a0 r w pA pS a cA cM cS ∧
    ∀ a' cA' cM' cS', krx_HouseholdFeasible γA γS n a0 r w pA pS a' cA' cM' cS' →
      ∀ ε > 0, ∀ᶠ T in atTop, krx_objective θ ρ n ηA ηM ηS γA γS cA' cM' cS' T ≤
        krx_objective θ ρ n ηA ηM ηS γA γS cA cM cS T + ε

/-- The reduced (indirect) utility of supernumerary expenditure `Z`:
`v(Z) = u(c(Z))` at the Stone–Geary demands. -/
noncomputable def stoneGeary_reducedUtility (θ ηA ηM ηS γA γS pA pS Z : ℝ) : ℝ :=
  crraUtility θ (stoneGeary_aggregator ηA ηM ηS γA γS (stoneGeary_demandA ηA ηM ηS γA pA Z)
    (stoneGeary_demandM ηA ηM ηS Z) (stoneGeary_demandS ηA ηM ηS γS pS Z))

/-- The elasticity of marginal reduced utility, `ε = 1 − (1 − θ)(η^A + η^M + η^S)`. -/
def stoneGeary_elasticity (θ ηA ηM ηS : ℝ) : ℝ := 1 - (1 - θ) * (ηA + ηM + ηS)

/-- The scale `A = κ^{1−θ} Ση` of reduced utility. -/
noncomputable def stoneGeary_scale (θ ηA ηM ηS pA pS : ℝ) : ℝ :=
  stoneGeary_kappa ηA ηM ηS pA pS ^ (1 - θ) * (ηA + ηM + ηS)

/-- `A > 0`. -/
theorem stoneGeary_scale_pos {θ ηA ηM ηS pA pS : ℝ} (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS)
    (hpA : 0 < pA) (hpS : 0 < pS) : 0 < stoneGeary_scale θ ηA ηM ηS pA pS := by
  have := stoneGeary_kappa_pos hA hM hS hpA hpS
  have hs : 0 < ηA + ηM + ηS := by linarith
  unfold stoneGeary_scale
  positivity

/-- Reduced utility is a positive affine transform of CRRA utility with elasticity `ε`:
`v(Z) = A·u_ε(Z) + (κ^{1−θ} − 1)/(1 − θ)` for `Z > 0`, `θ ≠ 1`. -/
theorem stoneGeary_reducedUtility_eq {θ ηA ηM ηS γA γS pA pS Z : ℝ} (hθ : θ ≠ 1)
    (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) (hZ : 0 < Z) :
    stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS Z =
      stoneGeary_scale θ ηA ηM ηS pA pS * crraUtility (stoneGeary_elasticity θ ηA ηM ηS) Z +
        (stoneGeary_kappa ηA ηM ηS pA pS ^ (1 - θ) - 1) / (1 - θ) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  have hκ := stoneGeary_kappa_pos hA hM hS hpA hpS
  unfold stoneGeary_reducedUtility stoneGeary_scale stoneGeary_elasticity crraUtility
  rw [stoneGeary_aggregator_demand hA hM hS hpA hpS hZ, Real.mul_rpow hκ.le (by positivity),
    ← Real.rpow_mul hZ.le]
  have he : 1 - (1 - (1 - θ) * (ηA + ηM + ηS)) = (1 - θ) * (ηA + ηM + ηS) := by ring
  rw [he, mul_comm (ηA + ηM + ηS) (1 - θ)]
  field_simp
  ring

/-- `CRRA` utility with elasticity `σ > 0`, `σ ≠ 1`, is strictly concave on `(0, ∞)` (from the
AKMM Cass primitives for the Cobb–Douglas–CRRA economy). -/
theorem krx_crra_strictConcave {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    StrictConcaveOn ℝ (Ioi 0) (crraUtility σ) :=
  (AKMM.ContinuousTime.ramseySaddle_primitives (α := 1 / 2) (by norm_num) (by norm_num) hσ hσ1
    one_pos one_pos).U_conc

/-- `CRRA` utility is strictly increasing on `(0, ∞)` for every `θ ≠ 1`. -/
theorem krx_crra_strictMono {θ : ℝ} (hθ : θ ≠ 1) : StrictMonoOn (crraUtility θ) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (continuousHamiltonian_crra_derivs hθ hx).1.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(continuousHamiltonian_crra_derivs hθ hx).1.deriv]
    exact Real.rpow_pos_of_pos hx _

/-- Reduced utility has derivative `A Z^{−ε}` at every `Z > 0`. -/
theorem stoneGeary_reducedUtility_hasDerivAt {θ ηA ηM ηS γA γS pA pS Z : ℝ} (hθ : θ ≠ 1)
    (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) (hZ : 0 < Z) :
    HasDerivAt (stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS)
      (stoneGeary_scale θ ηA ηM ηS pA pS * Z ^ (-stoneGeary_elasticity θ ηA ηM ηS)) Z := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  have hε1 : stoneGeary_elasticity θ ηA ηM ηS ≠ 1 := by
    unfold stoneGeary_elasticity
    intro h
    have : (1 - θ) * (ηA + ηM + ηS) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact hθ (by linarith)
    · linarith
  have hd := ((continuousHamiltonian_crra_derivs hε1 hZ).1.const_mul
    (stoneGeary_scale θ ηA ηM ηS pA pS)).add_const
    ((stoneGeary_kappa ηA ηM ηS pA pS ^ (1 - θ) - 1) / (1 - θ))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hZ] with y hy
  exact stoneGeary_reducedUtility_eq hθ hA hM hS hpA hpS hy

/-- Reduced utility is concave on `(0, ∞)` when `ε > 0` (for `Ση = 1`: `θ > 0`). -/
theorem stoneGeary_reducedUtility_concave {θ ηA ηM ηS γA γS pA pS : ℝ} (hθ : θ ≠ 1)
    (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS)
    (hε : 0 < stoneGeary_elasticity θ ηA ηM ηS) :
    ConcaveOn ℝ (Ioi 0) (stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  have hε1 : stoneGeary_elasticity θ ηA ηM ηS ≠ 1 := by
    unfold stoneGeary_elasticity
    intro h
    have : (1 - θ) * (ηA + ηM + ηS) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact hθ (by linarith)
    · linarith
  have h := ((krx_crra_strictConcave hε hε1).concaveOn.smul
    (stoneGeary_scale_pos (θ := θ) hA hM hS hpA hpS).le).add_const
    ((stoneGeary_kappa ηA ηM ηS pA pS ^ (1 - θ) - 1) / (1 - θ))
  refine h.congr fun y hy => ?_
  simp only [smul_eq_mul]
  exact (stoneGeary_reducedUtility_eq hθ hA hM hS hpA hpS hy).symm

/-- Continuity of the objective's integrand along a plan in the domain of (20.3). -/
theorem krx_integrand_continuousOn {θ ρ n ηA ηM ηS γA γS : ℝ} {cA cM cS : ℝ → ℝ} {s : Set ℝ}
    (hθ : θ ≠ 1) (hA : ContinuousOn cA s) (hM : ContinuousOn cM s) (hS : ContinuousOn cS s)
    (pA : ∀ t ∈ s, γA < cA t) (pM : ∀ t ∈ s, 0 < cM t) (pS : ∀ t ∈ s, 0 < cS t + γS) :
    ContinuousOn (fun t => Real.exp (-(ρ - n) * t) *
      crraUtility θ (stoneGeary_aggregator ηA ηM ηS γA γS (cA t) (cM t) (cS t))) s := by
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
  have hagg : ContinuousOn (fun t => stoneGeary_aggregator ηA ηM ηS γA γS (cA t) (cM t) (cS t))
      s := by
    unfold stoneGeary_aggregator
    refine (((hA.sub continuousOn_const).rpow_const fun t ht => Or.inl ?_).mul
      (hM.rpow_const fun t ht => Or.inl (pM t ht).ne')).mul
      ((hS.add continuousOn_const).rpow_const fun t ht => Or.inl (pS t ht).ne')
    exact (sub_pos.mpr (pA t ht)).ne'
  have hpos : ∀ t ∈ s, 0 < stoneGeary_aggregator ηA ηM ηS γA γS (cA t) (cM t) (cS t) :=
    fun t ht => stoneGeary_aggregator_pos (pA t ht) (pM t ht) (pS t ht)
  have hu : ContinuousOn (fun t => crraUtility θ
      (stoneGeary_aggregator ηA ηM ηS γA γS (cA t) (cM t) (cS t))) s := by
    unfold crraUtility
    exact ((hagg.rpow_const fun t ht => Or.inl (hpos t ht).ne').sub continuousOn_const).div_const _
  exact (Continuous.continuousOn (by fun_prop)).mul hu

/-- The Stone–Geary demands along a continuous positive path `Z` with continuous positive prices
are continuous. -/
theorem stoneGeary_demand_continuousOn {ηA ηM ηS γA γS : ℝ} {pA pS Z : ℝ → ℝ} {s : Set ℝ}
    (hpA : ContinuousOn pA s) (hpS : ContinuousOn pS s) (hZ : ContinuousOn Z s)
    (hA0 : ∀ t ∈ s, pA t ≠ 0) (hS0 : ∀ t ∈ s, pS t ≠ 0) (hs : ηA + ηM + ηS ≠ 0) :
    ContinuousOn (fun t => stoneGeary_demandA ηA ηM ηS γA (pA t) (Z t)) s ∧
      ContinuousOn (fun t => stoneGeary_demandM ηA ηM ηS (Z t)) s ∧
      ContinuousOn (fun t => stoneGeary_demandS ηA ηM ηS γS (pS t) (Z t)) s := by
  unfold stoneGeary_demandA stoneGeary_demandM stoneGeary_demandS
  refine ⟨continuousOn_const.add ((continuousOn_const.mul hZ).div
      (continuousOn_const.mul hpA) fun t ht => mul_ne_zero hs (hA0 t ht)), ?_,
    ((continuousOn_const.mul hZ).div (continuousOn_const.mul hpS)
      fun t ht => mul_ne_zero hs (hS0 t ht)).sub continuousOn_const⟩
  exact (continuousOn_const.mul hZ).div_const _

/-- Acemoglu, Proposition 20.2, MS p. 819 (sufficiency; Exercise 20.3 (2)). Constant prices
`p^A, p^S > 0`, `θ ≠ 1`, `ε = 1 − (1 − θ)Ση > 0`. Let supernumerary expenditure `Z > 0`
(continuous) and assets `a` satisfy the reduced budget `ȧ = (r − n)a + (w − p^Aγ^A + p^Sγ^S) − Z`,
let the costate `μ = A Z^{−ε}` (`= v'(Z)`) obey `μ̇ = −(r − ρ)μ`, and let the transversality
condition `e^{−(ρ−n)t}μ(t)a(t) → 0` hold. Then consuming the Stone–Geary bundle at `Z(t)` is
optimal for the household. -/
theorem krx_household_sufficiency {θ ρ n ηA ηM ηS γA γS pA pS a0 : ℝ} {r w a Z μ : ℝ → ℝ}
    (hθ : θ ≠ 1) (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS)
    (hε : 0 < stoneGeary_elasticity θ ηA ηM ηS) (hr : Continuous r) (h0 : a 0 = a0)
    (hZ : ∀ t, 0 ≤ t → 0 < Z t) (hZc : ContinuousOn Z (Ici 0))
    (ha : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + (w t - (pA * γA - pS * γS)) - Z t) t)
    (hμ : ∀ t, 0 ≤ t → μ t =
      stoneGeary_scale θ ηA ηM ηS pA pS * Z t ^ (-stoneGeary_elasticity θ ηA ηM ηS))
    (hμd : ∀ t, 0 ≤ t → HasDerivAt μ (-(r t - ρ) * μ t) t)
    (htvc : Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * a t) atTop (𝓝 0)) :
    krx_HouseholdOptimal θ ρ n ηA ηM ηS γA γS r w (fun _ => pA) (fun _ => pS) a0 a
      (fun t => stoneGeary_demandA ηA ηM ηS γA pA (Z t))
      (fun t => stoneGeary_demandM ηA ηM ηS (Z t))
      (fun t => stoneGeary_demandS ηA ηM ηS γS pS (Z t)) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  set v := stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS with hv
  set Δ := pA * γA - pS * γS with hΔ
  obtain ⟨-, hopt⟩ := household_sufficiency (u := v)
    (u' := fun y => stoneGeary_scale θ ηA ηM ηS pA pS * y ^ (-stoneGeary_elasticity θ ηA ηM ηS))
    (w := fun t => w t - Δ) (c := Z) hr (stoneGeary_reducedUtility_concave hθ hA hM hS hpA hpS hε)
    (fun y hy => stoneGeary_reducedUtility_hasDerivAt hθ hA hM hS hpA hpS hy)
    (fun y hy => mul_pos (stoneGeary_scale_pos hA hM hS hpA hpS) (Real.rpow_pos_of_pos hy _))
    h0 hZ hZc ha hμ hμd htvc
  obtain ⟨hdA, hdM, hdS⟩ := stoneGeary_demand_continuousOn (ηA := ηA) (ηM := ηM) (ηS := ηS)
    (γA := γA) (γS := γS) (pA := fun _ => pA) (pS := fun _ => pS) continuousOn_const
    continuousOn_const hZc (fun _ _ => hpA.ne') (fun _ _ => hpS.ne') hs.ne'
  refine ⟨⟨h0, fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
      (hZ t ht)).1,
    fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS (hZ t ht)).2.1,
    fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS (hZ t ht)).2.2,
    hdA, hdM, hdS, fun t ht => ?_, hopt.1.npg⟩, ?_⟩
  · convert ha t ht using 1
    rw [stoneGeary_demand_expenditure hA hM hS hpA hpS]
    ring
  intro a' cA' cM' cS' hf ε hεpos
  set Z' : ℝ → ℝ := fun t => stoneGeary_supernumerary γA γS pA pS (cA' t) (cM' t) (cS' t)
    with hZ'
  have hZ'pos : ∀ t, 0 ≤ t → 0 < Z' t := fun t ht => by
    simp only [hZ', stoneGeary_supernumerary]
    have := mul_pos hpA (sub_pos.mpr (hf.cA_pos t ht))
    have := mul_pos hpS (hf.cS_pos t ht)
    have := hf.cM_pos t ht
    linarith
  have hZ'c : ContinuousOn Z' (Ici 0) := by
    simp only [hZ', stoneGeary_supernumerary]
    exact ((continuousOn_const.mul (hf.cA_cont.sub continuousOn_const)).add hf.cM_cont).add
      (continuousOn_const.mul (hf.cS_cont.add continuousOn_const))
  have hfeas : HouseholdFeasible n r (fun t => w t - Δ) a0 a' Z' :=
    ⟨hf.init, hZ'pos, hZ'c, fun t ht => by
      convert hf.budget t ht using 1
      simp only [hZ', stoneGeary_supernumerary, hΔ]
      ring, hf.npg⟩
  filter_upwards [hopt.2 a' Z' hfeas ε hεpos, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  refine le_trans ?_ hT
  -- pointwise comparison `u(c'(t)) ≤ v(Z'(t))`
  obtain ⟨hdA', hdM', hdS'⟩ := stoneGeary_demand_continuousOn (ηA := ηA) (ηM := ηM) (ηS := ηS)
    (γA := γA) (γS := γS) (pA := fun _ => pA) (pS := fun _ => pS) continuousOn_const
    continuousOn_const hZ'c (fun _ _ => hpA.ne') (fun _ _ => hpS.ne') hs.ne'
  have hsub : Icc 0 T ⊆ Ici 0 := Icc_subset_Ici_self
  have hI1 := (krx_integrand_continuousOn (ρ := ρ) (n := n) (ηA := ηA) (ηM := ηM) (ηS := ηS) hθ
    (hf.cA_cont.mono hsub) (hf.cM_cont.mono hsub) (hf.cS_cont.mono hsub)
    (fun t ht => hf.cA_pos t ht.1) (fun t ht => hf.cM_pos t ht.1)
    (fun t ht => hf.cS_pos t ht.1)).intervalIntegrable_of_Icc (μ := volume) hT0
  have hI2 := (krx_integrand_continuousOn (ρ := ρ) (n := n) (ηA := ηA) (ηM := ηM) (ηS := ηS) hθ
    (hdA'.mono hsub) (hdM'.mono hsub) (hdS'.mono hsub)
    (fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
      (hZ'pos t ht.1)).1)
    (fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
      (hZ'pos t ht.1)).2.1)
    (fun t ht => (stoneGeary_demand_pos (γA := γA) hA hM hS hpA hpS
      (hZ'pos t ht.1)).2.2)).intervalIntegrable_of_Icc (μ := volume) hT0
  refine intervalIntegral.integral_mono_on hT0 hI1 hI2 fun t ht => ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hc := stoneGeary_aggregator_le (ηA := ηA) (ηM := ηM) (ηS := ηS) hA hM hS hpA hpS
    (hf.cA_pos t ht.1) (hf.cM_pos t ht.1) (hf.cS_pos t ht.1) (le_refl (Z' t))
  obtain ⟨q1, q2, q3⟩ := stoneGeary_demand_pos (γA := γA) (γS := γS) (ηA := ηA) (ηM := ηM)
    (ηS := ηS) hA hM hS hpA hpS (hZ'pos t ht.1)
  exact (krx_crra_strictMono hθ).monotoneOn
    (stoneGeary_aggregator_pos (hf.cA_pos t ht.1) (hf.cM_pos t ht.1) (hf.cS_pos t ht.1))
    (stoneGeary_aggregator_pos q1 q2 q3) hc

/-- Acemoglu, Proposition 20.2, (20.19)–(20.20), MS p. 819 (Exercise 20.3 (3)), proved for every
optimal plan: with continuous positive price paths and `θ ≠ 1`, an optimal household plan
satisfies `p^A(c^A − γ^A)/η^A = c^M/η^M` and `p^S(c^S + γ^S)/η^S = c^M/η^M` at every date
`t ≥ 0`. (If not, replacing the bundle by the Stone–Geary bundle of the same cost keeps the asset
path and raises the objective by a fixed positive amount for all large horizons.) -/
theorem proposition_20_2_intratemporal {θ ρ n ηA ηM ηS γA γS a0 : ℝ}
    {r w pA pS a cA cM cS : ℝ → ℝ} (hθ : θ ≠ 1) (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS)
    (hpA : ∀ t, 0 ≤ t → 0 < pA t) (hpS : ∀ t, 0 ≤ t → 0 < pS t)
    (hpAc : ContinuousOn pA (Ici 0)) (hpSc : ContinuousOn pS (Ici 0))
    (hopt : krx_HouseholdOptimal θ ρ n ηA ηM ηS γA γS r w pA pS a0 a cA cM cS) :
    ∀ t, 0 ≤ t → pA t * (cA t - γA) / ηA = cM t / ηM ∧
      pS t * (cS t + γS) / ηS = cM t / ηM := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  obtain ⟨hf, hbest⟩ := hopt
  set Z : ℝ → ℝ := fun t => stoneGeary_supernumerary γA γS (pA t) (pS t) (cA t) (cM t) (cS t)
    with hZdef
  have hZpos : ∀ t, 0 ≤ t → 0 < Z t := fun t ht => by
    simp only [hZdef, stoneGeary_supernumerary]
    have := mul_pos (hpA t ht) (sub_pos.mpr (hf.cA_pos t ht))
    have := mul_pos (hpS t ht) (hf.cS_pos t ht)
    have := hf.cM_pos t ht
    linarith
  have hZc : ContinuousOn Z (Ici 0) := by
    simp only [hZdef, stoneGeary_supernumerary]
    exact ((hpAc.mul (hf.cA_cont.sub continuousOn_const)).add hf.cM_cont).add
      (hpSc.mul (hf.cS_cont.add continuousOn_const))
  obtain ⟨hdA, hdM, hdS⟩ := stoneGeary_demand_continuousOn (ηA := ηA) (ηM := ηM) (ηS := ηS)
    (γA := γA) (γS := γS) hpAc hpSc hZc (fun t ht => (hpA t ht).ne') (fun t ht => (hpS t ht).ne')
    hs.ne'
  set cA' : ℝ → ℝ := fun t => stoneGeary_demandA ηA ηM ηS γA (pA t) (Z t) with hcA'
  set cM' : ℝ → ℝ := fun t => stoneGeary_demandM ηA ηM ηS (Z t) with hcM'
  set cS' : ℝ → ℝ := fun t => stoneGeary_demandS ηA ηM ηS γS (pS t) (Z t) with hcS'
  have hpos' : ∀ t, 0 ≤ t → γA < cA' t ∧ 0 < cM' t ∧ 0 < cS' t + γS := fun t ht =>
    stoneGeary_demand_pos hA hM hS (hpA t ht) (hpS t ht) (hZpos t ht)
  have hfeas : krx_HouseholdFeasible γA γS n a0 r w pA pS a cA' cM' cS' :=
    ⟨hf.init, fun t ht => (hpos' t ht).1, fun t ht => (hpos' t ht).2.1,
      fun t ht => (hpos' t ht).2.2, hdA, hdM, hdS, fun t ht => by
        convert hf.budget t ht using 2
        simp only [hcA', hcM', hcS']
        rw [stoneGeary_demand_expenditure hA hM hS (hpA t ht) (hpS t ht)]
        simp only [hZdef, stoneGeary_supernumerary]
        ring, hf.npg⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t0, ht0, hne⟩ := hcon
  -- the bundle at `t0` is not the Stone–Geary bundle
  have hne' : (cA t0, cM t0, cS t0) ≠ (cA' t0, cM' t0, cS' t0) := by
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    by_cases h10 : pA t0 * (cA t0 - γA) / ηA = cM t0 / ηM
    · apply hne h10
      rw [e3, e2]
      exact equation_20_11 hA hM hS (hpS t0 ht0)
    · apply h10
      rw [e1, e2]
      exact equation_20_10 hA hM hS (hpA t0 ht0)
  set F : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) *
    crraUtility θ (stoneGeary_aggregator ηA ηM ηS γA γS (cA t) (cM t) (cS t)) with hF
  set G : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) *
    crraUtility θ (stoneGeary_aggregator ηA ηM ηS γA γS (cA' t) (cM' t) (cS' t)) with hG
  have hFc : ContinuousOn F (Ici 0) := krx_integrand_continuousOn hθ hf.cA_cont hf.cM_cont
    hf.cS_cont (fun t ht => hf.cA_pos t ht) (fun t ht => hf.cM_pos t ht)
    (fun t ht => hf.cS_pos t ht)
  have hGc : ContinuousOn G (Ici 0) := krx_integrand_continuousOn hθ hdA hdM hdS
    (fun t ht => (hpos' t ht).1) (fun t ht => (hpos' t ht).2.1) (fun t ht => (hpos' t ht).2.2)
  have hFG : ∀ t, 0 ≤ t → F t ≤ G t := fun t ht => by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hc := stoneGeary_aggregator_le (ηA := ηA) (ηM := ηM) (ηS := ηS) hA hM hS (hpA t ht)
      (hpS t ht) (hf.cA_pos t ht) (hf.cM_pos t ht) (hf.cS_pos t ht) (le_refl (Z t))
    exact (krx_crra_strictMono hθ).monotoneOn
      (stoneGeary_aggregator_pos (hf.cA_pos t ht) (hf.cM_pos t ht) (hf.cS_pos t ht))
      (stoneGeary_aggregator_pos (hpos' t ht).1 (hpos' t ht).2.1 (hpos' t ht).2.2) hc
  have hFG0 : F t0 < G t0 := by
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
    have hc := stoneGeary_aggregator_lt (ηA := ηA) (ηM := ηM) (ηS := ηS) hA hM hS (hpA t0 ht0)
      (hpS t0 ht0) (hf.cA_pos t0 ht0) (hf.cM_pos t0 ht0) (hf.cS_pos t0 ht0) (le_refl (Z t0)) hne'
    exact krx_crra_strictMono hθ
      (stoneGeary_aggregator_pos (hf.cA_pos t0 ht0) (hf.cM_pos t0 ht0) (hf.cS_pos t0 ht0))
      (stoneGeary_aggregator_pos (hpos' t0 ht0).1 (hpos' t0 ht0).2.1 (hpos' t0 ht0).2.2) hc
  set b := t0 + 1 with hb
  have hb0 : 0 < b := by linarith
  have hsubb : Icc 0 b ⊆ Ici 0 := Icc_subset_Ici_self
  have hlt : ∫ t in (0 : ℝ)..b, F t < ∫ t in (0 : ℝ)..b, G t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hb0
      (hFc.mono hsubb) (hGc.mono hsubb) (fun t ht => hFG t ht.1.le)
      ⟨t0, ⟨ht0, by linarith⟩, hFG0⟩
  set δ := (∫ t in (0 : ℝ)..b, G t) - ∫ t in (0 : ℝ)..b, F t with hδ
  have hδpos : 0 < δ := by linarith
  have hev := hbest a cA' cM' cS' hfeas (δ / 2) (half_pos hδpos)
  obtain ⟨T, hT, hTb⟩ := (hev.and (eventually_ge_atTop b)).exists
  have hint : ∀ {H : ℝ → ℝ}, ContinuousOn H (Ici 0) → ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      IntervalIntegrable H volume x y := fun hH x y hx hxy =>
    (hH.mono (by rw [uIcc_of_le hxy]; exact fun s hs => le_trans hx hs.1)).intervalIntegrable
  have hsplitF := intervalIntegral.integral_add_adjacent_intervals (hint hFc 0 b le_rfl hb0.le)
    (hint hFc b T hb0.le hTb)
  have hsplitG := intervalIntegral.integral_add_adjacent_intervals (hint hGc 0 b le_rfl hb0.le)
    (hint hGc b T hb0.le hTb)
  have htail : ∫ t in b..T, F t ≤ ∫ t in b..T, G t :=
    intervalIntegral.integral_mono_on hTb (hint hFc b T hb0.le hTb) (hint hGc b T hb0.le hTb)
      fun t ht => hFG t (hb0.le.trans ht.1)
  have e1 : krx_objective θ ρ n ηA ηM ηS γA γS cA cM cS T = ∫ t in (0 : ℝ)..T, F t := rfl
  have e2 : krx_objective θ ρ n ηA ηM ηS γA γS cA' cM' cS' T = ∫ t in (0 : ℝ)..T, G t := rfl
  rw [e1, e2] at hT
  linarith

/-- Acemoglu, (20.18), MS p. 819, corrected. Under the costate conditions of the reduced problem
(`μ = A Z^{−ε}` with `A > 0`, `ε ≠ 0`, and `μ̇ = −(r − ρ)μ` for `t ≥ 0`), supernumerary
expenditure and manufacturing consumption `c^M = η^M Z/Ση` grow at the rate `(r − ρ)/ε`,
`ε = 1 − (1 − θ)Ση`, at every `t > 0`. -/
theorem equation_20_18 {ρ A ε ηA ηM ηS : ℝ} {r Z μ : ℝ → ℝ} (hA0 : 0 < A) (hε : ε ≠ 0)
    (hZ : ∀ t, 0 ≤ t → 0 < Z t) (hμ : ∀ t, 0 ≤ t → μ t = A * Z t ^ (-ε))
    (hμd : ∀ t, 0 ≤ t → HasDerivAt μ (-(r t - ρ) * μ t) t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt Z (Z t * ((r t - ρ) / ε)) t ∧
      HasDerivAt (fun s => stoneGeary_demandM ηA ηM ηS (Z s))
        (stoneGeary_demandM ηA ηM ηS (Z t) * ((r t - ρ) / ε)) t := by
  have hZt := hZ t ht.le
  have hrep : ∀ s, 0 ≤ s → Z s = (μ s / A) ^ (-1 / ε) := by
    intro s hs
    rw [hμ s hs, mul_div_cancel_left₀ _ hA0.ne', ← Real.rpow_mul (hZ s hs).le]
    rw [show -ε * (-1 / ε) = 1 by field_simp, Real.rpow_one]
  have hμt : μ t / A = Z t ^ (-ε) := by rw [hμ t ht.le, mul_div_cancel_left₀ _ hA0.ne']
  have hμpos : 0 < μ t / A := by rw [hμt]; exact Real.rpow_pos_of_pos hZt _
  have hd := ((hμd t ht.le).div_const A).rpow_const (p := -1 / ε) (Or.inl hμpos.ne')
  have hZd : HasDerivAt Z (Z t * ((r t - ρ) / ε)) t := by
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hrep s (le_of_lt hs)
    · have hμ0 : μ t ≠ 0 := fun h => by rw [h, zero_div] at hμpos; exact lt_irrefl 0 hμpos
      rw [Real.rpow_sub_one hμpos.ne', ← hrep t ht.le]
      field_simp
  refine ⟨hZd, ?_⟩
  unfold stoneGeary_demandM
  have := (hZd.const_mul ηM).div_const (ηA + ηM + ηS)
  convert this using 1
  ring

/-- The corrected rate `(r − ρ)/(1 − (1 − θ)Ση)` equals the printed `(r − ρ)/θ` iff `r = ρ`,
`θ = 1` or `Ση = 1` (for `θ ≠ 0` and `ε ≠ 0`). -/
theorem equation_20_18_iff_printed {r ρ θ ηA ηM ηS : ℝ} (hθ : θ ≠ 0)
    (hε : stoneGeary_elasticity θ ηA ηM ηS ≠ 0) :
    (r - ρ) / stoneGeary_elasticity θ ηA ηM ηS = (r - ρ) / θ ↔
      r = ρ ∨ θ = 1 ∨ ηA + ηM + ηS = 1 := by
  unfold stoneGeary_elasticity at hε ⊢
  rw [div_eq_div_iff hε hθ]
  constructor
  · intro h
    have : (r - ρ) * ((1 - θ) * (1 - (ηA + ηM + ηS))) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · right; left; linarith
      · right; right; linarith
  · rintro (h | h | h)
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring

end KRXHousehold

end Acemoglu.StructuralChange
