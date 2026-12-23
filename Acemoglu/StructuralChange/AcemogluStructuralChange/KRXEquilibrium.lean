/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXHousehold

/-!
# Kongsamut–Rebelo–Xie: competitive equilibrium (Acemoglu §20.1, MS pp. 816–818)

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 816–818.

* `krx_Economy`, `krx_Admissible`: the parameters of (20.1)–(20.5) and their sign restrictions.
* `krx_Path`, `krx_Equilibrium`: the equilibrium of p. 818 — factor-market clearing (20.6)–(20.7),
  profit maximisation in each sector ((20.12)–(20.13) in all three sectors), goods-market
  clearing (20.8)–(20.9), and household optimality (`krx_HouseholdOptimal`) at assets
  `a = K/L`. (The book lists the prices as `p^A, p^M`; they are `p^A, p^S`.)
* `krx_MaxPrinciple`: the household's reduced costate conditions and transversality condition
  along the path (what Theorem 7.14 would give; necessity is deferred, programme decision 6).
* `krx_equilibrium_of_detrended`: **every solution of the detrended system**
  `k̇ = B^M f(k) − (n + g)k − z − Δ/X(t)` (`Δ = p^Aγ^A − p^Sγ^S`, `z = Z/X`) with the detrended
  costate and transversality conditions, and with the sector-positivity conditions,
  **is an equilibrium** satisfying `krx_MaxPrinciple`; the effective capital–labour ratio of the
  equilibrium is `k`.
  This is the bridge to Chapter 8 (Propositions 8.6–8.7) used for Proposition 20.4 and
  Exercises 20.4–20.6.
* `equation_20_14`: in every equilibrium (20.14) holds at `t = 0` (it is implied by the domain of
  the aggregator).
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth

section KRXEquilibrium

/-- The parameters of the Kongsamut–Rebelo–Xie economy, (20.1)–(20.5): CRRA `θ`, discount `ρ`,
population growth `n`, labour-augmenting growth `g`, Stone–Geary `η^j, γ^A, γ^S`, sectoral
productivities `B^j`, initial population `L(0)`, technology `X(0)`, capital `K(0)`, and the
intensive production function `f(k) = F(k, 1)`. -/
structure krx_Economy where
  θ : ℝ
  ρ : ℝ
  n : ℝ
  g : ℝ
  ηA : ℝ
  ηM : ℝ
  ηS : ℝ
  γA : ℝ
  γS : ℝ
  BA : ℝ
  BM : ℝ
  BS : ℝ
  L0 : ℝ
  X0 : ℝ
  K0 : ℝ
  f : ℝ → ℝ

/-- Sign restrictions: `η^j, B^j, L(0), X(0) > 0`, `γ^A, γ^S ≥ 0`, `θ ≠ 1`, and
`ε = 1 − (1 − θ)Ση > 0` (concavity of reduced utility; `θ > 0` when `Ση = 1`). -/
structure krx_Admissible (E : krx_Economy) : Prop where
  ηA_pos : 0 < E.ηA
  ηM_pos : 0 < E.ηM
  ηS_pos : 0 < E.ηS
  γA_nonneg : 0 ≤ E.γA
  γS_nonneg : 0 ≤ E.γS
  BA_pos : 0 < E.BA
  BM_pos : 0 < E.BM
  BS_pos : 0 < E.BS
  L0_pos : 0 < E.L0
  X0_pos : 0 < E.X0
  θ_ne_one : E.θ ≠ 1
  ε_pos : 0 < stoneGeary_elasticity E.θ E.ηA E.ηM E.ηS

/-- (20.5): `X(t) = X(0)e^{gt}`. -/
noncomputable def krx_X (E : krx_Economy) (t : ℝ) : ℝ := E.X0 * Real.exp (E.g * t)

/-- (20.1): `L(t) = L(0)e^{nt}`. -/
noncomputable def krx_L (E : krx_Economy) (t : ℝ) : ℝ := E.L0 * Real.exp (E.n * t)

/-- The equilibrium price of agriculture (20.16), `B^M/B^A`. -/
noncomputable def krx_pA (E : krx_Economy) : ℝ := E.BM / E.BA

/-- The equilibrium price of services (20.17), `B^M/B^S`. -/
noncomputable def krx_pS (E : krx_Economy) : ℝ := E.BM / E.BS

/-- The per-capita subsistence cost `Δ = p^Aγ^A − p^Sγ^S = B^M(γ^A/B^A − γ^S/B^S)` at the
prices (20.16)–(20.17); condition (20.21) is `Δ = 0`. -/
noncomputable def krx_Δ (E : krx_Economy) : ℝ := krx_pA E * E.γA - krx_pS E * E.γS

/-- `ε = 1 − (1 − θ)(η^A + η^M + η^S)`. -/
noncomputable def krx_ε (E : krx_Economy) : ℝ := stoneGeary_elasticity E.θ E.ηA E.ηM E.ηS

/-- The scale `A` of reduced utility at the prices (20.16)–(20.17). -/
noncomputable def krx_scale (E : krx_Economy) : ℝ :=
  stoneGeary_scale E.θ E.ηA E.ηM E.ηS (krx_pA E) (krx_pS E)

/-- Paths of an allocation and prices: capital, sectoral factors, per-capita consumptions,
the prices `p^A, p^S` (manufactures numeraire), the interest rate and the wage. -/
structure krx_Path where
  K : ℝ → ℝ
  KA : ℝ → ℝ
  KM : ℝ → ℝ
  KS : ℝ → ℝ
  LA : ℝ → ℝ
  LM : ℝ → ℝ
  LS : ℝ → ℝ
  cA : ℝ → ℝ
  cM : ℝ → ℝ
  cS : ℝ → ℝ
  pA : ℝ → ℝ
  pS : ℝ → ℝ
  r : ℝ → ℝ
  w : ℝ → ℝ

/-- Acemoglu, §20.1, MS p. 818: a competitive equilibrium. For all `t ≥ 0`: (20.6)–(20.7);
all sectors active; factor prices equal value marginal products in every sector
((20.12)–(20.13), profit maximisation with `F(K, N) = N f(K/N)`); `K(0) = K₀` and the
manufacturing market (20.8) `K̇ + c^M L = Y^M`; the agriculture and services markets (20.9); and
the household plan with assets `a = K/L` is optimal given prices. -/
structure krx_Equilibrium (E : krx_Economy) (P : krx_Path) : Prop where
  capital : ∀ t, 0 ≤ t → P.KA t + P.KM t + P.KS t = P.K t
  labour : ∀ t, 0 ≤ t → P.LA t + P.LM t + P.LS t = krx_L E t
  KA_pos : ∀ t, 0 ≤ t → 0 < P.KA t
  KM_pos : ∀ t, 0 ≤ t → 0 < P.KM t
  KS_pos : ∀ t, 0 ≤ t → 0 < P.KS t
  LA_pos : ∀ t, 0 ≤ t → 0 < P.LA t
  LM_pos : ∀ t, 0 ≤ t → 0 < P.LM t
  LS_pos : ∀ t, 0 ≤ t → 0 < P.LS t
  rA : ∀ t, 0 ≤ t → P.r t = P.pA t * E.BA * deriv E.f (P.KA t / (krx_X E t * P.LA t))
  rM : ∀ t, 0 ≤ t → P.r t = E.BM * deriv E.f (P.KM t / (krx_X E t * P.LM t))
  rS : ∀ t, 0 ≤ t → P.r t = P.pS t * E.BS * deriv E.f (P.KS t / (krx_X E t * P.LS t))
  wA : ∀ t, 0 ≤ t → P.w t = P.pA t * E.BA * krx_X E t *
    (E.f (P.KA t / (krx_X E t * P.LA t)) -
      P.KA t / (krx_X E t * P.LA t) * deriv E.f (P.KA t / (krx_X E t * P.LA t)))
  wM : ∀ t, 0 ≤ t → P.w t = E.BM * krx_X E t *
    (E.f (P.KM t / (krx_X E t * P.LM t)) -
      P.KM t / (krx_X E t * P.LM t) * deriv E.f (P.KM t / (krx_X E t * P.LM t)))
  wS : ∀ t, 0 ≤ t → P.w t = P.pS t * E.BS * krx_X E t *
    (E.f (P.KS t / (krx_X E t * P.LS t)) -
      P.KS t / (krx_X E t * P.LS t) * deriv E.f (P.KS t / (krx_X E t * P.LS t)))
  init : P.K 0 = E.K0
  manufacturing : ∀ t, 0 ≤ t → HasDerivAt P.K
    (E.BM * (krx_X E t * P.LM t) * E.f (P.KM t / (krx_X E t * P.LM t)) -
      P.cM t * krx_L E t) t
  agriculture : ∀ t, 0 ≤ t →
    P.cA t * krx_L E t = E.BA * (krx_X E t * P.LA t) * E.f (P.KA t / (krx_X E t * P.LA t))
  services : ∀ t, 0 ≤ t →
    P.cS t * krx_L E t = E.BS * (krx_X E t * P.LS t) * E.f (P.KS t / (krx_X E t * P.LS t))
  household : krx_HouseholdOptimal E.θ E.ρ E.n E.ηA E.ηM E.ηS E.γA E.γS P.r P.w P.pA P.pS
    (E.K0 / E.L0) (fun t => P.K t / krx_L E t) P.cA P.cM P.cS

/-- Supernumerary expenditure along a path, at the equilibrium prices (20.16)–(20.17). -/
noncomputable def krx_Z (E : krx_Economy) (P : krx_Path) (t : ℝ) : ℝ :=
  stoneGeary_supernumerary E.γA E.γS (krx_pA E) (krx_pS E) (P.cA t) (P.cM t) (P.cS t)

/-- The household's reduced maximum-principle conditions along the path: a costate
`μ = A Z^{−ε}` with `μ̇ = −(r − ρ)μ` for `t ≥ 0` and the transversality condition
`e^{−(ρ−n)t}μ(t)a(t) → 0`, `a = K/L`. By `krx_household_sufficiency` these imply household
optimality; that optimality implies them is Pontryagin/TVC necessity (deferred). -/
def krx_MaxPrinciple (E : krx_Economy) (P : krx_Path) : Prop :=
  ∃ μ : ℝ → ℝ, (∀ t, 0 ≤ t → μ t = krx_scale E * krx_Z E P t ^ (-krx_ε E)) ∧
    (∀ t, 0 ≤ t → HasDerivAt μ (-(P.r t - E.ρ) * μ t) t) ∧
    Tendsto (fun t => Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t)) atTop (𝓝 0)

theorem krx_X_pos {E : krx_Economy} (hE : krx_Admissible E) (t : ℝ) : 0 < krx_X E t :=
  mul_pos hE.X0_pos (Real.exp_pos _)

theorem krx_L_pos {E : krx_Economy} (hE : krx_Admissible E) (t : ℝ) : 0 < krx_L E t :=
  mul_pos hE.L0_pos (Real.exp_pos _)

theorem krx_X_hasDerivAt (E : krx_Economy) (t : ℝ) :
    HasDerivAt (krx_X E) (E.g * krx_X E t) t := by
  unfold krx_X
  have := (((hasDerivAt_id' t).const_mul E.g).exp).const_mul E.X0
  convert this using 1
  ring

theorem krx_L_hasDerivAt (E : krx_Economy) (t : ℝ) :
    HasDerivAt (krx_L E) (E.n * krx_L E t) t := by
  unfold krx_L
  have := (((hasDerivAt_id' t).const_mul E.n).exp).const_mul E.L0
  convert this using 1
  ring

theorem krx_pA_pos {E : krx_Economy} (hE : krx_Admissible E) : 0 < krx_pA E :=
  div_pos hE.BM_pos hE.BA_pos

theorem krx_pS_pos {E : krx_Economy} (hE : krx_Admissible E) : 0 < krx_pS E :=
  div_pos hE.BM_pos hE.BS_pos

/-- Condition (20.21) `γ^A/B^A = γ^S/B^S` is `Δ = 0`. -/
theorem krx_Δ_eq_zero_iff {E : krx_Economy} (hE : krx_Admissible E) :
    krx_Δ E = 0 ↔ E.γA / E.BA = E.γS / E.BS := by
  unfold krx_Δ krx_pA krx_pS
  have h1 := hE.BA_pos
  have h2 := hE.BS_pos
  have h3 := hE.BM_pos
  constructor
  · intro h
    have : E.BM * (E.γA / E.BA - E.γS / E.BS) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  · intro h
    have : E.BM / E.BA * E.γA = E.BM * (E.γA / E.BA) := by ring
    rw [this, h]
    ring

/-- The path built from a detrended solution `(k, z)`: `K = kXL`, `Z = zX`, Stone–Geary demands
at `Z`, sectoral employment from the goods markets, `K^j = kXL^j`, prices (20.16)–(20.17),
`r = B^M f'(k)`, `w = B^M X (f(k) − k f'(k))`. -/
noncomputable def krx_detrendedPath (E : krx_Economy) (k c : ℝ → ℝ) : krx_Path where
  K := fun t => k t * krx_X E t * krx_L E t
  KA := fun t => k t * krx_X E t *
    (stoneGeary_demandA E.ηA E.ηM E.ηS E.γA (krx_pA E) (c t * krx_X E t) * krx_L E t /
      (E.BA * krx_X E t * E.f (k t)))
  KM := fun t => k t * krx_X E t * (krx_L E t -
    stoneGeary_demandA E.ηA E.ηM E.ηS E.γA (krx_pA E) (c t * krx_X E t) * krx_L E t /
      (E.BA * krx_X E t * E.f (k t)) -
    stoneGeary_demandS E.ηA E.ηM E.ηS E.γS (krx_pS E) (c t * krx_X E t) * krx_L E t /
      (E.BS * krx_X E t * E.f (k t)))
  KS := fun t => k t * krx_X E t *
    (stoneGeary_demandS E.ηA E.ηM E.ηS E.γS (krx_pS E) (c t * krx_X E t) * krx_L E t /
      (E.BS * krx_X E t * E.f (k t)))
  LA := fun t => stoneGeary_demandA E.ηA E.ηM E.ηS E.γA (krx_pA E) (c t * krx_X E t) *
    krx_L E t / (E.BA * krx_X E t * E.f (k t))
  LM := fun t => krx_L E t -
    stoneGeary_demandA E.ηA E.ηM E.ηS E.γA (krx_pA E) (c t * krx_X E t) * krx_L E t /
      (E.BA * krx_X E t * E.f (k t)) -
    stoneGeary_demandS E.ηA E.ηM E.ηS E.γS (krx_pS E) (c t * krx_X E t) * krx_L E t /
      (E.BS * krx_X E t * E.f (k t))
  LS := fun t => stoneGeary_demandS E.ηA E.ηM E.ηS E.γS (krx_pS E) (c t * krx_X E t) *
    krx_L E t / (E.BS * krx_X E t * E.f (k t))
  cA := fun t => stoneGeary_demandA E.ηA E.ηM E.ηS E.γA (krx_pA E) (c t * krx_X E t)
  cM := fun t => stoneGeary_demandM E.ηA E.ηM E.ηS (c t * krx_X E t)
  cS := fun t => stoneGeary_demandS E.ηA E.ηM E.ηS E.γS (krx_pS E) (c t * krx_X E t)
  pA := fun _ => krx_pA E
  pS := fun _ => krx_pS E
  r := fun t => E.BM * deriv E.f (k (max t 0))
  w := fun t => E.BM * krx_X E t * (E.f (k t) - k t * deriv E.f (k t))

/-- **Detrended solutions are equilibria.** Let `(k, z, μ̃)` solve, for `t ≥ 0`, the detrended
system `k̇ = B^M f(k) − (n + g)k − z − Δ/X(t)`, `μ̃ = e^{−dt}z^{−ε}` with `d = ρ − n − (1 − ε)g`,
`μ̃̇ = −μ̃(B^M f'(k) − (n + g))`, and the detrended transversality condition `μ̃k → 0`, with
`k, z > 0`, `f(k) > 0`, `f'` continuous on `(0, ∞)`, `K(0) = k(0)X(0)L(0)`, services demand
positive and manufacturing employment positive. Then the path `krx_detrendedPath E k z` is a
competitive equilibrium that satisfies the household's maximum-principle conditions, and its
effective capital–labour ratio is `k`. -/
theorem krx_equilibrium_of_detrended {E : krx_Economy} (hE : krx_Admissible E) {k c μ : ℝ → ℝ}
    (hfc : ContinuousOn (deriv E.f) (Ioi 0)) (hk : ∀ t, 0 ≤ t → 0 < k t)
    (hfk : ∀ t, 0 ≤ t → 0 < E.f (k t))
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k
      (E.BM * E.f (k t) - (E.n + E.g) * k t - c t - krx_Δ E / krx_X E t) t)
    (hc : ∀ t, 0 ≤ t → 0 < c t) (hcc : ContinuousOn c (Ici 0))
    (hμ : ∀ t, 0 ≤ t →
      μ t = Real.exp (-(E.ρ - E.n - (1 - krx_ε E) * E.g) * t) * c t ^ (-krx_ε E))
    (hμd : ∀ t, 0 ≤ t →
      HasDerivAt μ (-(μ t * (E.BM * deriv E.f (k t) - (E.n + E.g)))) t)
    (htvc : Tendsto (fun t => μ t * k t) atTop (𝓝 0)) (hK0 : E.K0 = k 0 * E.X0 * E.L0)
    (hserv : ∀ t, 0 ≤ t →
      E.γS < E.ηS * (c t * krx_X E t) / ((E.ηA + E.ηM + E.ηS) * krx_pS E))
    (hman : ∀ t, 0 ≤ t → (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * c t + krx_Δ E / krx_X E t <
      E.BM * E.f (k t)) :
    krx_Equilibrium E (krx_detrendedPath E k c) ∧ krx_MaxPrinciple E (krx_detrendedPath E k c) ∧
      ∀ t, 0 ≤ t → (krx_detrendedPath E k c).K t / (krx_X E t * krx_L E t) = k t := by
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by linarith
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hBA := hE.BA_pos
  have hBM := hE.BM_pos
  have hBS := hE.BS_pos
  have hX := krx_X_pos hE
  have hL := krx_L_pos hE
  set P := krx_detrendedPath E k c with hP
  set Z : ℝ → ℝ := fun t => c t * krx_X E t with hZ
  have hZpos : ∀ t, 0 ≤ t → 0 < Z t := fun t ht => mul_pos (hc t ht) (hX t)
  -- consumption facts
  have hcA : ∀ t, 0 ≤ t → E.γA < P.cA t := fun t ht =>
    (stoneGeary_demand_pos (γS := E.γS) hA hM hS hpA hpS (hZpos t ht)).1
  have hcApos : ∀ t, 0 ≤ t → 0 < P.cA t := fun t ht => lt_of_le_of_lt hE.γA_nonneg (hcA t ht)
  have hcSpos : ∀ t, 0 ≤ t → 0 < P.cS t := fun t ht => by
    simp only [hP, krx_detrendedPath, stoneGeary_demandS]
    have := hserv t ht
    linarith
  have hexp : ∀ t, krx_pA E * P.cA t + P.cM t + krx_pS E * P.cS t = Z t + krx_Δ E := fun t =>
    stoneGeary_demand_expenditure hA hM hS hpA hpS
  have hcM : ∀ t, P.cM t = E.ηM / (E.ηA + E.ηM + E.ηS) * Z t := fun t => by
    simp only [hP, krx_detrendedPath, stoneGeary_demandM, hZ]
    field_simp
  -- employment
  have hLA : ∀ t, 0 ≤ t → 0 < P.LA t := fun t ht => by
    simp only [hP, krx_detrendedPath]
    have := hcApos t ht
    have := hfk t ht
    have := hX t
    have := hL t
    positivity
  have hLS : ∀ t, 0 ≤ t → 0 < P.LS t := fun t ht => by
    simp only [hP, krx_detrendedPath]
    have := hcSpos t ht
    have := hfk t ht
    have := hX t
    have := hL t
    positivity
  have hLsum : ∀ t, 0 ≤ t → P.LA t + P.LM t + P.LS t = krx_L E t := fun t _ => by
    simp only [hP, krx_detrendedPath]
    ring
  -- `B^M X L^M f(k) = B^M X L f(k) − L (p^A c^A + p^S c^S)`
  have hYM : ∀ t, 0 ≤ t → E.BM * (krx_X E t * P.LM t) * E.f (k t) =
      E.BM * krx_X E t * krx_L E t * E.f (k t) -
        krx_L E t * (krx_pA E * P.cA t + krx_pS E * P.cS t) := fun t ht => by
    have := hfk t ht
    have := hX t
    simp only [hP, krx_detrendedPath, krx_pA, krx_pS]
    field_simp
    ring
  have hLM : ∀ t, 0 ≤ t → 0 < P.LM t := fun t ht => by
    have h1 := hYM t ht
    have h2 : krx_pA E * P.cA t + krx_pS E * P.cS t =
        (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * Z t + krx_Δ E := by
      have := hexp t
      rw [hcM t] at this
      field_simp at this ⊢
      linarith
    have h3 : 0 < E.BM * (krx_X E t * P.LM t) * E.f (k t) := by
      rw [h1, h2]
      have := hman t ht
      have hXt := hX t
      have hLt := hL t
      have : (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * Z t + krx_Δ E <
          E.BM * krx_X E t * E.f (k t) := by
        have e : (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * Z t + krx_Δ E =
            ((E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * c t + krx_Δ E / krx_X E t) * krx_X E t := by
          simp only [hZ]; field_simp
        rw [e]
        have := mul_lt_mul_of_pos_right (hman t ht) hXt
        linarith
      nlinarith
    have hfkt := hfk t ht
    have hXt := hX t
    by_contra hneg
    have hneg' := not_lt.mp hneg
    have : E.BM * (krx_X E t * P.LM t) * E.f (k t) ≤ 0 := by
      have : krx_X E t * P.LM t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hXt.le hneg'
      have := mul_nonpos_of_nonneg_of_nonpos hBM.le this
      exact mul_nonpos_of_nonpos_of_nonneg this hfkt.le
    linarith
  -- sectoral capital–labour ratios all equal `k`
  have hKAe : ∀ t, P.KA t = k t * (krx_X E t * P.LA t) := fun t => by
    simp only [hP, krx_detrendedPath]; ring
  have hKMe : ∀ t, P.KM t = k t * (krx_X E t * P.LM t) := fun t => by
    simp only [hP, krx_detrendedPath]; ring
  have hKSe : ∀ t, P.KS t = k t * (krx_X E t * P.LS t) := fun t => by
    simp only [hP, krx_detrendedPath]; ring
  have hkA : ∀ t, 0 ≤ t → P.KA t / (krx_X E t * P.LA t) = k t := fun t ht => by
    rw [hKAe t, mul_div_cancel_right₀ _ (mul_pos (hX t) (hLA t ht)).ne']
  have hkM : ∀ t, 0 ≤ t → P.KM t / (krx_X E t * P.LM t) = k t := fun t ht => by
    rw [hKMe t, mul_div_cancel_right₀ _ (mul_pos (hX t) (hLM t ht)).ne']
  have hkS : ∀ t, 0 ≤ t → P.KS t / (krx_X E t * P.LS t) = k t := fun t ht => by
    rw [hKSe t, mul_div_cancel_right₀ _ (mul_pos (hX t) (hLS t ht)).ne']
  have hmax : ∀ t, 0 ≤ t → k (max t 0) = k t := fun t ht => by rw [max_eq_left ht]
  -- continuity of `r`
  have hkc : ContinuousOn k (Ici 0) := fun t ht => (hkd t ht).continuousAt.continuousWithinAt
  have hr : Continuous P.r := by
    have h1 : Continuous fun t : ℝ => k (max t 0) :=
      hkc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
    have h2 : Continuous fun t : ℝ => deriv E.f (k (max t 0)) :=
      hfc.comp_continuous h1 fun t => hk _ (le_max_right t 0)
    exact continuous_const.mul h2
  -- the household
  have haeq : (fun t => P.K t / krx_L E t) = fun t => k t * krx_X E t := by
    funext t
    have := hL t
    simp only [hP, krx_detrendedPath]
    field_simp
  set d := E.ρ - E.n - (1 - krx_ε E) * E.g with hd
  set C := krx_scale E * E.X0 ^ (-krx_ε E) with hC
  set μh : ℝ → ℝ := fun t => C * Real.exp ((d - krx_ε E * E.g) * t) * μ t with hμh
  have hμhZ : ∀ t, 0 ≤ t → μh t = krx_scale E * Z t ^ (-krx_ε E) := fun t ht => by
    simp only [hμh, hZ, hC, hμ t ht, krx_X]
    rw [Real.mul_rpow (hc t ht).le (mul_pos hE.X0_pos (Real.exp_pos _)).le,
      Real.mul_rpow hE.X0_pos.le (Real.exp_pos _).le,
      ← Real.exp_mul]
    have : Real.exp ((d - krx_ε E * E.g) * t) * Real.exp (-d * t) =
        Real.exp (E.g * t * -krx_ε E) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show krx_scale E * E.X0 ^ (-krx_ε E) * Real.exp ((d - krx_ε E * E.g) * t) *
        (Real.exp (-d * t) * c t ^ (-krx_ε E)) = krx_scale E * E.X0 ^ (-krx_ε E) *
        (Real.exp ((d - krx_ε E * E.g) * t) * Real.exp (-d * t)) * c t ^ (-krx_ε E) by ring,
      this]
    ring
  have hμhd : ∀ t, 0 ≤ t → HasDerivAt μh (-(P.r t - E.ρ) * μh t) t := fun t ht => by
    have he : HasDerivAt (fun s => Real.exp ((d - krx_ε E * E.g) * s))
        (Real.exp ((d - krx_ε E * E.g) * t) * (d - krx_ε E * E.g)) t := by
      simpa using ((hasDerivAt_id t).const_mul (d - krx_ε E * E.g)).exp
    have := (he.const_mul C).mul (hμd t ht)
    refine this.congr_deriv ?_
    simp only [hμh, hP, krx_detrendedPath, hmax t ht, hd, krx_ε]
    ring
  have hbudget : ∀ t, 0 ≤ t → HasDerivAt (fun t => k t * krx_X E t)
      ((P.r t - E.n) * (k t * krx_X E t) + (P.w t - (krx_pA E * E.γA - krx_pS E * E.γS)) -
        Z t) t := fun t ht => by
    have := (hkd t ht).mul (krx_X_hasDerivAt E t)
    refine this.congr_deriv ?_
    have := hX t
    simp only [hP, krx_detrendedPath, hmax t ht, hZ, krx_Δ]
    field_simp
    ring
  have htvch : Tendsto (fun t => Real.exp (-(E.ρ - E.n) * t) * μh t * (k t * krx_X E t)) atTop
      (𝓝 0) := by
    have h := htvc.const_mul (C * E.X0)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards with t
    simp only [hμh, krx_X]
    have : Real.exp (-(E.ρ - E.n) * t) * Real.exp ((d - krx_ε E * E.g) * t) *
        Real.exp (E.g * t) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      congr 1
      simp only [hd]
      ring
    calc C * E.X0 * (μ t * k t)
        = C * E.X0 * (μ t * k t) * (Real.exp (-(E.ρ - E.n) * t) *
          Real.exp ((d - krx_ε E * E.g) * t) * Real.exp (E.g * t)) := by rw [this, mul_one]
      _ = _ := by ring
  have hZc : ContinuousOn Z (Ici 0) :=
    hcc.mul (Continuous.continuousOn (by unfold krx_X; fun_prop))
  have hhh := krx_household_sufficiency (a0 := E.K0 / E.L0) (γA := E.γA) (γS := E.γS)
    (w := P.w) hE.θ_ne_one hA hM hS hpA hpS hE.ε_pos hr
    (by simp only [hK0, krx_X, mul_zero, Real.exp_zero, mul_one]
        field_simp [hE.L0_pos.ne'])
    hZpos hZc hbudget hμhZ hμhd htvch
  have hZeq : ∀ t, krx_Z E P t = Z t := fun t =>
    stoneGeary_demand_supernumerary hA hM hS hpA hpS
  refine ⟨⟨fun t _ => ?_, hLsum, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, hLA, hLM, hLS,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩,
    ⟨μh, fun t ht => by rw [hZeq t]; exact hμhZ t ht, hμhd, ?_⟩, fun t ht => ?_⟩
  · simp only [hP, krx_detrendedPath]; ring
  · rw [hKAe t]; exact mul_pos (hk t ht) (mul_pos (hX t) (hLA t ht))
  · rw [hKMe t]; exact mul_pos (hk t ht) (mul_pos (hX t) (hLM t ht))
  · rw [hKSe t]; exact mul_pos (hk t ht) (mul_pos (hX t) (hLS t ht))
  · rw [hkA t ht]; simp only [hP, krx_detrendedPath, hmax t ht, krx_pA]; field_simp
  · rw [hkM t ht]; simp only [hP, krx_detrendedPath, hmax t ht]
  · rw [hkS t ht]; simp only [hP, krx_detrendedPath, hmax t ht, krx_pS]; field_simp
  · rw [hkA t ht]; simp only [hP, krx_detrendedPath, krx_pA]; field_simp
  · rw [hkM t ht]; simp only [hP, krx_detrendedPath]
  · rw [hkS t ht]; simp only [hP, krx_detrendedPath, krx_pS]; field_simp
  · simp only [hP, krx_detrendedPath, hK0, krx_X, krx_L, mul_zero, Real.exp_zero, mul_one]
  · rw [hkM t ht, hYM t ht]
    have h1 := ((hkd t ht).mul (krx_X_hasDerivAt E t)).mul (krx_L_hasDerivAt E t)
    refine h1.congr_deriv ?_
    have e := hexp t
    have hΔX : krx_Δ E / krx_X E t * krx_X E t = krx_Δ E := div_mul_cancel₀ _ (hX t).ne'
    simp only [hZ] at e
    simp only [Pi.mul_apply]
    linear_combination (krx_L E t) * e - (krx_L E t) * hΔX
  · rw [hkA t ht]
    have := hfk t ht
    have := hX t
    simp only [hP, krx_detrendedPath]
    field_simp
  · rw [hkS t ht]
    have := hfk t ht
    have := hX t
    simp only [hP, krx_detrendedPath]
    field_simp
  · rw [haeq]
    exact hhh
  · refine htvch.congr fun t => ?_
    rw [congrFun haeq t]
  · have := hX t
    have := hL t
    simp only [hP, krx_detrendedPath]
    field_simp

/-- Acemoglu, (20.14), MS p. 818: in every equilibrium
`B^A F(K^A(0), X(0)L^A(0)) > γ^A L(0)` (it follows from `c^A(0) > γ^A` and the agricultural
market (20.9)). -/
theorem equation_20_14 {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (h : krx_Equilibrium E P) :
    E.γA * E.L0 < E.BA * (E.X0 * P.LA 0) * E.f (P.KA 0 / (E.X0 * P.LA 0)) := by
  have h1 := h.agriculture 0 le_rfl
  have h2 := h.household.1.cA_pos 0 le_rfl
  simp only [krx_X, krx_L, mul_zero, Real.exp_zero, mul_one] at h1
  rw [← h1]
  exact mul_lt_mul_of_pos_right h2 hE.L0_pos

end KRXEquilibrium

end Acemoglu.StructuralChange
