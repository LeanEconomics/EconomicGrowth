import Mathlib
import AcemogluNeoclassicalGrowth
import MWGGeneralEquilibriumExamples.TwoByTwo
import AcemogluOptimalControl.StableManifoldFlows
import AcemogluNeoclassicalGrowth.Household
import AcemogluExpandingVariety.LabEquipmentEquilibrium
import AcemogluOptimalControl.StableManifoldJump
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Kongsamut–Rebelo–Xie: preferences and technology (Acemoglu §20.1, static part)

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 813–819, and Exercises 20.1
and 20.2.

**Stone–Geary preferences (20.3).** `stoneGeary_aggregator` is
`(c^A − γ^A)^{η^A} (c^M)^{η^M} (c^S + γ^S)^{η^S}`. With prices `p^A, 1, p^S` and *supernumerary
expenditure* `Z = p^A(c^A − γ^A) + c^M + p^S(c^S + γ^S)`, the demands are
`p^A(c^A − γ^A) = η^A Z/Ση`, `c^M = η^M Z/Ση`, `p^S(c^S + γ^S) = η^S Z/Ση`
(`stoneGeary_demandA`, `stoneGeary_demandM`, `stoneGeary_demandS`).
* (20.10)–(20.11) hold at these demands (`equation_20_10`, `equation_20_11`), and the two
  conditions together with the budget pin the bundle down (`stoneGeary_foc_unique`).
* The demands maximise the aggregator over every bundle with `c^A > γ^A`, `c^M > 0`,
  `c^S + γ^S > 0` costing no more, strictly unless the bundle is the demand bundle
  (`stoneGeary_aggregator_le`, `stoneGeary_aggregator_lt`; proved from `log x ≤ x − 1`).
* Indirect aggregator `κ Z^{Ση}` (`stoneGeary_aggregator_demand`, `stoneGeary_kappa`).
* Exercise 20.1 (1), Engel's law: the budget share of food is strictly decreasing in total
  expenditure when `γ^A > 0` (`exercise_20_1`); the services share is strictly increasing
  (`exercise_20_1_services`); the manufacturing share is constant iff `p^Aγ^A = p^Sγ^S`, which at
  the prices (20.16)–(20.17) is condition (20.21) (`exercise_20_1_manufacturing`).

**Technology (20.4).** Each sector produces `B^j F(K^j, X L^j)` with `F(K, N) = N f(K/N)`.
* (20.12)–(20.13): the marginal products are `B f'(k)` and `B X (f(k) − k f'(k))`
  (`krx_marginal_products`).
* `krx_wage_strictMono`: `f(k) − k f'(k)` is strictly increasing and exceeds `f(0)` (strict
  concavity), so the factor-price ratio `w/r` determines `k`.
* Proposition 20.1 (Exercise 20.2): equal sectoral effective capital–labour ratios (20.15) and
  the prices (20.16)–(20.17) (`proposition_20_1`, `exercise_20_2`). The value of output is
  `B^M X L f(k) = rK + wL` (`krx_output_value`).
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology

section KRXPreferences

/-- Acemoglu, (20.3), MS p. 815: the Stone–Geary consumption aggregator
`c = (c^A − γ^A)^{η^A} (c^M)^{η^M} (c^S + γ^S)^{η^S}`. -/
noncomputable def stoneGeary_aggregator (ηA ηM ηS γA γS cA cM cS : ℝ) : ℝ :=
  (cA - γA) ^ ηA * cM ^ ηM * (cS + γS) ^ ηS

/-- Supernumerary expenditure `p^A(c^A − γ^A) + c^M + p^S(c^S + γ^S)` (manufactures numeraire):
spending in excess of the subsistence cost `p^Aγ^A − p^Sγ^S`. -/
def stoneGeary_supernumerary (γA γS pA pS cA cM cS : ℝ) : ℝ :=
  pA * (cA - γA) + cM + pS * (cS + γS)

/-- Stone–Geary demand for agriculture at supernumerary expenditure `Z`:
`c^A = γ^A + η^A Z/(Ση p^A)`. -/
noncomputable def stoneGeary_demandA (ηA ηM ηS γA pA Z : ℝ) : ℝ :=
  γA + ηA * Z / ((ηA + ηM + ηS) * pA)

/-- Stone–Geary demand for manufactures: `c^M = η^M Z/Ση`. -/
noncomputable def stoneGeary_demandM (ηA ηM ηS Z : ℝ) : ℝ :=
  ηM * Z / (ηA + ηM + ηS)

/-- Stone–Geary demand for services: `c^S = η^S Z/(Ση p^S) − γ^S`. -/
noncomputable def stoneGeary_demandS (ηA ηM ηS γS pS Z : ℝ) : ℝ :=
  ηS * Z / ((ηA + ηM + ηS) * pS) - γS

/-- The constant of the indirect aggregator,
`κ = (η^A/(Ση p^A))^{η^A} (η^M/Ση)^{η^M} (η^S/(Ση p^S))^{η^S}`. -/
noncomputable def stoneGeary_kappa (ηA ηM ηS pA pS : ℝ) : ℝ :=
  (ηA / ((ηA + ηM + ηS) * pA)) ^ ηA * (ηM / (ηA + ηM + ηS)) ^ ηM *
    (ηS / ((ηA + ηM + ηS) * pS)) ^ ηS

/-- The demand bundle exhausts supernumerary expenditure `Z`. -/
theorem stoneGeary_demand_supernumerary {ηA ηM ηS γA γS pA pS Z : ℝ} (hA : 0 < ηA)
    (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) :
    stoneGeary_supernumerary γA γS pA pS (stoneGeary_demandA ηA ηM ηS γA pA Z)
      (stoneGeary_demandM ηA ηM ηS Z) (stoneGeary_demandS ηA ηM ηS γS pS Z) = Z := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  unfold stoneGeary_supernumerary stoneGeary_demandA stoneGeary_demandM stoneGeary_demandS
  field_simp
  ring

/-- Total expenditure on the demand bundle is `Z + p^Aγ^A − p^Sγ^S`. -/
theorem stoneGeary_demand_expenditure {ηA ηM ηS γA γS pA pS Z : ℝ} (hA : 0 < ηA)
    (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) :
    pA * stoneGeary_demandA ηA ηM ηS γA pA Z + stoneGeary_demandM ηA ηM ηS Z +
      pS * stoneGeary_demandS ηA ηM ηS γS pS Z = Z + (pA * γA - pS * γS) := by
  have h := stoneGeary_demand_supernumerary (γA := γA) (γS := γS) (Z := Z) hA hM hS hpA hpS
  unfold stoneGeary_supernumerary at h
  linarith

/-- With `Z > 0` the demand bundle lies in the domain of (20.3):
`c^A > γ^A`, `c^M > 0`, `c^S + γ^S > 0`. -/
theorem stoneGeary_demand_pos {ηA ηM ηS γA γS pA pS Z : ℝ} (hA : 0 < ηA) (hM : 0 < ηM)
    (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) (hZ : 0 < Z) :
    γA < stoneGeary_demandA ηA ηM ηS γA pA Z ∧ 0 < stoneGeary_demandM ηA ηM ηS Z ∧
      0 < stoneGeary_demandS ηA ηM ηS γS pS Z + γS := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold stoneGeary_demandA
    have : 0 < ηA * Z / ((ηA + ηM + ηS) * pA) := by positivity
    linarith
  · unfold stoneGeary_demandM
    positivity
  · unfold stoneGeary_demandS
    have : 0 < ηS * Z / ((ηA + ηM + ηS) * pS) := by positivity
    linarith

/-- Acemoglu, (20.10), MS p. 817: at the Stone–Geary demands
`p^A(c^A − γ^A)/η^A = c^M/η^M`. -/
theorem equation_20_10 {ηA ηM ηS γA pA Z : ℝ} (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS)
    (hpA : 0 < pA) :
    pA * (stoneGeary_demandA ηA ηM ηS γA pA Z - γA) / ηA =
      stoneGeary_demandM ηA ηM ηS Z / ηM := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  unfold stoneGeary_demandA stoneGeary_demandM
  field_simp
  ring

/-- Acemoglu, (20.11), MS p. 817: at the Stone–Geary demands
`p^S(c^S + γ^S)/η^S = c^M/η^M`. -/
theorem equation_20_11 {ηA ηM ηS γS pS Z : ℝ} (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS)
    (hpS : 0 < pS) :
    pS * (stoneGeary_demandS ηA ηM ηS γS pS Z + γS) / ηS =
      stoneGeary_demandM ηA ηM ηS Z / ηM := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  unfold stoneGeary_demandS stoneGeary_demandM
  field_simp
  ring

/-- (20.10)–(20.11) and the budget determine the bundle: a bundle with supernumerary
expenditure `Z` satisfying both conditions is the Stone–Geary demand bundle at `Z`. -/
theorem stoneGeary_foc_unique {ηA ηM ηS γA γS pA pS cA cM cS Z : ℝ} (hA : 0 < ηA)
    (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS)
    (h10 : pA * (cA - γA) / ηA = cM / ηM) (h11 : pS * (cS + γS) / ηS = cM / ηM)
    (hZ : stoneGeary_supernumerary γA γS pA pS cA cM cS = Z) :
    cA = stoneGeary_demandA ηA ηM ηS γA pA Z ∧ cM = stoneGeary_demandM ηA ηM ηS Z ∧
      cS = stoneGeary_demandS ηA ηM ηS γS pS Z := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  unfold stoneGeary_supernumerary at hZ
  rw [div_eq_div_iff hA.ne' hM.ne'] at h10
  rw [div_eq_div_iff hS.ne' hM.ne'] at h11
  have hcM : cM = ηM * Z / (ηA + ηM + ηS) := by
    rw [eq_div_iff hs.ne']
    have e1 : pA * (cA - γA) = ηA * cM / ηM := by
      rw [eq_div_iff hM.ne']; linarith
    have e2 : pS * (cS + γS) = ηS * cM / ηM := by
      rw [eq_div_iff hM.ne']; linarith
    have : ηA * cM / ηM + cM + ηS * cM / ηM = Z := by rw [← e1, ← e2]; linarith
    field_simp at this
    linarith
  refine ⟨?_, hcM, ?_⟩
  · unfold stoneGeary_demandA
    have e1 : pA * (cA - γA) = ηA * cM / ηM := by
      rw [eq_div_iff hM.ne']; linarith
    rw [hcM] at e1
    field_simp at e1 ⊢
    linarith
  · unfold stoneGeary_demandS
    have e2 : pS * (cS + γS) = ηS * cM / ηM := by
      rw [eq_div_iff hM.ne']; linarith
    rw [hcM] at e2
    field_simp at e2 ⊢
    linarith

/-- The log of the aggregator on its domain. -/
theorem stoneGeary_aggregator_eq_exp {ηA ηM ηS γA γS cA cM cS : ℝ} (hcA : γA < cA)
    (hcM : 0 < cM) (hcS : 0 < cS + γS) :
    stoneGeary_aggregator ηA ηM ηS γA γS cA cM cS =
      Real.exp (ηA * Real.log (cA - γA) + ηM * Real.log cM + ηS * Real.log (cS + γS)) := by
  unfold stoneGeary_aggregator
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hcM, Real.rpow_def_of_pos hcS,
    ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- The aggregator is positive on its domain. -/
theorem stoneGeary_aggregator_pos {ηA ηM ηS γA γS cA cM cS : ℝ} (hcA : γA < cA)
    (hcM : 0 < cM) (hcS : 0 < cS + γS) : 0 < stoneGeary_aggregator ηA ηM ηS γA γS cA cM cS := by
  rw [stoneGeary_aggregator_eq_exp hcA hcM hcS]
  exact Real.exp_pos _

/-- The weighted-log inequality behind Stone–Geary demand: for positive spendings `s_j` with
`Σ s_j ≤ Z`, `Σ η_j log s_j ≤ Σ η_j log(η_j Z/Ση)`, strictly unless `s_j = η_j Z/Ση` for all
`j`. -/
theorem stoneGeary_log_sum_le {ηA ηM ηS sA sM sS Z : ℝ} (hA : 0 < ηA) (hM : 0 < ηM)
    (hS : 0 < ηS) (hsA : 0 < sA) (hsM : 0 < sM) (hsS : 0 < sS) (hZ : sA + sM + sS ≤ Z) :
    ηA * Real.log sA + ηM * Real.log sM + ηS * Real.log sS ≤
        ηA * Real.log (ηA * Z / (ηA + ηM + ηS)) + ηM * Real.log (ηM * Z / (ηA + ηM + ηS)) +
          ηS * Real.log (ηS * Z / (ηA + ηM + ηS)) ∧
      ((sA, sM, sS) ≠ (ηA * Z / (ηA + ηM + ηS), ηM * Z / (ηA + ηM + ηS),
          ηS * Z / (ηA + ηM + ηS)) →
        ηA * Real.log sA + ηM * Real.log sM + ηS * Real.log sS <
          ηA * Real.log (ηA * Z / (ηA + ηM + ηS)) + ηM * Real.log (ηM * Z / (ηA + ηM + ηS)) +
            ηS * Real.log (ηS * Z / (ηA + ηM + ηS))) := by
  set σ := ηA + ηM + ηS with hσ
  have hs : 0 < σ := by linarith
  have hZ0 : 0 < Z := by linarith
  -- each term: `η log(s/s*) ≤ η (s/s* − 1) = σ s/Z − η`
  have key : ∀ η s : ℝ, 0 < η → 0 < s →
      η * Real.log s - η * Real.log (η * Z / σ) = η * Real.log (s / (η * Z / σ)) ∧
        η * (s / (η * Z / σ) - 1) = σ * s / Z - η := by
    intro η s hη hs'
    refine ⟨?_, ?_⟩
    · rw [Real.log_div hs'.ne' (by positivity)]; ring
    · field_simp
  have hle : ∀ η s : ℝ, 0 < η → 0 < s →
      η * Real.log s - η * Real.log (η * Z / σ) ≤ σ * s / Z - η := by
    intro η s hη hs'
    obtain ⟨k1, k2⟩ := key η s hη hs'
    rw [k1, ← k2]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hη.le
  have hlt : ∀ η s : ℝ, 0 < η → 0 < s → s ≠ η * Z / σ →
      η * Real.log s - η * Real.log (η * Z / σ) < σ * s / Z - η := by
    intro η s hη hs' hne
    obtain ⟨k1, k2⟩ := key η s hη hs'
    rw [k1, ← k2]
    refine mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (by positivity) ?_) hη
    intro h
    exact hne ((div_eq_one_iff_eq (by positivity)).mp h)
  have hsum : σ * sA / Z - ηA + (σ * sM / Z - ηM) + (σ * sS / Z - ηS) ≤ 0 := by
    have : σ * sA / Z + σ * sM / Z + σ * sS / Z = σ * (sA + sM + sS) / Z := by ring
    have h2 : σ * (sA + sM + sS) / Z ≤ σ := by
      rw [div_le_iff₀ hZ0]; nlinarith
    linarith
  have h1 := hle ηA sA hA hsA
  have h2 := hle ηM sM hM hsM
  have h3 := hle ηS sS hS hsS
  refine ⟨by linarith, fun hne => ?_⟩
  by_cases eA : sA = ηA * Z / σ
  · by_cases eM : sM = ηM * Z / σ
    · have eS : sS ≠ ηS * Z / σ := fun eS => hne (by rw [eA, eM, eS])
      have := hlt ηS sS hS hsS eS
      linarith
    · have := hlt ηM sM hM hsM eM
      linarith
  · have := hlt ηA sA hA hsA eA
    linarith

/-- The aggregator at the demand bundle in log form. -/
theorem stoneGeary_aggregator_demand_exp {ηA ηM ηS γA γS pA pS Z : ℝ} (hA : 0 < ηA)
    (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) (hZ : 0 < Z) :
    stoneGeary_aggregator ηA ηM ηS γA γS (stoneGeary_demandA ηA ηM ηS γA pA Z)
        (stoneGeary_demandM ηA ηM ηS Z) (stoneGeary_demandS ηA ηM ηS γS pS Z) =
      Real.exp (ηA * (Real.log (ηA * Z / (ηA + ηM + ηS)) - Real.log pA) +
        ηM * Real.log (ηM * Z / (ηA + ηM + ηS)) +
        ηS * (Real.log (ηS * Z / (ηA + ηM + ηS)) - Real.log pS)) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  obtain ⟨h1, h2, h3⟩ := stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS hZ
  rw [stoneGeary_aggregator_eq_exp h1 h2 h3]
  congr 1
  have eA : stoneGeary_demandA ηA ηM ηS γA pA Z - γA = ηA * Z / (ηA + ηM + ηS) / pA := by
    unfold stoneGeary_demandA; field_simp; ring
  have eS : stoneGeary_demandS ηA ηM ηS γS pS Z + γS = ηS * Z / (ηA + ηM + ηS) / pS := by
    unfold stoneGeary_demandS; field_simp; ring
  rw [eA, eS, Real.log_div (by positivity) hpA.ne', Real.log_div (by positivity) hpS.ne']
  rfl

/-- Acemoglu, (20.3) and (20.10)–(20.11), MS p. 817: the Stone–Geary demand bundle maximises the
aggregator among all bundles in its domain whose supernumerary expenditure is at most `Z`. -/
theorem stoneGeary_aggregator_le {ηA ηM ηS γA γS pA pS cA cM cS Z : ℝ} (hA : 0 < ηA)
    (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) (hcA : γA < cA) (hcM : 0 < cM)
    (hcS : 0 < cS + γS) (hZ : stoneGeary_supernumerary γA γS pA pS cA cM cS ≤ Z) :
    stoneGeary_aggregator ηA ηM ηS γA γS cA cM cS ≤
      stoneGeary_aggregator ηA ηM ηS γA γS (stoneGeary_demandA ηA ηM ηS γA pA Z)
        (stoneGeary_demandM ηA ηM ηS Z) (stoneGeary_demandS ηA ηM ηS γS pS Z) := by
  have hsA : 0 < pA * (cA - γA) := mul_pos hpA (by linarith)
  have hsS : 0 < pS * (cS + γS) := mul_pos hpS hcS
  have hZ0 : 0 < Z := by unfold stoneGeary_supernumerary at hZ; linarith
  rw [stoneGeary_aggregator_eq_exp hcA hcM hcS,
    stoneGeary_aggregator_demand_exp hA hM hS hpA hpS hZ0, Real.exp_le_exp]
  have h := (stoneGeary_log_sum_le hA hM hS hsA hcM hsS hZ).1
  rw [Real.log_mul hpA.ne' (by linarith), Real.log_mul hpS.ne' hcS.ne'] at h
  linarith

/-- Strict version: any other bundle in the domain with supernumerary expenditure at most `Z`
gives a strictly lower aggregator. -/
theorem stoneGeary_aggregator_lt {ηA ηM ηS γA γS pA pS cA cM cS Z : ℝ} (hA : 0 < ηA)
    (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) (hcA : γA < cA) (hcM : 0 < cM)
    (hcS : 0 < cS + γS) (hZ : stoneGeary_supernumerary γA γS pA pS cA cM cS ≤ Z)
    (hne : (cA, cM, cS) ≠ (stoneGeary_demandA ηA ηM ηS γA pA Z, stoneGeary_demandM ηA ηM ηS Z,
      stoneGeary_demandS ηA ηM ηS γS pS Z)) :
    stoneGeary_aggregator ηA ηM ηS γA γS cA cM cS <
      stoneGeary_aggregator ηA ηM ηS γA γS (stoneGeary_demandA ηA ηM ηS γA pA Z)
        (stoneGeary_demandM ηA ηM ηS Z) (stoneGeary_demandS ηA ηM ηS γS pS Z) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  have hsA : 0 < pA * (cA - γA) := mul_pos hpA (by linarith)
  have hsS : 0 < pS * (cS + γS) := mul_pos hpS hcS
  have hZ0 : 0 < Z := by unfold stoneGeary_supernumerary at hZ; linarith
  rw [stoneGeary_aggregator_eq_exp hcA hcM hcS,
    stoneGeary_aggregator_demand_exp hA hM hS hpA hpS hZ0, Real.exp_lt_exp]
  have hne' : (pA * (cA - γA), cM, pS * (cS + γS)) ≠ (ηA * Z / (ηA + ηM + ηS),
      ηM * Z / (ηA + ηM + ηS), ηS * Z / (ηA + ηM + ηS)) := by
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    apply hne
    simp only [Prod.mk.injEq, stoneGeary_demandA, stoneGeary_demandM, stoneGeary_demandS]
    refine ⟨?_, e2, ?_⟩
    · field_simp
      field_simp at e1
      linarith
    · field_simp
      field_simp at e3
      linarith
  have h := (stoneGeary_log_sum_le hA hM hS hsA hcM hsS hZ).2 hne'
  rw [Real.log_mul hpA.ne' (by linarith), Real.log_mul hpS.ne' hcS.ne'] at h
  linarith

/-- The indirect aggregator: at the demand bundle the aggregator equals `κ Z^{Ση}`. -/
theorem stoneGeary_aggregator_demand {ηA ηM ηS γA γS pA pS Z : ℝ} (hA : 0 < ηA)
    (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) (hZ : 0 < Z) :
    stoneGeary_aggregator ηA ηM ηS γA γS (stoneGeary_demandA ηA ηM ηS γA pA Z)
        (stoneGeary_demandM ηA ηM ηS Z) (stoneGeary_demandS ηA ηM ηS γS pS Z) =
      stoneGeary_kappa ηA ηM ηS pA pS * Z ^ (ηA + ηM + ηS) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  unfold stoneGeary_aggregator stoneGeary_kappa
  have eA : stoneGeary_demandA ηA ηM ηS γA pA Z - γA = ηA / ((ηA + ηM + ηS) * pA) * Z := by
    unfold stoneGeary_demandA; field_simp; ring
  have eM : stoneGeary_demandM ηA ηM ηS Z = ηM / (ηA + ηM + ηS) * Z := by
    unfold stoneGeary_demandM; field_simp
  have eS : stoneGeary_demandS ηA ηM ηS γS pS Z + γS = ηS / ((ηA + ηM + ηS) * pS) * Z := by
    unfold stoneGeary_demandS; field_simp; ring
  rw [eA, eM, eS, Real.mul_rpow (by positivity) hZ.le, Real.mul_rpow (by positivity) hZ.le,
    Real.mul_rpow (by positivity) hZ.le, Real.rpow_add hZ, Real.rpow_add hZ]
  ring

/-- `κ > 0`. -/
theorem stoneGeary_kappa_pos {ηA ηM ηS pA pS : ℝ} (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS)
    (hpA : 0 < pA) (hpS : 0 < pS) : 0 < stoneGeary_kappa ηA ηM ηS pA pS := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  unfold stoneGeary_kappa
  positivity

/-- The budget share of agriculture at total expenditure `E`, at the Stone–Geary demands. -/
noncomputable def stoneGeary_shareA (ηA ηM ηS γA γS pA pS E : ℝ) : ℝ :=
  pA * stoneGeary_demandA ηA ηM ηS γA pA (E - (pA * γA - pS * γS)) / E

/-- The budget share of services at total expenditure `E`. -/
noncomputable def stoneGeary_shareS (ηA ηM ηS γA γS pA pS E : ℝ) : ℝ :=
  pS * stoneGeary_demandS ηA ηM ηS γS pS (E - (pA * γA - pS * γS)) / E

/-- The budget share of manufactures at total expenditure `E`. -/
noncomputable def stoneGeary_shareM (ηA ηM ηS γA γS pA pS E : ℝ) : ℝ :=
  stoneGeary_demandM ηA ηM ηS (E - (pA * γA - pS * γS)) / E

/-- Closed forms of the three budget shares (`w_j = η_j/Ση`, `E₀ = p^Aγ^A − p^Sγ^S`):
`s^A = w^A + ((1 − w^A)p^Aγ^A + w^A p^Sγ^S)/E`, `s^S = w^S − (w^S p^Aγ^A + (1 − w^S)p^Sγ^S)/E`,
`s^M = w^M (1 − E₀/E)`. -/
theorem stoneGeary_shares {ηA ηM ηS γA γS pA pS E : ℝ} (hA : 0 < ηA) (hM : 0 < ηM)
    (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) (hE : 0 < E) :
    stoneGeary_shareA ηA ηM ηS γA γS pA pS E = ηA / (ηA + ηM + ηS) +
        ((ηM + ηS) * pA * γA + ηA * pS * γS) / (ηA + ηM + ηS) / E ∧
      stoneGeary_shareS ηA ηM ηS γA γS pA pS E = ηS / (ηA + ηM + ηS) -
        (ηS * pA * γA + (ηA + ηM) * pS * γS) / (ηA + ηM + ηS) / E ∧
      stoneGeary_shareM ηA ηM ηS γA γS pA pS E =
        ηM / (ηA + ηM + ηS) * (1 - (pA * γA - pS * γS) / E) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  unfold stoneGeary_shareA stoneGeary_shareS stoneGeary_shareM stoneGeary_demandA
    stoneGeary_demandS stoneGeary_demandM
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Acemoglu, Exercise 20.1 (1), MS p. 844 (Engel's law): with `γ^A > 0` and `γ^S ≥ 0`, the
budget share of agriculture is strictly decreasing in total expenditure `E` (over all `E > 0`;
the demands are interior when `E > p^Aγ^A − p^Sγ^S`). -/
theorem exercise_20_1 {ηA ηM ηS γA γS pA pS : ℝ} (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS)
    (hpA : 0 < pA) (hpS : 0 < pS) (hγA : 0 < γA) (hγS : 0 ≤ γS) :
    StrictAntiOn (stoneGeary_shareA ηA ηM ηS γA γS pA pS) (Ioi 0) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  intro E1 h1 E2 h2 h12
  simp only [mem_Ioi] at h1 h2
  rw [(stoneGeary_shares hA hM hS hpA hpS h1).1, (stoneGeary_shares hA hM hS hpA hpS h2).1]
  have hnum : 0 < ((ηM + ηS) * pA * γA + ηA * pS * γS) / (ηA + ηM + ηS) := by
    have : 0 < (ηM + ηS) * pA * γA := by
      have : 0 < ηM + ηS := by linarith
      positivity
    have : 0 ≤ ηA * pS * γS := by positivity
    positivity
  have := div_lt_div_of_pos_left hnum h1 h12
  linarith

/-- Exercise 20.1 (1), services (Kongsamut–Rebelo–Xie's extension of Engel's law): with
`γ^S > 0` and `γ^A ≥ 0` the budget share of services is strictly increasing in `E`. -/
theorem exercise_20_1_services {ηA ηM ηS γA γS pA pS : ℝ} (hA : 0 < ηA) (hM : 0 < ηM)
    (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) (hγA : 0 ≤ γA) (hγS : 0 < γS) :
    StrictMonoOn (stoneGeary_shareS ηA ηM ηS γA γS pA pS) (Ioi 0) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  intro E1 h1 E2 h2 h12
  simp only [mem_Ioi] at h1 h2
  rw [(stoneGeary_shares hA hM hS hpA hpS h1).2.1, (stoneGeary_shares hA hM hS hpA hpS h2).2.1]
  have hnum : 0 < (ηS * pA * γA + (ηA + ηM) * pS * γS) / (ηA + ηM + ηS) := by
    have : 0 < (ηA + ηM) * pS * γS := by
      have : 0 < ηA + ηM := by linarith
      positivity
    have : 0 ≤ ηS * pA * γA := by positivity
    positivity
  have := div_lt_div_of_pos_left hnum h1 h12
  linarith

/-- Exercise 20.1 (1), manufactures: the budget share of manufactures does not depend on total
expenditure iff `p^Aγ^A = p^Sγ^S` (at the prices (20.16)–(20.17), condition (20.21)); it is
strictly increasing if `p^Aγ^A > p^Sγ^S`. -/
theorem exercise_20_1_manufacturing {ηA ηM ηS γA γS pA pS : ℝ} (hA : 0 < ηA) (hM : 0 < ηM)
    (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) :
    ((∀ E1 E2 : ℝ, 0 < E1 → 0 < E2 → stoneGeary_shareM ηA ηM ηS γA γS pA pS E1 =
        stoneGeary_shareM ηA ηM ηS γA γS pA pS E2) ↔ pA * γA = pS * γS) ∧
      (pS * γS < pA * γA → StrictMonoOn (stoneGeary_shareM ηA ηM ηS γA γS pA pS) (Ioi 0)) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  have hw : 0 < ηM / (ηA + ηM + ηS) := by positivity
  refine ⟨⟨fun h => ?_, fun h E1 E2 h1 h2 => ?_⟩, fun h E1 h1 E2 h2 h12 => ?_⟩
  · have e := h 1 2 one_pos two_pos
    rw [(stoneGeary_shares hA hM hS hpA hpS one_pos).2.2,
      (stoneGeary_shares hA hM hS hpA hpS two_pos).2.2] at e
    have e2 := mul_left_cancel₀ hw.ne' e
    linarith
  · rw [(stoneGeary_shares hA hM hS hpA hpS h1).2.2, (stoneGeary_shares hA hM hS hpA hpS h2).2.2,
      h, sub_self, zero_div, zero_div]
  · simp only [mem_Ioi] at h1 h2
    rw [(stoneGeary_shares hA hM hS hpA hpS h1).2.2, (stoneGeary_shares hA hM hS hpA hpS h2).2.2]
    have := div_lt_div_of_pos_left (sub_pos.mpr h) h1 h12
    exact mul_lt_mul_of_pos_left (by linarith) hw

end KRXPreferences

section KRXTechnology

/-- Acemoglu, (20.12)–(20.13), MS p. 817: with `F(K, N) = N f(K/N)` (constant returns), the
marginal products of `B F(K, X L)` are `B f'(k)` in `K` and `B X (f(k) − k f'(k))` in `L`,
`k = K/(X L)`. -/
theorem krx_marginal_products {f : ℝ → ℝ} {B X K L : ℝ} (hX : 0 < X) (hL : 0 < L)
    (hf : DifferentiableAt ℝ f (K / (X * L))) :
    HasDerivAt (fun K' => B * ((X * L) * f (K' / (X * L)))) (B * deriv f (K / (X * L))) K ∧
      HasDerivAt (fun L' => B * ((X * L') * f (K / (X * L'))))
        (B * X * (f (K / (X * L)) - K / (X * L) * deriv f (K / (X * L)))) L := by
  have hXL : X * L ≠ 0 := (mul_pos hX hL).ne'
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun K' => K' / (X * L)) (1 / (X * L)) K := by
      simpa using (hasDerivAt_id K).div_const (X * L)
    have h2 := ((hf.hasDerivAt.comp K h1).const_mul (X * L)).const_mul B
    convert h2 using 1
    · funext K'
      simp only [Function.comp_apply]
    · field_simp
  · have h1 : HasDerivAt (fun L' => K / (X * L')) (-(K * X) / (X * L) ^ 2) L := by
      have := ((hasDerivAt_id L).const_mul X).inv hXL
      have := this.const_mul K
      convert this using 1
      · funext L'; simp [div_eq_mul_inv]
      · simp only [id, mul_one]; ring
    have h2 := ((hasDerivAt_id L).const_mul X).mul (hf.hasDerivAt.comp L h1)
    have h3 := h2.const_mul B
    convert h3 using 1
    · funext L'; simp [Function.comp]
    · simp only [id, mul_one, Function.comp]
      field_simp
      ring

/-- The intensive wage `f(k) − k f'(k)` is strictly increasing on `(0, ∞)` and exceeds `f(0)`,
for `f` strictly concave on `[0, ∞)` and differentiable on `(0, ∞)`. -/
theorem krx_wage_strictMono {f : ℝ → ℝ} (hconc : StrictConcaveOn ℝ (Ici 0) f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ f k) :
    StrictMonoOn (fun k => f k - k * deriv f k) (Ioi 0) ∧
      ∀ k, 0 < k → f 0 < f k - k * deriv f k := by
  have hanti : StrictAntiOn (deriv f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
      (fun k hk => hdiff k hk)
  have hslope : ∀ x y : ℝ, 0 ≤ x → x < y → deriv f y * (y - x) < f y - f x := by
    intro x y hx hxy
    have h := hconc.deriv_lt_slope (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hxy.le)) hxy
      (hdiff y (hx.trans_lt hxy))
    rw [slope_def_field] at h
    rwa [lt_div_iff₀ (sub_pos.mpr hxy)] at h
  refine ⟨fun x hx y hy hxy => ?_, fun k hk => ?_⟩
  · simp only [mem_Ioi] at hx hy
    have h1 := hslope x y hx.le hxy
    have h2 : deriv f y < deriv f x := hanti hx hy hxy
    simp only
    nlinarith
  · have := hslope 0 k le_rfl hk
    linarith

/-- Acemoglu, Proposition 20.1, MS p. 818 (Exercise 20.2). Let `f` be strictly concave on
`[0, ∞)`, differentiable with `f' > 0` on `(0, ∞)`, and let all three sectors be active
(`K^j, L^j > 0`). If factor prices equal the value marginal products in every sector
((20.12)–(20.13), profit maximisation; manufactures are the numeraire), then the effective
capital–labour ratios are equal (20.15) and equal to `K/(X L)`, and `p^A = B^M/B^A` (20.16),
`p^S = B^M/B^S` (20.17). -/
theorem proposition_20_1 {f : ℝ → ℝ} {BA BM BS X pA pS r w KA KM KS LA LM LS : ℝ}
    (hconc : StrictConcaveOn ℝ (Ici 0) f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv f k) (hf0 : 0 ≤ f 0)
    (hBA : 0 < BA) (hBM : 0 < BM) (hBS : 0 < BS) (hX : 0 < X)
    (hKA : 0 < KA) (hKM : 0 < KM) (hKS : 0 < KS) (hLA : 0 < LA) (hLM : 0 < LM) (hLS : 0 < LS)
    (hrA : r = pA * BA * deriv f (KA / (X * LA)))
    (hrM : r = BM * deriv f (KM / (X * LM)))
    (hrS : r = pS * BS * deriv f (KS / (X * LS)))
    (hwA : w = pA * BA * X * (f (KA / (X * LA)) - KA / (X * LA) * deriv f (KA / (X * LA))))
    (hwM : w = BM * X * (f (KM / (X * LM)) - KM / (X * LM) * deriv f (KM / (X * LM))))
    (hwS : w = pS * BS * X * (f (KS / (X * LS)) - KS / (X * LS) * deriv f (KS / (X * LS)))) :
    KA / (X * LA) = KM / (X * LM) ∧ KM / (X * LM) = KS / (X * LS) ∧
      KS / (X * LS) = (KA + KM + KS) / (X * (LA + LM + LS)) ∧
      pA = BM / BA ∧ pS = BM / BS := by
  set kA := KA / (X * LA) with hkA
  set kM := KM / (X * LM) with hkM
  set kS := KS / (X * LS) with hkS
  have pkA : 0 < kA := by positivity
  have pkM : 0 < kM := by positivity
  have pkS : 0 < kS := by positivity
  obtain ⟨hmono, hW0⟩ := krx_wage_strictMono hconc hdiff
  have hW : ∀ k, 0 < k → 0 < f k - k * deriv f k := fun k hk => by linarith [hW0 k hk]
  -- the ratio `W(k)/f'(k)` is strictly increasing, hence injective
  have hratio : StrictMonoOn (fun k => (f k - k * deriv f k) / deriv f k) (Ioi 0) := by
    have hanti : StrictAntiOn (deriv f) (Ioi 0) :=
      (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv
        (fun k hk => hdiff k hk)
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    have h1 : f x - x * deriv f x < f y - y * deriv f y := hmono hx hy hxy
    have h2 : deriv f y < deriv f x := hanti hx hy hxy
    have hfx := hfpos x hx
    have hfy := hfpos y hy
    have hWx := hW x hx
    simp only
    rw [div_lt_div_iff₀ hfx hfy]
    nlinarith
  have hr0 : 0 < r := by rw [hrM]; exact mul_pos hBM (hfpos _ pkM)
  -- `w/(X r) = W(k_j)/f'(k_j)` in every sector
  have eM : w / (X * r) = (f kM - kM * deriv f kM) / deriv f kM := by
    rw [hwM, hrM]; field_simp [(hfpos _ pkM).ne']
  have hpA : 0 < pA := by
    have := hfpos _ pkA
    by_contra h
    have h' := not_lt.mp h
    have : pA * BA * deriv f kA ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h' hBA.le) this.le
    linarith
  have hpS : 0 < pS := by
    have := hfpos _ pkS
    by_contra h
    have h' := not_lt.mp h
    have : pS * BS * deriv f kS ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h' hBS.le) this.le
    linarith
  have eA : w / (X * r) = (f kA - kA * deriv f kA) / deriv f kA := by
    rw [hwA, hrA]; field_simp [(hfpos _ pkA).ne']
  have eS : w / (X * r) = (f kS - kS * deriv f kS) / deriv f kS := by
    rw [hwS, hrS]; field_simp [(hfpos _ pkS).ne']
  have hAM : kA = kM := hratio.injOn pkA pkM (eA.symm.trans eM)
  have hMS : kM = kS := hratio.injOn pkM pkS (eM.symm.trans eS)
  have hKA' : KA = kM * (X * LA) := by rw [← hAM, hkA, div_mul_cancel₀ _ (by positivity)]
  have hKM' : KM = kM * (X * LM) := by rw [hkM, div_mul_cancel₀ _ (by positivity)]
  have hKS' : KS = kM * (X * LS) := by rw [hMS, hkS, div_mul_cancel₀ _ (by positivity)]
  refine ⟨hAM, hMS, ?_, ?_, ?_⟩
  · rw [eq_div_iff (by positivity), ← hMS]
    linear_combination (-hKA' - hKM' - hKS')
  · have h := hrA.symm.trans hrM
    rw [hAM] at h
    rw [eq_div_iff hBA.ne']
    exact mul_right_cancel₀ (hfpos _ pkM).ne' (by linarith)
  · have h := hrS.symm.trans hrM
    rw [← hMS] at h
    rw [eq_div_iff hBS.ne']
    exact mul_right_cancel₀ (hfpos _ pkM).ne' (by linarith)

/-- Acemoglu, Exercise 20.2, MS p. 844: Proposition 20.1 (`proposition_20_1`). -/
theorem exercise_20_2 {f : ℝ → ℝ} {BA BM BS X pA pS r w KA KM KS LA LM LS : ℝ}
    (hconc : StrictConcaveOn ℝ (Ici 0) f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv f k) (hf0 : 0 ≤ f 0)
    (hBA : 0 < BA) (hBM : 0 < BM) (hBS : 0 < BS) (hX : 0 < X)
    (hKA : 0 < KA) (hKM : 0 < KM) (hKS : 0 < KS) (hLA : 0 < LA) (hLM : 0 < LM) (hLS : 0 < LS)
    (hrA : r = pA * BA * deriv f (KA / (X * LA)))
    (hrM : r = BM * deriv f (KM / (X * LM)))
    (hrS : r = pS * BS * deriv f (KS / (X * LS)))
    (hwA : w = pA * BA * X * (f (KA / (X * LA)) - KA / (X * LA) * deriv f (KA / (X * LA))))
    (hwM : w = BM * X * (f (KM / (X * LM)) - KM / (X * LM) * deriv f (KM / (X * LM))))
    (hwS : w = pS * BS * X * (f (KS / (X * LS)) - KS / (X * LS) * deriv f (KS / (X * LS)))) :
    KA / (X * LA) = KM / (X * LM) ∧ KM / (X * LM) = KS / (X * LS) ∧ pA = BM / BA ∧
      pS = BM / BS := by
  obtain ⟨h1, h2, -, h4, h5⟩ := proposition_20_1 hconc hdiff hfpos hf0 hBA hBM hBS hX hKA hKM
    hKS hLA hLM hLS hrA hrM hrS hwA hwM hwS
  exact ⟨h1, h2, h4, h5⟩

/-- The value of output at the prices (20.16)–(20.17) and a common effective capital–labour
ratio `k` is `B^M X L f(k)` (`L = L^A + L^M + L^S`), and it equals factor payments `rK + wL` with
`r = B^M f'(k)`, `w = B^M X (f(k) − k f'(k))` and `K = k X L` (Euler's theorem). -/
theorem krx_output_value {f : ℝ → ℝ} {BA BM BS X k LA LM LS : ℝ} (hBA : 0 < BA) (hBS : 0 < BS) :
    BM / BA * (BA * (X * LA) * f k) + BM * (X * LM) * f k + BM / BS * (BS * (X * LS) * f k) =
        BM * X * (LA + LM + LS) * f k ∧
      BM * X * (LA + LM + LS) * f k = BM * deriv f k * (k * X * (LA + LM + LS)) +
        BM * X * (f k - k * deriv f k) * (LA + LM + LS) := by
  refine ⟨?_, by ring⟩
  field_simp

end KRXTechnology

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Kongsamut–Rebelo–Xie: no balanced growth, constant growth paths (Props 20.3–20.4)

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 819–820, Propositions 20.3
and 20.4, Exercises 20.4 (1) and 20.5.

* `krx_CGP`: an equilibrium whose aggregate consumption (20.3) grows at a constant rate (taken
  for all `t ≥ 0`, as in the proposition's "`k(t) = k*` for all `t`"); `krx_BGP`: all three
  per-capita consumptions grow at one common constant rate.
* `krx_cgp_exists` (Proposition 20.4, "if"): under (20.21), with `B^M f'(k*) = ρ + εg`,
  `ρ − n > (1 − θ)Ση·g`, `K(0) = k*X(0)L(0)` and services demand positive at `t = 0`, the path
  with `k ≡ k*`, `Z = z*X` is a CGP satisfying the household's maximum principle.
* `krx_cgp_necessary` (Proposition 20.4, "only if"): if `g ≠ 0`, every CGP that satisfies the
  maximum-principle conditions has (20.21), `k ≡ k̄` with `B^M f'(k̄) = ρ + εg`, and `Z` growing at
  rate `g`. The proof equates `Z(t) + Δ = X(t)(B^M f(k̄) − (n + g)k̄)` and separates exponentials
  (`krx_three_exp`); the transversality condition excludes the stationary-`Z` case.
* `proposition_20_4`, `exercise_20_5` (with `k*` characterised by `B^M f'(k*) = ρ + εg`;
  `ρ + θg` when `Ση = 1`).
* `proposition_20_3`, `exercise_20_4_1`: with `g ≠ 0` and `γ^A > 0` or `γ^S > 0`, no BGP satisfying
  the maximum principle exists.
* In every CGP: (20.22) (`equation_20_22`), employment growth (corrected, `krx_cgp_employment`),
  constant interest rate and constant capital share (`krx_cgp_capital_share`).

Corrections (see the counterexamples in `KRXCounterexamples`): the hypothesis `g ≠ 0` is needed
in Propositions 20.3 and 20.4; existence also needs `K(0) = k*X(0)L(0)`; Prop 20.4's employment
growth rates miss a factor `L(t)`; the transversality condition needs `ρ − n > (1 − θ)Ση·g`.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth

section KRXGrowth

/-- Aggregate per-capita consumption (20.3) along a path. -/
noncomputable def krx_c (E : krx_Economy) (P : krx_Path) (t : ℝ) : ℝ :=
  stoneGeary_aggregator E.ηA E.ηM E.ηS E.γA E.γS (P.cA t) (P.cM t) (P.cS t)

/-- Acemoglu, MS p. 819: a constant growth path — an equilibrium in which aggregate consumption
grows at a constant rate. -/
def krx_CGP (E : krx_Economy) (P : krx_Path) : Prop :=
  krx_Equilibrium E P ∧ ∃ gc : ℝ, ∀ t, 0 ≤ t → krx_c E P t = krx_c E P 0 * Real.exp (gc * t)

/-- Acemoglu, MS p. 819: a balanced growth path — an equilibrium in which consumption of all
three goods grows at the same constant rate. -/
def krx_BGP (E : krx_Economy) (P : krx_Path) : Prop :=
  krx_Equilibrium E P ∧ ∃ gb : ℝ, ∀ t, 0 ≤ t → P.cA t = P.cA 0 * Real.exp (gb * t) ∧
    P.cM t = P.cM 0 * Real.exp (gb * t) ∧ P.cS t = P.cS 0 * Real.exp (gb * t)

/-- Normalised CGP consumption `z* = B^M f(k*) − (n + g)k*`. -/
noncomputable def krx_zstar (E : krx_Economy) (kstar : ℝ) : ℝ :=
  E.BM * E.f kstar - (E.n + E.g) * kstar

/-- `e^{−dt} → 0` for `d > 0`. -/
theorem krx_exp_neg_tendsto {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t => Real.exp (-d * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd) tendsto_id)

/-- Acemoglu, Proposition 20.4, MS p. 819 ("if"), with the hypotheses it needs. Let (20.21)
hold, `n, g ≥ 0`, `f` strictly concave on `[0, ∞)`, differentiable with continuous `f'` on
`(0, ∞)`, `f(0) ≥ 0`; let `k* > 0` solve `B^M f'(k*) = ρ + εg` (`ε = 1 − (1 − θ)Ση`), let
`ρ − n > (1 − ε)g = (1 − θ)Ση·g`, `K(0) = k*X(0)L(0)` and let services demand be positive at
`t = 0`. Then the path with `k ≡ k*` and `Z = z*X` is a CGP satisfying the household's maximum
principle, with constant interest rate `r = B^M f'(k*)`. -/
theorem krx_cgp_exists {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfc : ContinuousOn (deriv E.f) (Ioi 0)) (hf0 : 0 ≤ E.f 0) (hn : 0 ≤ E.n) (hg : 0 ≤ E.g)
    (hΔ : krx_Δ E = 0) {kstar : ℝ} (hk0 : 0 < kstar)
    (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (hd : 0 < E.ρ - E.n - (1 - krx_ε E) * E.g) (hK0 : E.K0 = kstar * E.X0 * E.L0)
    (hserv : E.γS < E.ηS * (krx_zstar E kstar * E.X0) / ((E.ηA + E.ηM + E.ηS) * krx_pS E)) :
    krx_CGP E (krx_detrendedPath E (fun _ => kstar) (fun _ => krx_zstar E kstar)) ∧
      krx_MaxPrinciple E (krx_detrendedPath E (fun _ => kstar) (fun _ => krx_zstar E kstar)) ∧
      (∀ t, 0 ≤ t → (krx_detrendedPath E (fun _ => kstar) (fun _ => krx_zstar E kstar)).K t /
        (krx_X E t * krx_L E t) = kstar) ∧
      (∀ t, 0 ≤ t → (krx_detrendedPath E (fun _ => kstar) (fun _ => krx_zstar E kstar)).r t =
        E.BM * deriv E.f kstar) := by
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by linarith
  have hBM := hE.BM_pos
  set d := E.ρ - E.n - (1 - krx_ε E) * E.g with hdd
  have hW := (krx_wage_strictMono hconc hdiff).2 kstar hk0
  have hrd : E.ρ + krx_ε E * E.g = d + (E.n + E.g) := by simp only [hdd]; ring
  have hfp : 0 < deriv E.f kstar := by
    have : 0 < E.BM * deriv E.f kstar := by rw [hks, hrd]; linarith
    exact pos_of_mul_pos_right this hBM.le
  have hfk : 0 < E.f kstar := by nlinarith
  have hz : 0 < krx_zstar E kstar := by
    unfold krx_zstar
    have h1 : E.BM * (kstar * deriv E.f kstar) < E.BM * E.f kstar :=
      mul_lt_mul_of_pos_left (by linarith) hBM
    have h2 : E.BM * (kstar * deriv E.f kstar) = kstar * (d + (E.n + E.g)) := by
      rw [← hrd, ← hks]; ring
    nlinarith
  have hzle : krx_zstar E kstar ≤ E.BM * E.f kstar := by
    unfold krx_zstar
    have : 0 ≤ (E.n + E.g) * kstar := by positivity
    linarith
  have hX1 : ∀ t, 0 ≤ t → E.X0 ≤ krx_X E t := fun t ht => by
    unfold krx_X
    have : 1 ≤ Real.exp (E.g * t) := Real.one_le_exp (by positivity)
    nlinarith [hE.X0_pos]
  obtain ⟨heq, hmp, hk⟩ := krx_equilibrium_of_detrended hE (k := fun _ => kstar)
    (c := fun _ => krx_zstar E kstar)
    (μ := fun t => Real.exp (-d * t) * krx_zstar E kstar ^ (-krx_ε E)) hfc
    (fun _ _ => hk0) (fun _ _ => hfk)
    (fun t _ => (hasDerivAt_const t kstar).congr_deriv
      (by rw [hΔ, zero_div]; unfold krx_zstar; ring))
    (fun _ _ => hz) continuousOn_const (fun t _ => by simp only [hdd])
    (fun t _ => by
      have := ((hasDerivAt_id' t).const_mul (-d)).exp.mul_const (krx_zstar E kstar ^ (-krx_ε E))
      refine this.congr_deriv ?_
      rw [hks, hrd]
      ring)
    (by
      have := (krx_exp_neg_tendsto (d := d) (by simpa only [hdd] using hd)).mul_const
        (krx_zstar E kstar ^ (-krx_ε E) * kstar)
      rw [zero_mul] at this
      refine this.congr fun t => ?_
      ring)
    hK0
    (fun t ht => by
      refine lt_of_lt_of_le hserv ?_
      have := krx_pS_pos hE
      gcongr
      exact hX1 t ht)
    (fun t _ => by
      rw [hΔ, zero_div, add_zero]
      have : (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) < 1 := by
        rw [div_lt_one hs]; linarith
      nlinarith)
  refine ⟨⟨heq, E.g * (E.ηA + E.ηM + E.ηS), fun t _ => ?_⟩, hmp, hk, fun t _ => ?_⟩
  · have hpA := krx_pA_pos hE
    have hpS := krx_pS_pos hE
    simp only [krx_c, krx_detrendedPath]
    rw [stoneGeary_aggregator_demand hA hM hS hpA hpS (mul_pos hz (krx_X_pos hE t)),
      stoneGeary_aggregator_demand hA hM hS hpA hpS (mul_pos hz (krx_X_pos hE 0))]
    simp only [krx_X, mul_zero, Real.exp_zero, mul_one]
    rw [← mul_assoc, Real.mul_rpow (mul_pos hz hE.X0_pos).le (Real.exp_pos _).le,
      ← Real.exp_mul]
    ring_nf
  · simp only [krx_detrendedPath]

/-- Three exponentials with distinct nonzero rates are linearly independent with the
constants: `A e^{at} + B e^{bt} + C = 0` for all `t > 0` forces `A = B = C = 0`. -/
theorem krx_three_exp {A B C a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : ∀ t, 0 < t → A * Real.exp (a * t) + B * Real.exp (b * t) + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  set x := Real.exp a with hx
  set y := Real.exp b with hy
  have e1 := h 1 one_pos
  have e2 := h 2 two_pos
  have e3 := h 3 (by norm_num)
  have p2 : ∀ c : ℝ, Real.exp (c * 2) = Real.exp c * Real.exp c := fun c => by
    rw [← Real.exp_add]; ring_nf
  have p3 : ∀ c : ℝ, Real.exp (c * 3) = Real.exp c * Real.exp c * Real.exp c := fun c => by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [mul_one, mul_one] at e1
  rw [p2, p2] at e2
  rw [p3, p3] at e3
  have hx0 : 0 < x := Real.exp_pos a
  have hy0 : 0 < y := Real.exp_pos b
  have hx1 : x ≠ 1 := fun h' => ha ((Real.exp_eq_one_iff a).mp h')
  have hy1 : y ≠ 1 := fun h' => hb ((Real.exp_eq_one_iff b).mp h')
  have hxy : x ≠ y := fun h' => hab (Real.exp_injective h')
  have hA : A * x * (x - 1) * (x - y) = 0 := by linear_combination e3 - e2 - y * (e2 - e1)
  have hA0 : A = 0 := by
    rcases mul_eq_zero.mp hA with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · exact absurd h3 hx0.ne'
      · exact absurd (sub_eq_zero.mp h2) hx1
    · exact absurd (sub_eq_zero.mp h1) hxy
  have hB : B * y * (y - 1) = 0 := by rw [hA0] at e1 e2; linear_combination e2 - e1
  have hB0 : B = 0 := by
    rcases mul_eq_zero.mp hB with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact h2
      · exact absurd h2 hy0.ne'
    · exact absurd (sub_eq_zero.mp h1) hy1
  refine ⟨hA0, hB0, ?_⟩
  rw [hA0, hB0] at e1
  linarith

/-- Two exponential values with `g ≠ 0`: `A e^{g} + C = 0` and `A e^{2g} + C = 0` force
`A = C = 0`. -/
theorem krx_two_exp {A C g : ℝ} (hg : g ≠ 0)
    (h : ∀ t, 0 < t → A * Real.exp (g * t) + C = 0) : A = 0 ∧ C = 0 := by
  have e1 := h 1 one_pos
  have e2 := h 2 two_pos
  have hne : Real.exp (g * 1) ≠ Real.exp (g * 2) := fun h' => by
    have := Real.exp_injective h'
    exact hg (by linarith)
  have hA : A * (Real.exp (g * 1) - Real.exp (g * 2)) = 0 := by linear_combination e1 - e2
  have hA0 : A = 0 := by
    rcases mul_eq_zero.mp hA with h1 | h1
    · exact h1
    · exact absurd (sub_eq_zero.mp h1) hne
  refine ⟨hA0, ?_⟩
  rw [hA0] at e1
  linarith

/-- Equilibrium facts used repeatedly: by Proposition 20.1 the sectoral ratios equal
`k = K/(XL)`, prices are (20.16)–(20.17), and by (20.19)–(20.20) the bundle is the Stone–Geary
bundle at `Z`. -/
theorem krx_equilibrium_facts {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    ∀ t, 0 ≤ t →
      P.KA t / (krx_X E t * P.LA t) = P.K t / (krx_X E t * krx_L E t) ∧
      P.KM t / (krx_X E t * P.LM t) = P.K t / (krx_X E t * krx_L E t) ∧
      P.KS t / (krx_X E t * P.LS t) = P.K t / (krx_X E t * krx_L E t) ∧
      P.pA t = krx_pA E ∧ P.pS t = krx_pS E ∧ 0 < P.K t / (krx_X E t * krx_L E t) ∧
      0 < krx_Z E P t ∧
      P.cA t = stoneGeary_demandA E.ηA E.ηM E.ηS E.γA (krx_pA E) (krx_Z E P t) ∧
      P.cM t = stoneGeary_demandM E.ηA E.ηM E.ηS (krx_Z E P t) ∧
      P.cS t = stoneGeary_demandS E.ηA E.ηM E.ηS E.γS (krx_pS E) (krx_Z E P t) := by
  have h20_1 : ∀ t, 0 ≤ t →
      P.KA t / (krx_X E t * P.LA t) = P.KM t / (krx_X E t * P.LM t) ∧
      P.KM t / (krx_X E t * P.LM t) = P.KS t / (krx_X E t * P.LS t) ∧
      P.KS t / (krx_X E t * P.LS t) =
        (P.KA t + P.KM t + P.KS t) / (krx_X E t * (P.LA t + P.LM t + P.LS t)) ∧
      P.pA t = E.BM / E.BA ∧ P.pS t = E.BM / E.BS := fun t ht =>
    proposition_20_1 hconc hdiff hfpos hf0 hE.BA_pos
    hE.BM_pos hE.BS_pos (krx_X_pos hE t) (h.KA_pos t ht) (h.KM_pos t ht) (h.KS_pos t ht)
    (h.LA_pos t ht) (h.LM_pos t ht) (h.LS_pos t ht) (h.rA t ht) (h.rM t ht) (h.rS t ht)
    (h.wA t ht) (h.wM t ht) (h.wS t ht)
  have hpA : ∀ t, 0 ≤ t → P.pA t = krx_pA E := fun t ht => (h20_1 t ht).2.2.2.1
  have hpS : ∀ t, 0 ≤ t → P.pS t = krx_pS E := fun t ht => (h20_1 t ht).2.2.2.2
  have hpAc : ContinuousOn P.pA (Ici 0) :=
    continuousOn_const.congr fun t ht => hpA t ht
  have hpSc : ContinuousOn P.pS (Ici 0) :=
    continuousOn_const.congr fun t ht => hpS t ht
  have hint := proposition_20_2_intratemporal hE.θ_ne_one hE.ηA_pos hE.ηM_pos hE.ηS_pos
    (fun t ht => by rw [hpA t ht]; exact krx_pA_pos hE)
    (fun t ht => by rw [hpS t ht]; exact krx_pS_pos hE) hpAc hpSc h.household
  intro t ht
  obtain ⟨e1, e2, e3, e4, e5⟩ := h20_1 t ht
  have hK : P.K t = P.KA t + P.KM t + P.KS t := (h.capital t ht).symm
  have hLt : krx_L E t = P.LA t + P.LM t + P.LS t := (h.labour t ht).symm
  have hkk : P.K t / (krx_X E t * krx_L E t) = P.KS t / (krx_X E t * P.LS t) := by
    rw [hK, hLt, e3]
  obtain ⟨i1, i2⟩ := hint t ht
  rw [hpA t ht] at i1
  rw [hpS t ht] at i2
  have hf := h.household.1
  have hZ : 0 < krx_Z E P t := by
    unfold krx_Z stoneGeary_supernumerary
    have := mul_pos (krx_pA_pos hE) (sub_pos.mpr (hf.cA_pos t ht))
    have := mul_pos (krx_pS_pos hE) (hf.cS_pos t ht)
    have := hf.cM_pos t ht
    linarith
  obtain ⟨f1, f2, f3⟩ := stoneGeary_foc_unique hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
    (krx_pS_pos hE) i1 i2 rfl
  refine ⟨by rw [hkk, ← e2, ← e1], by rw [hkk, ← e2], hkk.symm, hpA t ht, hpS t ht, ?_, hZ,
    f1, f2, f3⟩
  rw [hkk]
  exact div_pos (h.KS_pos t ht) (mul_pos (krx_X_pos hE t) (h.LS_pos t ht))

/-- Acemoglu, Proposition 20.4, MS p. 819 ("only if"; Exercise 20.5 (1)), with the hypothesis
`g ≠ 0`. Let `f` be strictly concave on `[0, ∞)`, differentiable with `f' > 0` on `(0, ∞)`,
`f(0) ≥ 0`. In every CGP satisfying the household's maximum-principle conditions: (20.21)
holds (`Δ = 0`), the effective capital–labour ratio is constant at a `k̄` with
`B^M f'(k̄) = ρ + εg`, and supernumerary expenditure grows at the rate `g`. -/
theorem krx_cgp_necessary {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) (hmp : krx_MaxPrinciple E P) :
    krx_Δ E = 0 ∧ ∃ kbar : ℝ, 0 < kbar ∧ E.BM * deriv E.f kbar = E.ρ + krx_ε E * E.g ∧
      (∀ t, 0 ≤ t → P.K t = kbar * krx_X E t * krx_L E t) ∧
      ∀ t, 0 ≤ t → krx_Z E P t = krx_Z E P 0 * Real.exp (E.g * t) := by
  obtain ⟨h, gc, hgc⟩ := hcgp
  obtain ⟨μ, hμ, hμd, htvc⟩ := hmp
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by linarith
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hBM := hE.BM_pos
  have hε := hE.ε_pos
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  set Z := krx_Z E P with hZdef
  set kk : ℝ → ℝ := fun t => P.K t / (krx_X E t * krx_L E t) with hkk
  have hZpos : ∀ t, 0 ≤ t → 0 < Z t := fun t ht => (hF t ht).2.2.2.2.2.2.1
  -- aggregate consumption is `κ Z^{Ση}`, so `Z` grows at the constant rate `gZ = gc/Ση`
  have hcZ : ∀ t, 0 ≤ t → krx_c E P t =
      stoneGeary_kappa E.ηA E.ηM E.ηS (krx_pA E) (krx_pS E) * Z t ^ (E.ηA + E.ηM + E.ηS) :=
    fun t ht => by
      obtain ⟨-, -, -, -, -, -, -, f1, f2, f3⟩ := hF t ht
      simp only [krx_c]
      rw [f1, f2, f3]
      exact stoneGeary_aggregator_demand hA hM hS hpA hpS (hZpos t ht)
  set gZ := gc / (E.ηA + E.ηM + E.ηS) with hgZ
  have hZexp : ∀ t, 0 ≤ t → Z t = Z 0 * Real.exp (gZ * t) := fun t ht => by
    have e := hgc t ht
    rw [hcZ t ht, hcZ 0 le_rfl, mul_assoc] at e
    have e2 := mul_left_cancel₀ (stoneGeary_kappa_pos hA hM hS hpA hpS).ne' e
    have h1 : Z t = (Z t ^ (E.ηA + E.ηM + E.ηS)) ^ (E.ηA + E.ηM + E.ηS)⁻¹ :=
      (Real.rpow_rpow_inv (hZpos t ht).le hs.ne').symm
    rw [h1, e2, Real.mul_rpow (Real.rpow_pos_of_pos (hZpos 0 le_rfl) _).le (Real.exp_pos _).le,
      Real.rpow_rpow_inv (hZpos 0 le_rfl).le hs.ne', ← Real.exp_mul]
    congr 2
    simp only [hgZ]
    field_simp
  -- Euler: `r = ρ + ε gZ` for `t > 0`
  have hZd : ∀ t, 0 < t → HasDerivAt Z (gZ * Z t) t := fun t ht => by
    have h1 := ((hasDerivAt_id' t).const_mul gZ).exp.const_mul (Z 0)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hZexp s (le_of_lt hs)
    · rw [hZexp t ht.le]; ring
  have hr : ∀ t, 0 < t → P.r t = E.ρ + krx_ε E * gZ := fun t ht => by
    have h1 := (equation_20_18 (ηA := E.ηA) (ηM := E.ηM) (ηS := E.ηS)
      (stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS) hε.ne' hZpos hμ hμd ht).1
    have h2 := h1.unique (hZd t ht)
    have hZt := hZpos t ht.le
    field_simp at h2
    simp only [krx_ε]
    linarith
  -- `k` is constant for `t > 0`
  have hkpos : ∀ t, 0 ≤ t → 0 < kk t := fun t ht => (hF t ht).2.2.2.2.2.1
  have hrk : ∀ t, 0 ≤ t → P.r t = E.BM * deriv E.f (kk t) := fun t ht => by
    rw [h.rM t ht, (hF t ht).2.1]
  have hanti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  set kbar := kk 1 with hkbar
  have hkconst : ∀ t, 0 < t → kk t = kbar := fun t ht => by
    have e : E.BM * deriv E.f (kk t) = E.BM * deriv E.f (kk 1) := by
      rw [← hrk t ht.le, ← hrk 1 zero_le_one, hr t ht, hr 1 one_pos]
    exact hanti.injOn (hkpos t ht.le) (hkpos 1 zero_le_one) (mul_left_cancel₀ hBM.ne' e)
  have hk0 : kk 0 = kbar := by
    have hKc : ContinuousAt P.K 0 := (h.manufacturing 0 le_rfl).continuousAt
    have hc : ContinuousAt kk 0 := by
      simp only [hkk]
      refine hKc.div ?_ (mul_pos (krx_X_pos hE 0) (krx_L_pos hE 0)).ne'
      exact ((krx_X_hasDerivAt E 0).continuousAt).mul (krx_L_hasDerivAt E 0).continuousAt
    have t1 : Tendsto kk (𝓝[>] 0) (𝓝 (kk 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto kk (𝓝[>] 0) (𝓝 kbar) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hkconst t ht).symm
    exact tendsto_nhds_unique t1 t2
  have hkall : ∀ t, 0 ≤ t → kk t = kbar := fun t ht => by
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0]; exact hk0
    · exact hkconst t h0
  have hKeq : ∀ t, 0 ≤ t → P.K t = kbar * krx_X E t * krx_L E t := fun t ht => by
    have e := hkall t ht
    simp only [hkk] at e
    rw [← e]
    field_simp [(krx_X_pos hE t).ne', (krx_L_pos hE t).ne']
  have hkb : 0 < kbar := hkall 1 zero_le_one ▸ hkpos 1 zero_le_one
  -- aggregate resource constraint: `Z + Δ = X φ` for `t > 0`
  set φ := E.BM * E.f kbar - (E.n + E.g) * kbar with hφ
  have hres : ∀ t, 0 < t → Z t + krx_Δ E = krx_X E t * φ := fun t ht => by
    obtain ⟨e1, e2, e3, -, -, -, -, -, -, -⟩ := hF t ht.le
    have hkt : P.K t / (krx_X E t * krx_L E t) = kbar := hkall t ht.le
    have hm := h.manufacturing t ht.le
    rw [e2, hkt] at hm
    have ha := h.agriculture t ht.le
    rw [e1, hkt] at ha
    have hsv := h.services t ht.le
    rw [e3, hkt] at hsv
    have hKd : HasDerivAt P.K ((E.n + E.g) * (kbar * krx_X E t * krx_L E t)) t := by
      have h1 := ((krx_X_hasDerivAt E t).const_mul kbar).mul (krx_L_hasDerivAt E t)
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds ht] with s hs
        exact hKeq s (le_of_lt hs)
      · ring
    have e := hKd.unique hm
    have hlab := h.labour t ht.le
    have hX := krx_X_pos hE t
    have hL := krx_L_pos hE t
    have hZt : Z t = krx_pA E * (P.cA t - E.γA) + P.cM t + krx_pS E * (P.cS t + E.γS) := rfl
    have hLM : P.LM t = krx_L E t - P.LA t - P.LS t := by linarith
    rw [hLM] at e
    have hcA : P.cA t = E.BA * (krx_X E t * P.LA t) * E.f kbar / krx_L E t := by
      rw [← ha]; field_simp
    have hcS : P.cS t = E.BS * (krx_X E t * P.LS t) * E.f kbar / krx_L E t := by
      rw [← hsv]; field_simp
    have hcM : P.cM t = (krx_X E t * E.BM * (krx_L E t - P.LA t - P.LS t) * E.f kbar -
        (E.n + E.g) * kbar * krx_X E t * krx_L E t) / krx_L E t := by
      rw [eq_div_iff hL.ne']
      have := e
      linarith
    rw [hZt, hcA, hcS, hcM]
    simp only [krx_Δ, krx_pA, krx_pS, hφ]
    have hBA := hE.BA_pos
    have hBS := hE.BS_pos
    field_simp
    ring
  -- separate the exponentials
  have hsep : ∀ t, 0 < t →
      Z 0 * Real.exp (gZ * t) + (-(E.X0 * φ)) * Real.exp (E.g * t) + krx_Δ E = 0 :=
    fun t ht => by
      have := hres t ht
      rw [hZexp t ht.le] at this
      simp only [krx_X] at this
      linarith
  have hZ0 := hZpos 0 le_rfl
  by_cases hgg : gZ = E.g
  · -- the CGP case
    have hsep' : ∀ t, 0 < t → (Z 0 - E.X0 * φ) * Real.exp (E.g * t) + krx_Δ E = 0 :=
      fun t ht => by have := hsep t ht; rw [hgg] at this; linarith
    obtain ⟨-, hΔ⟩ := krx_two_exp hg hsep'
    refine ⟨hΔ, kbar, hkb, ?_, hKeq, fun t ht => by rw [hZexp t ht, hgg]⟩
    rw [← hgg, ← hkall 1 zero_le_one, ← hrk 1 zero_le_one, hr 1 one_pos]
  · by_cases hg0 : gZ = 0
    · -- stationary `Z`: excluded by the transversality condition
      exfalso
      have hsep' : ∀ t, 0 < t → (-(E.X0 * φ)) * Real.exp (E.g * t) + (Z 0 + krx_Δ E) = 0 :=
        fun t ht => by
          have := hsep t ht
          rw [hg0, zero_mul, Real.exp_zero, mul_one] at this
          linarith
      obtain ⟨hφ0, -⟩ := krx_two_exp hg hsep'
      have hφz : φ = 0 := by
        have := hE.X0_pos
        rcases mul_eq_zero.mp (neg_eq_zero.mp hφ0) with h1 | h1
        · linarith
        · exact h1
      have hrρ : E.BM * deriv E.f kbar = E.ρ := by
        rw [← hkall 1 zero_le_one, ← hrk 1 zero_le_one, hr 1 one_pos, hg0, mul_zero, add_zero]
      have hW := (krx_wage_strictMono hconc hdiff).2 kbar hkb
      -- `n + g > ρ`
      have hngρ : E.ρ < E.n + E.g := by
        have h1 : E.BM * (kbar * deriv E.f kbar) < E.BM * E.f kbar :=
          mul_lt_mul_of_pos_left (by linarith) hBM
        have h2 : E.BM * E.f kbar = (E.n + E.g) * kbar := by simp only [hφ] at hφz; linarith
        have h3 : E.BM * (kbar * deriv E.f kbar) = E.ρ * kbar := by rw [← hrρ]; ring
        nlinarith
      -- the transversality expression is `C e^{(n + g − ρ)t}`, `C > 0`
      set C := krx_scale E * Z 0 ^ (-krx_ε E) * kbar * E.X0 with hC
      have hCpos : 0 < C := by
        have := stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS
        have := Real.rpow_pos_of_pos hZ0 (-krx_ε E)
        have := hE.X0_pos
        positivity
      have hge : ∀ t, 0 ≤ t → C ≤ Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t) :=
        fun t ht => by
          rw [hμ t ht, hKeq t ht, hZexp t ht, hg0, zero_mul, Real.exp_zero, mul_one]
          have hL := krx_L_pos hE t
          have e : Real.exp (-(E.ρ - E.n) * t) * (krx_scale E * Z 0 ^ (-krx_ε E)) *
              (kbar * krx_X E t * krx_L E t / krx_L E t) =
              C * Real.exp ((E.n + E.g - E.ρ) * t) := by
            rw [mul_div_cancel_right₀ _ hL.ne']
            simp only [hC, krx_X]
            rw [show (E.n + E.g - E.ρ) * t = -(E.ρ - E.n) * t + E.g * t by ring, Real.exp_add]
            ring
          rw [e]
          have : 1 ≤ Real.exp ((E.n + E.g - E.ρ) * t) :=
            Real.one_le_exp (mul_nonneg (by linarith) ht)
          nlinarith
      have hev := htvc.eventually (gt_mem_nhds hCpos)
      obtain ⟨t, h1, h2⟩ := (hev.and (eventually_ge_atTop 0)).exists
      linarith [hge t h2]
    · -- three distinct rates: `Z(0) = 0`, impossible
      exfalso
      obtain ⟨h1, -, -⟩ := krx_three_exp hg0 hg hgg hsep
      linarith

/-- A path that agrees on `[0, ∞)` with a differentiable function has the same derivative at
every `t > 0`. -/
theorem krx_hasDerivAt_of_eqOn {F G : ℝ → ℝ} {G' t : ℝ} (h : ∀ s, 0 ≤ s → F s = G s)
    (hG : HasDerivAt G G' t) (ht : 0 < t) : HasDerivAt F G' t := by
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact h s (le_of_lt hs)

/-- Acemoglu, Proposition 20.4, MS p. 819, as corrected. Let `f` be strictly concave on
`[0, ∞)`, differentiable with continuous positive `f'` on `(0, ∞)`, `f(0) ≥ 0`, and `n ≥ 0`,
`g > 0`. (1) If a CGP satisfying the household's maximum principle exists, (20.21)
`γ^A/B^A = γ^S/B^S` holds. (2) Conversely, under (20.21), if `k* > 0` solves
`B^M f'(k*) = ρ + εg`, `ρ − n > (1 − θ)Ση·g`, `K(0) = k*X(0)L(0)` and services demand is
positive at `t = 0`, such a CGP exists. -/
theorem proposition_20_4 {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfc : ContinuousOn (deriv E.f) (Ioi 0)) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hn : 0 ≤ E.n) (hg : 0 < E.g) :
    ((∃ P, krx_CGP E P ∧ krx_MaxPrinciple E P) → E.γA / E.BA = E.γS / E.BS) ∧
      (E.γA / E.BA = E.γS / E.BS → ∀ kstar, 0 < kstar →
        E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g →
        0 < E.ρ - E.n - (1 - krx_ε E) * E.g → E.K0 = kstar * E.X0 * E.L0 →
        E.γS < E.ηS * (krx_zstar E kstar * E.X0) / ((E.ηA + E.ηM + E.ηS) * krx_pS E) →
        ∃ P, krx_CGP E P ∧ krx_MaxPrinciple E P) := by
  refine ⟨fun ⟨P, hP, hmp⟩ => ?_, fun h21 kstar hk0 hks hd hK0 hserv => ?_⟩
  · exact (krx_Δ_eq_zero_iff hE).mp
      (krx_cgp_necessary hE hconc hdiff hfpos hf0 hg.ne' hP hmp).1
  · obtain ⟨h1, h2, -⟩ := krx_cgp_exists hE hconc hdiff hfc hf0 hn hg.le
      ((krx_Δ_eq_zero_iff hE).mpr h21) hk0 hks hd hK0 hserv
    exact ⟨_, h1, h2⟩

/-- Acemoglu, Exercise 20.5, MS p. 845: (1) Proposition 20.4 (`proposition_20_4`); (2) the CGP
effective capital–labour ratio is the unique `k* > 0` with `B^M f'(k*) = ρ + εg`
(`= ρ + θg` when `Ση = 1`), and every CGP with the maximum principle has `k ≡ k*`. -/
theorem exercise_20_5 {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) (hmp : krx_MaxPrinciple E P) :
    ∃ kstar, 0 < kstar ∧ E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g ∧
      (∀ k, 0 < k → E.BM * deriv E.f k = E.ρ + krx_ε E * E.g → k = kstar) ∧
      (∀ t, 0 ≤ t → P.K t / (krx_X E t * krx_L E t) = kstar) ∧
      (E.ηA + E.ηM + E.ηS = 1 → krx_ε E = E.θ) := by
  obtain ⟨-, kbar, hkb, hks, hK, -⟩ := krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp hmp
  have hanti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  refine ⟨kbar, hkb, hks, fun k hk hk' => hanti.injOn hk hkb
    (mul_left_cancel₀ hE.BM_pos.ne' (hk'.trans hks.symm)), fun t ht => ?_, fun h1 => ?_⟩
  · rw [hK t ht]
    field_simp [(krx_X_pos hE t).ne', (krx_L_pos hE t).ne']
  · simp only [krx_ε, stoneGeary_elasticity, h1]
    ring

/-- Acemoglu, (20.22), MS p. 820: in every CGP satisfying the maximum principle (`g ≠ 0`),
`ċ^A = g(c^A − γ^A)`, `ċ^M = g c^M` and `ċ^S = g(c^S + γ^S)` at every `t > 0`. -/
theorem equation_20_22 {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) (hmp : krx_MaxPrinciple E P) {t : ℝ} (ht : 0 < t) :
    HasDerivAt P.cA (E.g * (P.cA t - E.γA)) t ∧ HasDerivAt P.cM (E.g * P.cM t) t ∧
      HasDerivAt P.cS (E.g * (P.cS t + E.γS)) t := by
  obtain ⟨-, -, -, -, -, hZ⟩ := krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp hmp
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 hcgp.1
  set Z0 := krx_Z E P 0
  have hs : E.ηA + E.ηM + E.ηS ≠ 0 := by
    have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos; positivity
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have he : HasDerivAt (fun s => Z0 * Real.exp (E.g * s)) (E.g * (Z0 * Real.exp (E.g * t))) t := by
    have := ((hasDerivAt_id' t).const_mul E.g).exp.const_mul Z0
    convert this using 1; ring
  have hZt := hZ t ht.le
  obtain ⟨-, -, -, -, -, -, -, f1, f2, f3⟩ := hF t ht.le
  refine ⟨krx_hasDerivAt_of_eqOn (G := fun s => stoneGeary_demandA E.ηA E.ηM E.ηS E.γA
      (krx_pA E) (Z0 * Real.exp (E.g * s))) (fun s hs' => by rw [(hF s hs').2.2.2.2.2.2.2.1,
        hZ s hs']) ?_ ht,
    krx_hasDerivAt_of_eqOn (G := fun s => stoneGeary_demandM E.ηA E.ηM E.ηS
      (Z0 * Real.exp (E.g * s))) (fun s hs' => by rw [(hF s hs').2.2.2.2.2.2.2.2.1,
        hZ s hs']) ?_ ht,
    krx_hasDerivAt_of_eqOn (G := fun s => stoneGeary_demandS E.ηA E.ηM E.ηS E.γS
      (krx_pS E) (Z0 * Real.exp (E.g * s))) (fun s hs' => by rw [(hF s hs').2.2.2.2.2.2.2.2.2,
        hZ s hs']) ?_ ht⟩
  · rw [f1, hZt]
    unfold stoneGeary_demandA
    have := (he.mul_const (E.ηA / ((E.ηA + E.ηM + E.ηS) * krx_pA E))).const_add E.γA
    convert this using 1
    · funext s; field_simp
    · field_simp; ring
  · rw [f2, hZt]
    unfold stoneGeary_demandM
    have := (he.mul_const (E.ηM / (E.ηA + E.ηM + E.ηS)))
    convert this using 1
    · funext s; field_simp
    · field_simp
  · rw [f3, hZt]
    unfold stoneGeary_demandS
    have := (he.mul_const (E.ηS / ((E.ηA + E.ηM + E.ηS) * krx_pS E))).sub_const E.γS
    convert this using 1
    · funext s; field_simp
    · field_simp; ring

/-- Acemoglu, Proposition 20.4, MS p. 820, sectoral employment, **corrected**: in every CGP
satisfying the maximum principle (`g ≠ 0`, `k ≡ k*`), at every `t > 0`,
`L̇^A = n L^A − g γ^A L/(B^A X f(k*))`, `L̇^M = n L^M`, `L̇^S = n L^S + g γ^S L/(B^S X f(k*))`;
i.e. `L̇^A/L^A = n − g γ^A L(t)/(B^A X(t) f(k*) L^A(t))`. The book omits the factor `L(t)`
(`krx_employment_printed_false`). -/
theorem krx_cgp_employment {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) (hmp : krx_MaxPrinciple E P) {kstar t : ℝ}
    (hk : ∀ s, 0 ≤ s → P.K s / (krx_X E s * krx_L E s) = kstar) (ht : 0 < t) :
    HasDerivAt P.LA (E.n * P.LA t - E.g * (E.γA * krx_L E t /
        (E.BA * krx_X E t * E.f kstar))) t ∧
      HasDerivAt P.LM (E.n * P.LM t) t ∧
      HasDerivAt P.LS (E.n * P.LS t + E.g * (E.γS * krx_L E t /
        (E.BS * krx_X E t * E.f kstar))) t := by
  obtain ⟨hΔ, -, -, -, -, hZ⟩ := krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp hmp
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 hcgp.1
  have h := hcgp.1
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by linarith
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hBA := hE.BA_pos
  have hBS := hE.BS_pos
  have hX0 := hE.X0_pos
  have hL0 := hE.L0_pos
  set Z0 := krx_Z E P 0
  -- `f(k*) > 0` from the agricultural market
  have hfk : 0 < E.f kstar := by
    have ha := h.agriculture 0 le_rfl
    rw [(hF 0 le_rfl).1, hk 0 le_rfl] at ha
    have hc := h.household.1.cA_pos 0 le_rfl
    have hcA : 0 < P.cA 0 := lt_of_le_of_lt hE.γA_nonneg hc
    have h1 : 0 < P.cA 0 * krx_L E 0 := mul_pos hcA (krx_L_pos hE 0)
    rw [ha] at h1
    have h2 : 0 < E.BA * (krx_X E 0 * P.LA 0) :=
      mul_pos hBA (mul_pos (krx_X_pos hE 0) (h.LA_pos 0 le_rfl))
    exact pos_of_mul_pos_right h1 h2.le
  -- closed forms on `[0, ∞)`
  set a1 := E.γA * E.L0 / (E.BA * E.X0 * E.f kstar)
  set a2 := E.ηA * Z0 / ((E.ηA + E.ηM + E.ηS) * krx_pA E) * E.L0 / (E.BA * E.X0 * E.f kstar)
  set b1 := E.γS * E.L0 / (E.BS * E.X0 * E.f kstar)
  set b2 := E.ηS * Z0 / ((E.ηA + E.ηM + E.ηS) * krx_pS E) * E.L0 / (E.BS * E.X0 * E.f kstar)
  have hLA : ∀ s, 0 ≤ s → P.LA s = a1 * Real.exp ((E.n - E.g) * s) + a2 * Real.exp (E.n * s) :=
    fun s hs' => by
      have ha := h.agriculture s hs'
      rw [(hF s hs').1, hk s hs'] at ha
      have hX := krx_X_pos hE s
      have hden : 0 < E.BA * krx_X E s * E.f kstar := by positivity
      have e1 : P.LA s = P.cA s * krx_L E s / (E.BA * krx_X E s * E.f kstar) := by
        rw [eq_div_iff hden.ne', ha]; ring
      rw [e1, (hF s hs').2.2.2.2.2.2.2.1, hZ s hs']
      simp only [a1, a2, krx_X, krx_L, stoneGeary_demandA]
      rw [show (E.n - E.g) * s = E.n * s - E.g * s by ring, Real.exp_sub]
      field_simp [hpA.ne', hs.ne', hfk.ne', hBA.ne', hX0.ne']
  have hLS : ∀ s, 0 ≤ s → P.LS s = -(b1 * Real.exp ((E.n - E.g) * s)) + b2 * Real.exp (E.n * s) :=
    fun s hs' => by
      have ha := h.services s hs'
      rw [(hF s hs').2.2.1, hk s hs'] at ha
      have hX := krx_X_pos hE s
      have hden : 0 < E.BS * krx_X E s * E.f kstar := by positivity
      have e1 : P.LS s = P.cS s * krx_L E s / (E.BS * krx_X E s * E.f kstar) := by
        rw [eq_div_iff hden.ne', ha]; ring
      rw [e1, (hF s hs').2.2.2.2.2.2.2.2.2, hZ s hs']
      simp only [b1, b2, krx_X, krx_L, stoneGeary_demandS]
      rw [show (E.n - E.g) * s = E.n * s - E.g * s by ring, Real.exp_sub]
      field_simp [hpS.ne', hs.ne', hfk.ne', hBS.ne', hX0.ne']
      ring
  have hab : a1 = b1 := by
    have h21 := (krx_Δ_eq_zero_iff hE).mp hΔ
    simp only [a1, b1]
    rw [show E.γA * E.L0 / (E.BA * E.X0 * E.f kstar) = E.γA / E.BA * (E.L0 / (E.X0 * E.f kstar))
      by field_simp, h21]
    field_simp
  have hLM : ∀ s, 0 ≤ s → P.LM s = (E.L0 - a2 - b2) * Real.exp (E.n * s) := fun s hs' => by
    have := h.labour s hs'
    rw [hLA s hs', hLS s hs', hab] at this
    simp only [krx_L] at this
    linarith
  have d1 : ∀ c : ℝ, HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t :=
    fun c => by
      have := ((hasDerivAt_id' t).const_mul c).exp
      convert this using 1; ring
  have hLt : krx_L E t = E.L0 * Real.exp (E.n * t) := rfl
  have hXt : krx_X E t = E.X0 * Real.exp (E.g * t) := rfl
  have hq : E.γA * krx_L E t / (E.BA * krx_X E t * E.f kstar) =
      a1 * Real.exp ((E.n - E.g) * t) := by
    rw [hLt, hXt, show (E.n - E.g) * t = E.n * t - E.g * t by ring, Real.exp_sub]
    simp only [a1]
    field_simp
  have hq' : E.γS * krx_L E t / (E.BS * krx_X E t * E.f kstar) =
      b1 * Real.exp ((E.n - E.g) * t) := by
    rw [hLt, hXt, show (E.n - E.g) * t = E.n * t - E.g * t by ring, Real.exp_sub]
    simp only [b1]
    field_simp
  refine ⟨krx_hasDerivAt_of_eqOn hLA (((d1 _).const_mul a1).add ((d1 _).const_mul a2)) ht
      |>.congr_deriv ?_,
    krx_hasDerivAt_of_eqOn hLM ((d1 _).const_mul (E.L0 - a2 - b2)) ht |>.congr_deriv ?_,
    krx_hasDerivAt_of_eqOn hLS (((d1 _).const_mul b1).neg.add ((d1 _).const_mul b2)) ht
      |>.congr_deriv ?_⟩
  · rw [hLA t ht.le, hq]; ring
  · rw [hLM t ht.le]; ring
  · rw [hLS t ht.le, hq']; ring

/-- Acemoglu, Proposition 20.4, MS p. 820 ("the share of national income accruing to capital is
constant"): in every CGP satisfying the maximum principle (`g ≠ 0`), the interest rate is
constant, `r = B^M f'(k*)`, and capital income `rK` is the constant share `k* f'(k*)/f(k*)` of
the value of output `B^M X L f(k*)`. -/
theorem krx_cgp_capital_share {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) (hmp : krx_MaxPrinciple E P) :
    ∃ kstar, 0 < kstar ∧ ∀ t, 0 ≤ t → P.r t = E.BM * deriv E.f kstar ∧
      P.r t * P.K t = kstar * deriv E.f kstar / E.f kstar *
        (E.BM * krx_X E t * krx_L E t * E.f kstar) := by
  obtain ⟨-, kbar, hkb, -, hK, -⟩ := krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp hmp
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 hcgp.1
  have hW := (krx_wage_strictMono hconc hdiff).2 kbar hkb
  have hfk : 0 < E.f kbar := by
    have := hfpos kbar hkb
    nlinarith
  refine ⟨kbar, hkb, fun t ht => ?_⟩
  have hkt : P.K t / (krx_X E t * krx_L E t) = kbar := by
    rw [hK t ht]; field_simp [(krx_X_pos hE t).ne', (krx_L_pos hE t).ne']
  have hr : P.r t = E.BM * deriv E.f kbar := by rw [hcgp.1.rM t ht, (hF t ht).2.1, hkt]
  refine ⟨hr, ?_⟩
  rw [hr, hK t ht]
  field_simp

/-- Acemoglu, Proposition 20.3, MS p. 819 (Exercise 20.4 (1)), with the hypothesis `g ≠ 0`:
if `γ^A > 0` or `γ^S > 0`, no balanced growth path satisfying the household's maximum principle
exists. With a nonzero common growth rate, (20.19)–(20.20) at two dates force `γ^A = γ^S = 0`;
with a zero rate, the path would be a CGP with stationary `Z`, which `krx_cgp_necessary`
excludes. -/
theorem proposition_20_3 {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hγ : 0 < E.γA ∨ 0 < E.γS) : ¬ ∃ P, krx_BGP E P ∧ krx_MaxPrinciple E P := by
  rintro ⟨P, ⟨h, gb, hgb⟩, hmp⟩
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  by_cases hgb0 : gb = 0
  · -- constant consumption: a CGP with stationary `Z`
    have hconst : ∀ t, 0 ≤ t → P.cA t = P.cA 0 ∧ P.cM t = P.cM 0 ∧ P.cS t = P.cS 0 :=
      fun t ht => by
        obtain ⟨e1, e2, e3⟩ := hgb t ht
        rw [hgb0, zero_mul, Real.exp_zero, mul_one] at e1 e2 e3
        exact ⟨e1, e2, e3⟩
    have hcgp : krx_CGP E P := ⟨h, 0, fun t ht => by
      obtain ⟨e1, e2, e3⟩ := hconst t ht
      simp only [krx_c, e1, e2, e3, zero_mul, Real.exp_zero, mul_one]⟩
    obtain ⟨-, -, -, -, -, hZ⟩ := krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp hmp
    have hZ1 := hZ 1 zero_le_one
    have hZc : krx_Z E P 1 = krx_Z E P 0 := by
      obtain ⟨e1, e2, e3⟩ := hconst 1 zero_le_one
      simp only [krx_Z, e1, e2, e3]
    rw [hZc, mul_one] at hZ1
    have hZ0 := (hF 0 le_rfl).2.2.2.2.2.2.1
    have : Real.exp E.g = 1 := by
      have := mul_left_cancel₀ hZ0.ne' (hZ1.symm.trans (mul_one _).symm)
      exact this
    exact hg ((Real.exp_eq_one_iff _).mp this)
  · -- nonzero common rate: (20.19)–(20.20) at all dates force `γ^A = γ^S = 0`
    have h19 : ∀ t, 0 ≤ t → krx_pA E * (P.cA t - E.γA) / E.ηA = P.cM t / E.ηM ∧
        krx_pS E * (P.cS t + E.γS) / E.ηS = P.cM t / E.ηM := fun t ht => by
      obtain ⟨-, -, -, -, -, -, -, f1, f2, f3⟩ := hF t ht
      rw [f1, f2, f3]
      exact ⟨equation_20_10 hA hM hS hpA, equation_20_11 hA hM hS hpS⟩
    have hA' : ∀ t, 0 < t → (krx_pA E * P.cA 0 * E.ηM - E.ηA * P.cM 0) * Real.exp (gb * t) +
        (-(krx_pA E * E.γA * E.ηM)) = 0 := fun t ht => by
      have e := (h19 t ht.le).1
      obtain ⟨e1, e2, -⟩ := hgb t ht.le
      rw [e1, e2, div_eq_div_iff hA.ne' hM.ne'] at e
      linear_combination e
    have hS' : ∀ t, 0 < t → (krx_pS E * P.cS 0 * E.ηM - E.ηS * P.cM 0) * Real.exp (gb * t) +
        krx_pS E * E.γS * E.ηM = 0 := fun t ht => by
      have e := (h19 t ht.le).2
      obtain ⟨-, e2, e3⟩ := hgb t ht.le
      rw [e3, e2, div_eq_div_iff hS.ne' hM.ne'] at e
      linear_combination e
    obtain ⟨-, hγA⟩ := krx_two_exp hgb0 hA'
    obtain ⟨-, hγS⟩ := krx_two_exp hgb0 hS'
    have hγA0 : E.γA = 0 := by
      have : krx_pA E * E.γA * E.ηM = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · linarith
        · exact h2
      · linarith
    have hγS0 : E.γS = 0 := by
      rcases mul_eq_zero.mp hγS with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · linarith
        · exact h2
      · linarith
    rcases hγ with h1 | h1 <;> linarith

/-- Acemoglu, Exercise 20.4 (1), MS p. 844: Proposition 20.3 (`proposition_20_3`). -/
theorem exercise_20_4_1 {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hγ : 0 < E.γA ∨ 0 < E.γS) : ¬ ∃ P, krx_BGP E P ∧ krx_MaxPrinciple E P :=
  proposition_20_3 hE hconc hdiff hfpos hf0 hg hγ

end KRXGrowth

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Kongsamut–Rebelo–Xie: concrete economies and the printed errors (Acemoglu §20.1)

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 815–820.

All examples use `f(k) = √k` (`krx_sqrt_facts`), `B^j = 1`, `θ = 2`.

* `krx_example1`: `Ση = 1`, `L(0) = 2`, `g = 1/8`, `γ^A = γ^S = 1/10`: a CGP with the maximum
  principle (non-vacuity of `krx_CGP`, `krx_MaxPrinciple`, `krx_Equilibrium`).
* `krx_employment_printed_false` (Prop 20.4, p. 820): the printed `L̇^A/L^A` fails there
  (`L(t) = 2 ≠ 1`).
* `equation_20_18_printed_false` (Prop 20.2, p. 819): with `Ση = 3` (`krx_example2`) an
  equilibrium has `ċ^M/c^M = 1/16 ≠ (r − ρ)/θ = 1/8`.
* `proposition_20_2_tvc`: along a CGP-form path the transversality condition holds iff
  `ρ − n > (1 − θ)Ση·g`; `proposition_20_2_tvc_printed_false`: Assumption 4 (`ρ − n > (1 − θ)g`)
  does not suffice.
* `krx_example3` (`g = 0`, `γ^A/B^A ≠ γ^S/B^S`): a stationary equilibrium, which is both a BGP
  and a CGP: `proposition_20_3_printed_false`, `proposition_20_4_only_if_printed_false`.
* `proposition_20_4_if_printed_false`: (20.21) holds but `K(0) ≠ k*X(0)L(0)`, and no CGP with the
  maximum principle exists.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth

section KRXCounterexamples

/-- `f(k) = √k`: strictly concave on `[0, ∞)`, differentiable with `f'(k) = 1/(2√k) > 0`
continuous on `(0, ∞)`, `f(0) = 0`, `f'(1) = 1/2`. -/
theorem krx_sqrt_facts :
    StrictConcaveOn ℝ (Ici 0) Real.sqrt ∧ (∀ k, 0 < k → DifferentiableAt ℝ Real.sqrt k) ∧
      ContinuousOn (deriv Real.sqrt) (Ioi 0) ∧ (∀ k, 0 < k → 0 < deriv Real.sqrt k) ∧
      0 ≤ Real.sqrt 0 ∧ (∀ k, 0 < k → deriv Real.sqrt k = 1 / (2 * Real.sqrt k)) := by
  have hd : ∀ k, 0 < k → deriv Real.sqrt k = 1 / (2 * Real.sqrt k) := fun k hk =>
    (Real.hasDerivAt_sqrt hk.ne').deriv
  refine ⟨Real.strictConcaveOn_sqrt, fun k hk => (Real.hasDerivAt_sqrt hk.ne').differentiableAt,
    ?_, fun k hk => by rw [hd k hk]; have := Real.sqrt_pos.mpr hk; positivity,
    by simp, hd⟩
  have : ContinuousOn (fun k => 1 / (2 * Real.sqrt k)) (Ioi 0) := by
    refine continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_
    intro k hk
    have := Real.sqrt_pos.mpr (mem_Ioi.mp hk)
    positivity
  exact this.congr fun k hk => hd k hk

theorem krx_sqrt_deriv_one : deriv Real.sqrt 1 = 1 / 2 := by
  rw [krx_sqrt_facts.2.2.2.2.2 1 one_pos, Real.sqrt_one]; norm_num

/-- Example economy 1: `θ = 2`, `ρ = 1/4`, `n = 0`, `g = 1/8`, `η^j = 1/3`, `γ^A = γ^S = 1/10`,
`B^j = 1`, `L(0) = 2`, `X(0) = 1`, `K(0) = 2`, `f = √·`; `ε = θ = 2`, `k* = 1`, `z* = 7/8`. -/
noncomputable def krx_example1 : krx_Economy where
  θ := 2
  ρ := 1 / 4
  n := 0
  g := 1 / 8
  ηA := 1 / 3
  ηM := 1 / 3
  ηS := 1 / 3
  γA := 1 / 10
  γS := 1 / 10
  BA := 1
  BM := 1
  BS := 1
  L0 := 2
  X0 := 1
  K0 := 2
  f := Real.sqrt

theorem krx_example1_admissible : krx_Admissible krx_example1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [krx_example1, stoneGeary_elasticity]

/-- Non-vacuity: economy 1 has a CGP satisfying the household's maximum principle (Proposition
20.4, `krx_cgp_exists`), with `k ≡ 1`. -/
theorem krx_example1_cgp :
    krx_CGP krx_example1 (krx_detrendedPath krx_example1 (fun _ => 1)
        (fun _ => krx_zstar krx_example1 1)) ∧
      krx_MaxPrinciple krx_example1 (krx_detrendedPath krx_example1 (fun _ => 1)
        (fun _ => krx_zstar krx_example1 1)) ∧
      ∀ t, 0 ≤ t → (krx_detrendedPath krx_example1 (fun _ => 1)
        (fun _ => krx_zstar krx_example1 1)).K t / (krx_X krx_example1 t *
          krx_L krx_example1 t) = 1 := by
  obtain ⟨hc, hd, hcd, -, h0, -⟩ := krx_sqrt_facts
  obtain ⟨h1, h2, h3, -⟩ := krx_cgp_exists krx_example1_admissible hc hd hcd h0
    (by norm_num [krx_example1]) (by norm_num [krx_example1])
    (by norm_num [krx_Δ, krx_pA, krx_pS, krx_example1]) one_pos
    (by simp only [krx_example1, krx_ε, stoneGeary_elasticity]; rw [krx_sqrt_deriv_one]; norm_num)
    (by norm_num [krx_example1, krx_ε, stoneGeary_elasticity])
    (by norm_num [krx_example1])
    (by norm_num [krx_example1, krx_zstar, krx_pS])
  exact ⟨h1, h2, h3⟩

/-- Acemoglu, Proposition 20.4, MS p. 820: the printed employment growth rate
`L̇^A/L^A = n − g(γ^A/L^A)/(B^A X f(k*))` is false when `L(t) ≠ 1`; in economy 1 at `t = 1`
(`L = 2`) it contradicts the correct rate of `krx_cgp_employment`. -/
theorem krx_employment_printed_false :
    ¬ ∀ (E : krx_Economy) (P : krx_Path) (kstar : ℝ), krx_Admissible E → krx_CGP E P →
      krx_MaxPrinciple E P → (∀ t, 0 ≤ t → P.K t / (krx_X E t * krx_L E t) = kstar) →
      ∀ t, 0 < t → HasDerivAt P.LA (P.LA t * (E.n - E.g * (E.γA / P.LA t) /
        (E.BA * krx_X E t * E.f kstar))) t := by
  intro H
  obtain ⟨hcgp, hmp, hk⟩ := krx_example1_cgp
  obtain ⟨hc, hd, -, hfp, h0, -⟩ := krx_sqrt_facts
  have hE := krx_example1_admissible
  have h1 := H _ _ 1 hE hcgp hmp hk 1 one_pos
  have h2 := (krx_cgp_employment hE hc hd hfp h0 (by norm_num [krx_example1]) hcgp hmp hk
    one_pos).1
  have e := h1.unique h2
  have hLA := hcgp.1.LA_pos 1 zero_le_one
  set LA := (krx_detrendedPath krx_example1 (fun _ => 1) (fun _ => krx_zstar krx_example1 1)).LA 1
  have hX : krx_X krx_example1 1 = Real.exp (1 / 8) := by
    simp [krx_X, krx_example1]
  have hL : krx_L krx_example1 1 = 2 := by simp [krx_L, krx_example1]
  rw [hX, hL] at e
  simp only [krx_example1, Real.sqrt_one] at e
  field_simp at e
  have := Real.exp_pos (1 / 8)
  nlinarith

/-- Example economy 2: as economy 1 but `η^j = 1` (`Ση = 3`), `g = 1/16`, `L(0) = 1`,
`K(0) = 1`; `ε = 1 − (1 − θ)Ση = 4`, `k* = 1`, `z* = 15/16`. -/
noncomputable def krx_example2 : krx_Economy where
  θ := 2
  ρ := 1 / 4
  n := 0
  g := 1 / 16
  ηA := 1
  ηM := 1
  ηS := 1
  γA := 1 / 10
  γS := 1 / 10
  BA := 1
  BM := 1
  BS := 1
  L0 := 1
  X0 := 1
  K0 := 1
  f := Real.sqrt

theorem krx_example2_admissible : krx_Admissible krx_example2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [krx_example2, stoneGeary_elasticity]

/-- Acemoglu, (20.18), MS p. 819: the printed Euler equation `ċ^M/c^M = (r − ρ)/θ` is false
without `Ση = 1`. In economy 2 (`Ση = 3`) the CGP is an equilibrium with `r = 1/2`,
`(r − ρ)/θ = 1/8`, but `ċ^M/c^M = g = 1/16 = (r − ρ)/ε` (`equation_20_18`). -/
theorem equation_20_18_printed_false :
    ¬ ∀ (E : krx_Economy) (P : krx_Path), krx_Admissible E → krx_Equilibrium E P →
      ∀ t, 0 < t → HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / E.θ)) t := by
  intro H
  have hE := krx_example2_admissible
  obtain ⟨hc, hd, hcd, hfp, h0, -⟩ := krx_sqrt_facts
  obtain ⟨hcgp, hmp, -, hr⟩ := krx_cgp_exists hE hc hd hcd h0
    (by norm_num [krx_example2]) (by norm_num [krx_example2])
    (by norm_num [krx_Δ, krx_pA, krx_pS, krx_example2]) one_pos
    (by simp only [krx_example2, krx_ε, stoneGeary_elasticity]; rw [krx_sqrt_deriv_one]; norm_num)
    (by norm_num [krx_example2, krx_ε, stoneGeary_elasticity])
    (by norm_num [krx_example2])
    (by norm_num [krx_example2, krx_zstar, krx_pS])
  have h1 := H _ _ hE hcgp.1 1 one_pos
  have h2 := (equation_20_22 hE hc hd hfp h0 (by norm_num [krx_example2]) hcgp hmp one_pos).2.1
  have e := h1.unique h2
  have hcM := hcgp.1.household.1.cM_pos 1 zero_le_one
  rw [hr 1 zero_le_one] at e
  simp only [krx_example2] at e hcM
  rw [krx_sqrt_deriv_one] at e
  nlinarith

/-- Acemoglu, Proposition 20.2, MS p. 819, the transversality condition, corrected. Along a
CGP-form path (`a = kX`, `μ = A(zX)^{−ε}`, `X = X(0)e^{gt}`), the transversality condition
`e^{−(ρ−n)t}μ(t)a(t) → 0` holds iff `ρ − n > (1 − ε)g = (1 − θ)Ση·g`. -/
theorem proposition_20_2_tvc {ρ n g ε A z k X0 : ℝ} (hA : 0 < A) (hz : 0 < z) (hk : 0 < k)
    (hX : 0 < X0) :
    Tendsto (fun t => Real.exp (-(ρ - n) * t) * (A * (z * (X0 * Real.exp (g * t))) ^ (-ε)) *
        (k * (X0 * Real.exp (g * t)))) atTop (𝓝 0) ↔ 0 < ρ - n - (1 - ε) * g := by
  set C := A * (z * X0) ^ (-ε) * k * X0 with hC
  have hCpos : 0 < C := by have := Real.rpow_pos_of_pos (mul_pos hz hX) (-ε); positivity
  have he : ∀ t, Real.exp (-(ρ - n) * t) * (A * (z * (X0 * Real.exp (g * t))) ^ (-ε)) *
      (k * (X0 * Real.exp (g * t))) = C * Real.exp (-(ρ - n - (1 - ε) * g) * t) := fun t => by
    rw [← mul_assoc z, Real.mul_rpow (mul_pos hz hX).le (Real.exp_pos _).le, ← Real.exp_mul]
    simp only [hC]
    rw [show -(ρ - n - (1 - ε) * g) * t = -(ρ - n) * t + g * t * -ε + g * t by ring,
      Real.exp_add, Real.exp_add]
    ring
  simp only [he]
  constructor
  · intro h
    by_contra hd
    have hd' := not_lt.mp hd
    obtain ⟨t, h1, h2⟩ := ((h.eventually (gt_mem_nhds hCpos)).and (eventually_ge_atTop 0)).exists
    have : 1 ≤ Real.exp (-(ρ - n - (1 - ε) * g) * t) :=
      Real.one_le_exp (mul_nonneg (by linarith) h2)
    nlinarith
  · intro hd
    have := (krx_exp_neg_tendsto hd).const_mul C
    rwa [mul_zero] at this

/-- Acemoglu, Proposition 20.2, MS p. 819: "provided Assumption 4 holds, the transversality
condition is satisfied" is false without `Ση = 1`. With `θ = 1/2`, `η^j = 1/2` (`Ση = 3/2`,
`ε = 1/4`), `n = 0`, `g = 1`, `ρ = 5/8`, Assumption 4 `ρ − n > (1 − θ)g` holds but the CGP's
transversality condition fails (`ρ − n < (1 − θ)Ση·g = 3/4`). -/
theorem proposition_20_2_tvc_printed_false :
    ¬ ∀ θ ρ n g ηA ηM ηS : ℝ, 0 < ηA → 0 < ηM → 0 < ηS →
      0 < stoneGeary_elasticity θ ηA ηM ηS → θ ≠ 1 → (1 - θ) * g < ρ - n →
      ∀ A z k X0 : ℝ, 0 < A → 0 < z → 0 < k → 0 < X0 →
        Tendsto (fun t => Real.exp (-(ρ - n) * t) *
          (A * (z * (X0 * Real.exp (g * t))) ^ (-stoneGeary_elasticity θ ηA ηM ηS)) *
          (k * (X0 * Real.exp (g * t)))) atTop (𝓝 0) := by
  intro H
  have h := H (1 / 2) (5 / 8) 0 1 (1 / 2) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [stoneGeary_elasticity]) (by norm_num) (by norm_num) 1 1 1 1
    one_pos one_pos one_pos one_pos
  rw [proposition_20_2_tvc one_pos one_pos one_pos one_pos] at h
  norm_num [stoneGeary_elasticity] at h

/-- Example economy 3: no technical progress, `g = 0`; `θ = 2`, `ρ = 1/2`, `n = 0`, `η^j = 1/3`,
`γ^A = 1/10 ≠ γ^S = 1/20` (so (20.21) fails, `Δ = 1/20`), `B^j = 1`, `L(0) = X(0) = K(0) = 1`;
`k* = 1`, `z* = 19/20`. -/
noncomputable def krx_example3 : krx_Economy where
  θ := 2
  ρ := 1 / 2
  n := 0
  g := 0
  ηA := 1 / 3
  ηM := 1 / 3
  ηS := 1 / 3
  γA := 1 / 10
  γS := 1 / 20
  BA := 1
  BM := 1
  BS := 1
  L0 := 1
  X0 := 1
  K0 := 1
  f := Real.sqrt

theorem krx_example3_admissible : krx_Admissible krx_example3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [krx_example3, stoneGeary_elasticity]

theorem krx_example3_X (t : ℝ) : krx_X krx_example3 t = 1 := by simp [krx_X, krx_example3]

/-- Economy 3 has a stationary equilibrium satisfying the maximum principle. -/
theorem krx_example3_equilibrium :
    krx_Equilibrium krx_example3 (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)) ∧
      krx_MaxPrinciple krx_example3
        (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)) := by
  have hE := krx_example3_admissible
  obtain ⟨-, -, hcd, -, -, -⟩ := krx_sqrt_facts
  have hd : (0 : ℝ) < krx_example3.ρ - krx_example3.n - (1 - krx_ε krx_example3) * krx_example3.g :=
    by norm_num [krx_example3]
  obtain ⟨h1, h2, -⟩ := krx_equilibrium_of_detrended hE (k := fun _ => 1) (c := fun _ => 19 / 20)
    (μ := fun t => Real.exp (-(krx_example3.ρ - krx_example3.n -
      (1 - krx_ε krx_example3) * krx_example3.g) * t) * (19 / 20 : ℝ) ^ (-krx_ε krx_example3))
    hcd (fun _ _ => one_pos) (fun _ _ => by simp [krx_example3])
    (fun t _ => (hasDerivAt_const t (1 : ℝ)).congr_deriv (by
      rw [krx_example3_X]; norm_num [krx_Δ, krx_pA, krx_pS, krx_example3]))
    (fun _ _ => by norm_num) continuousOn_const (fun _ _ => rfl)
    (fun t _ => by
      have := ((hasDerivAt_id' t).const_mul (-(krx_example3.ρ - krx_example3.n -
        (1 - krx_ε krx_example3) * krx_example3.g))).exp.mul_const
        ((19 / 20 : ℝ) ^ (-krx_ε krx_example3))
      refine this.congr_deriv ?_
      simp only [krx_example3]
      rw [krx_sqrt_deriv_one]
      ring)
    (by
      have := (krx_exp_neg_tendsto hd).mul_const ((19 / 20 : ℝ) ^ (-krx_ε krx_example3) * 1)
      rw [zero_mul] at this
      refine this.congr fun t => ?_
      ring)
    (by norm_num [krx_example3])
    (fun t _ => by rw [krx_example3_X]; norm_num [krx_example3, krx_pS])
    (fun t _ => by rw [krx_example3_X]; norm_num [krx_example3, krx_Δ, krx_pA, krx_pS])
  exact ⟨h1, h2⟩

/-- Economy 3's equilibrium has constant consumption of all three goods. -/
theorem krx_example3_constant (t : ℝ) :
    (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cA t =
        (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cA 0 ∧
      (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cM t =
        (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cM 0 ∧
      (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cS t =
        (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)).cS 0 := by
  simp [krx_detrendedPath, krx_example3_X]

/-- Acemoglu, Proposition 20.3, MS p. 819: false as printed without `g ≠ 0`. Economy 3 has
`γ^A > 0`, `g = 0`, and a BGP (every consumption constant, rate `0`) satisfying the maximum
principle. -/
theorem proposition_20_3_printed_false :
    ¬ ∀ E : krx_Economy, krx_Admissible E → StrictConcaveOn ℝ (Ici 0) E.f →
      (∀ k, 0 < k → DifferentiableAt ℝ E.f k) → (∀ k, 0 < k → 0 < deriv E.f k) → 0 ≤ E.f 0 →
      (0 < E.γA ∨ 0 < E.γS) → ¬ ∃ P, krx_BGP E P ∧ krx_MaxPrinciple E P := by
  intro H
  obtain ⟨hc, hd, -, hfp, h0, -⟩ := krx_sqrt_facts
  obtain ⟨heq, hmp⟩ := krx_example3_equilibrium
  refine H krx_example3 krx_example3_admissible hc hd hfp h0 (Or.inl (by norm_num [krx_example3]))
    ⟨_, ⟨heq, 0, fun t _ => ?_⟩, hmp⟩
  obtain ⟨e1, e2, e3⟩ := krx_example3_constant t
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact ⟨e1, e2, e3⟩

/-- Acemoglu, Proposition 20.4, MS p. 819 ("only if"): false as printed without `g ≠ 0`.
Economy 3 has a CGP satisfying the maximum principle although `γ^A/B^A ≠ γ^S/B^S`. -/
theorem proposition_20_4_only_if_printed_false :
    ¬ ∀ E : krx_Economy, krx_Admissible E → StrictConcaveOn ℝ (Ici 0) E.f →
      (∀ k, 0 < k → DifferentiableAt ℝ E.f k) → (∀ k, 0 < k → 0 < deriv E.f k) → 0 ≤ E.f 0 →
      (∃ P, krx_CGP E P ∧ krx_MaxPrinciple E P) → E.γA / E.BA = E.γS / E.BS := by
  intro H
  obtain ⟨hc, hd, -, hfp, h0, -⟩ := krx_sqrt_facts
  obtain ⟨heq, hmp⟩ := krx_example3_equilibrium
  have h := H krx_example3 krx_example3_admissible hc hd hfp h0
    ⟨_, ⟨heq, 0, fun t _ => ?_⟩, hmp⟩
  · norm_num [krx_example3] at h
  · obtain ⟨e1, e2, e3⟩ := krx_example3_constant t
    simp only [krx_c, e1, e2, e3, zero_mul, Real.exp_zero, mul_one]

/-- Economy 1 with `K(0) = 1 ≠ k*X(0)L(0) = 2`. -/
noncomputable def krx_example1' : krx_Economy := { krx_example1 with K0 := 1 }

/-- Acemoglu, Proposition 20.4, MS p. 819 ("if"): false as printed for a given `K(0)`. Economy
`krx_example1'` satisfies (20.21), `g > 0`, `ρ − n > (1 − θ)Ση·g` and all assumptions on `f`, but
`K(0) ≠ k*X(0)L(0)`, and no CGP satisfying the maximum principle exists (every such CGP has
`k ≡ k* = 1`, `krx_cgp_necessary`). -/
theorem proposition_20_4_if_printed_false :
    ¬ ∀ E : krx_Economy, krx_Admissible E → StrictConcaveOn ℝ (Ici 0) E.f →
      (∀ k, 0 < k → DifferentiableAt ℝ E.f k) → (∀ k, 0 < k → 0 < deriv E.f k) → 0 ≤ E.f 0 →
      0 ≤ E.n → 0 < E.g → 0 < E.ρ - E.n - (1 - krx_ε E) * E.g →
      E.γA / E.BA = E.γS / E.BS → ∃ P, krx_CGP E P ∧ krx_MaxPrinciple E P := by
  intro H
  obtain ⟨hc, hd, -, hfp, h0, hder⟩ := krx_sqrt_facts
  have hE : krx_Admissible krx_example1' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [krx_example1', krx_example1, stoneGeary_elasticity]
  obtain ⟨P, hcgp, hmp⟩ := H krx_example1' hE hc hd hfp h0
    (by norm_num [krx_example1', krx_example1]) (by norm_num [krx_example1', krx_example1])
    (by norm_num [krx_example1', krx_example1, krx_ε, stoneGeary_elasticity])
    (by norm_num [krx_example1', krx_example1])
  obtain ⟨-, kbar, hkb, hks, hK, -⟩ := krx_cgp_necessary hE hc hd hfp h0
    (by norm_num [krx_example1', krx_example1]) hcgp hmp
  have hk1 : kbar = 1 := by
    simp only [krx_example1', krx_example1, krx_ε, stoneGeary_elasticity] at hks
    rw [hder kbar hkb] at hks
    have hsq : Real.sqrt kbar = 1 := by
      have := Real.sqrt_pos.mpr hkb
      field_simp at hks
      linarith
    have := Real.sq_sqrt hkb.le
    rw [hsq] at this
    linarith
  have h0' := hK 0 le_rfl
  rw [hcgp.1.init, hk1] at h0'
  norm_num [krx_X, krx_L, krx_example1', krx_example1] at h0'

end KRXCounterexamples

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Kongsamut–Rebelo–Xie: Proposition 20.2 and transitional dynamics (Exercises 20.3, 20.4, 20.6)

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 819–820, and Exercises 20.3,
20.4 (2) and 20.6 (MS pp. 844–845).

* `proposition_20_2`: in every equilibrium (`f` strictly concave, `θ ≠ 1`) the intratemporal
  conditions (20.19)–(20.20) hold at all dates with `p^A = B^M/B^A`, `p^S = B^M/B^S`; if the
  household's maximum-principle conditions hold, `ċ^M/c^M = (r − ρ)/ε` (`= (r − ρ)/θ` when
  `Ση = 1`, the hypothesis the book omits). `exercise_20_3` collects sufficiency, the Euler
  equation and (20.19)–(20.20) for the household problem.
* `exercise_20_6` (global stability under (20.21)): with Cass primitives for
  `f̂ = B^M f`, CRRA elasticity `ε`, `d = ρ − n − (1 − ε)g > 0`, `m = n + g`, Chapter 8's
  Proposition 8.7 gives the unique saddle path of normalised capital, converging monotonically to
  `k*`; whenever services demand and manufacturing employment stay positive along it, it is a
  competitive equilibrium satisfying the maximum principle.
* `exercise_20_4_2` (existence of an equilibrium path, (20.21) and `k(0) < k*`): positivity of
  services demand at `t = 0` suffices (manufacturing employment is then automatic).
* `exercise_20_6_instance`: non-vacuity (Cobb–Douglas `√k`, `k(0) = 1/2 < k* = 1`).

Not formalised here: existence of equilibrium when (20.21) fails (the detrended system then has
the non-autonomous term `Δ/X(t)`; stable manifolds of non-autonomous flows are deferred under
programme decision 6), and uniqueness of the equilibrium (needs necessity of the maximum
principle, decision 6).
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth
  RamseyCassKoopmans

section KRXDynamics

/-- Acemoglu, Proposition 20.2, MS p. 819 (corrected). In every equilibrium, with `f` strictly
concave on `[0, ∞)`, differentiable with `f' > 0` on `(0, ∞)` and `f(0) ≥ 0`: (20.19)–(20.20)
hold at every `t ≥ 0` (with `p^A = B^M/B^A`, `p^S = B^M/B^S`); and if the household's
maximum-principle conditions hold, then at every `t > 0` `ċ^M = c^M (r − ρ)/ε`,
`ε = 1 − (1 − θ)Ση`, which is the printed (20.18) `(r − ρ)/θ` when `Ση = 1`. -/
theorem proposition_20_2 {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    (∀ t, 0 ≤ t → P.pA t * (P.cA t - E.γA) / E.ηA = P.cM t / E.ηM ∧
      P.pS t * (P.cS t + E.γS) / E.ηS = P.cM t / E.ηM) ∧
    (krx_MaxPrinciple E P → ∀ t, 0 < t →
      HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / krx_ε E)) t ∧
        (E.ηA + E.ηM + E.ηS = 1 → HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / E.θ)) t)) := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  refine ⟨fun t ht => ?_, fun hmp t ht => ?_⟩
  · obtain ⟨-, -, -, e4, e5, -, -, f1, f2, f3⟩ := hF t ht
    rw [e4, e5, f1, f2, f3]
    exact ⟨equation_20_10 hA hM hS hpA, equation_20_11 hA hM hS hpS⟩
  · obtain ⟨μ, hμ, hμd, -⟩ := hmp
    have h1 := (equation_20_18 (ηA := E.ηA) (ηM := E.ηM) (ηS := E.ηS)
      (stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS) hE.ε_pos.ne'
      (fun s hs => (hF s hs).2.2.2.2.2.2.1) hμ hμd ht).2
    have h2 : HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / krx_ε E)) t := by
      rw [(hF t ht.le).2.2.2.2.2.2.2.2.1]
      exact krx_hasDerivAt_of_eqOn (fun s hs => (hF s hs).2.2.2.2.2.2.2.2.1) h1 ht
    refine ⟨h2, fun h1' => ?_⟩
    have : krx_ε E = E.θ := by simp only [krx_ε, stoneGeary_elasticity, h1']; ring
    rwa [this] at h2

/-- Acemoglu, Exercise 20.3, MS p. 844. For the household problem of §20.1 (`krx_HouseholdFeasible`,
`krx_objective`, `krx_HouseholdOptimal`; part (1)) with constant prices: (2) the reduced
Hamiltonian conditions with the transversality condition make the Stone–Geary plan optimal, and
give the Euler equation `Ż = Z (r − ρ)/ε` for `t > 0`; (3) the plan satisfies (20.19)–(20.20). -/
theorem exercise_20_3 {θ ρ n ηA ηM ηS γA γS pA pS a0 : ℝ} {r w a Z μ : ℝ → ℝ}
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
      (fun t => stoneGeary_demandS ηA ηM ηS γS pS (Z t)) ∧
    (∀ t, 0 < t → HasDerivAt Z (Z t * ((r t - ρ) / stoneGeary_elasticity θ ηA ηM ηS)) t) ∧
    (∀ t, pA * (stoneGeary_demandA ηA ηM ηS γA pA (Z t) - γA) / ηA =
        stoneGeary_demandM ηA ηM ηS (Z t) / ηM ∧
      pS * (stoneGeary_demandS ηA ηM ηS γS pS (Z t) + γS) / ηS =
        stoneGeary_demandM ηA ηM ηS (Z t) / ηM) :=
  ⟨krx_household_sufficiency hθ hA hM hS hpA hpS hε hr h0 hZ hZc ha hμ hμd htvc,
    fun _ ht => (equation_20_18 (ηA := ηA) (ηM := ηM) (ηS := ηS)
      (stoneGeary_scale_pos hA hM hS hpA hpS) hε.ne' hZ hμ hμd ht).1,
    fun _ => ⟨equation_20_10 hA hM hS hpA, equation_20_11 hA hM hS hpS⟩⟩

/-- Acemoglu, Exercise 20.6, MS p. 845 (global stability of the CGP), under (20.21). Let
`f̂ = B^M f` with CRRA elasticity `ε` satisfy Chapter 8's Cass primitives with
`d = ρ − n − (1 − ε)g` and `m = n + g`, and `k(0) = K(0)/(X(0)L(0)) > 0`. Then there are
normalised capital and consumption paths `k, z` with `k(0) = k(0)`, `k → k*` (the CGP ratio),
monotonically (`k ↑` if `k(0) < k*`, `k ↓` if `k(0) > k*`), and whenever services demand and
manufacturing employment are positive along them, the induced path is a competitive equilibrium
satisfying the household's maximum principle, with effective capital–labour ratio `k`. -/
theorem exercise_20_6 {E : krx_Economy} (hE : krx_Admissible E) (hΔ : krx_Δ E = 0)
    (P : CassPrimitives (fun k => E.BM * E.f k) (crraUtility (krx_ε E))
      (E.ρ - E.n - (1 - krx_ε E) * E.g) (E.n + E.g + 0))
    (hk0 : 0 < E.K0 / (E.X0 * E.L0)) :
    ∃ k c : ℝ → ℝ, k 0 = E.K0 / (E.X0 * E.L0) ∧ (∀ t, 0 ≤ t → 0 < k t) ∧
      (∀ t, 0 ≤ t → 0 < c t) ∧
      (∀ t, 0 ≤ t → HasDerivAt k (E.BM * E.f (k t) - (E.n + E.g) * k t - c t) t) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧
      (E.K0 / (E.X0 * E.L0) < cassSteady P → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (cassSteady P < E.K0 / (E.X0 * E.L0) → StrictAntiOn k (Ici 0)) ∧
      ((∀ t, 0 ≤ t →
          E.γS < E.ηS * (c t * krx_X E t) / ((E.ηA + E.ηM + E.ηS) * krx_pS E) ∧
          (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * c t < E.BM * E.f (k t)) →
        krx_Equilibrium E (krx_detrendedPath E k c) ∧
          krx_MaxPrinciple E (krx_detrendedPath E k c) ∧
          ∀ t, 0 ≤ t → (krx_detrendedPath E k c).K t / (krx_X E t * krx_L E t) = k t) := by
  have hε := hE.ε_pos
  have hε1 : krx_ε E ≠ 1 := by
    have h1 := hE.θ_ne_one
    have hs : 0 < E.ηA + E.ηM + E.ηS := by
      have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos; linarith
    simp only [krx_ε, stoneGeary_elasticity]
    intro h
    have : (1 - E.θ) * (E.ηA + E.ηM + E.ηS) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 (by linarith)
    · linarith
  obtain ⟨k, c, μ, h0, hsol, hkpos, -, htvc, hlim, -, hmono, hanti, -, -⟩ :=
    proposition_8_7 (θ := krx_ε E) (δ := 0) hε hε1 P hk0
  obtain ⟨hcpos, hcc, hkd, hμ, hμd⟩ := hsol
  have hderiv : deriv (fun k => E.BM * E.f k) = fun x => E.BM * deriv E.f x :=
    deriv_const_mul_field' _
  have hkd' : ∀ t, 0 ≤ t → HasDerivAt k (E.BM * E.f (k t) - (E.n + E.g) * k t - c t) t :=
    fun t ht => (hkd t ht).congr_deriv (by ring)
  refine ⟨k, c, h0, hkpos, hcpos, hkd', hlim, hmono, fun h => (hanti h).1, fun hcond => ?_⟩
  have hBM := hE.BM_pos
  have hfc : ContinuousOn (deriv E.f) (Ioi 0) := by
    have h1 := P.f_prime_cont
    rw [hderiv] at h1
    refine (h1.div_const E.BM).congr fun x _ => ?_
    field_simp
  have hfk : ∀ t, 0 ≤ t → 0 < E.f (k t) := fun t ht => by
    have hW := (krx_wage_strictMono P.f_conc P.f_diff).2 (k t) (hkpos t ht)
    have hfp := P.f_prime_pos (k t) (hkpos t ht)
    have hz : E.BM * E.f 0 = 0 := P.f_zero
    rw [hderiv] at hfp hW
    have : 0 < E.BM * E.f (k t) := by nlinarith [hkpos t ht]
    exact pos_of_mul_pos_right this hBM.le
  refine krx_equilibrium_of_detrended hE hfc hkpos hfk
    (fun t ht => (hkd' t ht).congr_deriv (by rw [hΔ, zero_div, sub_zero])) hcpos hcc
    (fun t ht => by
      rw [hμ t ht, (continuousHamiltonian_crra_derivs hε1 (hcpos t ht)).1.deriv])
    (fun t ht => (hμd t ht).congr_deriv (by rw [hderiv]; ring))
    ((htvc.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [hμ T hT]))) (by rw [h0]; field_simp [hE.X0_pos.ne', hE.L0_pos.ne'])
    (fun t ht => (hcond t ht).1) (fun t ht => by rw [hΔ, zero_div, add_zero]; exact (hcond t ht).2)

/-- Acemoglu, Exercise 20.4 (2), MS p. 845 (existence of an equilibrium path), in the case
(20.21) and `k(0) < k*`. With the hypotheses of `exercise_20_6` and `g ≥ 0`, along the saddle
path manufacturing employment is automatically positive, and services demand stays positive
if it is positive at `t = 0`; then an equilibrium (satisfying the maximum principle) exists. -/
theorem exercise_20_4_2 {E : krx_Economy} (hE : krx_Admissible E) (hΔ : krx_Δ E = 0)
    (hg : 0 ≤ E.g)
    (P : CassPrimitives (fun k => E.BM * E.f k) (crraUtility (krx_ε E))
      (E.ρ - E.n - (1 - krx_ε E) * E.g) (E.n + E.g + 0))
    (hk0 : 0 < E.K0 / (E.X0 * E.L0)) (hlow : E.K0 / (E.X0 * E.L0) < cassSteady P) :
    ∃ k c : ℝ → ℝ, k 0 = E.K0 / (E.X0 * E.L0) ∧ Tendsto k atTop (𝓝 (cassSteady P)) ∧
      StrictMonoOn k (Ici 0) ∧ (∀ t, 0 ≤ t → 0 < c t) ∧
      (E.γS < E.ηS * (c 0 * E.X0) / ((E.ηA + E.ηM + E.ηS) * krx_pS E) →
        krx_Equilibrium E (krx_detrendedPath E k c) ∧
          krx_MaxPrinciple E (krx_detrendedPath E k c) ∧
          ∀ t, 0 ≤ t → (krx_detrendedPath E k c).K t / (krx_X E t * krx_L E t) = k t) := by
  obtain ⟨k, c, h0, hkpos, hcpos, hkd, hlim, hmono, -, hcond⟩ := exercise_20_6 hE hΔ P hk0
  obtain ⟨hkm, hcm⟩ := hmono hlow
  refine ⟨k, c, h0, hlim, hkm, hcpos, fun hs0 => hcond fun t ht => ⟨?_, ?_⟩⟩
  · refine lt_of_lt_of_le hs0 ?_
    have hpS := krx_pS_pos hE
    have hs : 0 < E.ηA + E.ηM + E.ηS := by
      have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos; linarith
    have hc : c 0 ≤ c t := hcm.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hX : E.X0 ≤ krx_X E t := by
      unfold krx_X
      have : 1 ≤ Real.exp (E.g * t) := Real.one_le_exp (mul_nonneg hg ht)
      nlinarith [hE.X0_pos]
    have hp : c 0 * E.X0 ≤ c t * krx_X E t := mul_le_mul hc hX hE.X0_pos.le (hcpos t ht).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hE.ηS_pos.le)
      (by positivity)
  · -- `k̇ ≥ 0` along the increasing path, so `z ≤ f̂(k) − (n + g)k`
    have hd0 : 0 ≤ E.BM * E.f (k t) - (E.n + E.g) * k t - c t := by
      have h1 := ((hkd t ht).hasDerivWithinAt (s := Ici 0)).derivWithin
        (uniqueDiffOn_Ici 0 t (mem_Ici.mpr ht))
      rw [← h1]
      exact hkm.monotoneOn.derivWithin_nonneg
    have hm : 0 ≤ (E.n + E.g) * k t := by
      have := P.m_pos
      have := hkpos t ht
      have : 0 < E.n + E.g := by linarith
      positivity
    have hlt : (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) < 1 := by
      have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos
      rw [div_lt_one (by linarith)]; linarith
    have := hcpos t ht
    nlinarith

/-- Example economy 4 (for Exercise 20.6): homothetic case `γ^A = γ^S = 0`, `θ = 2`, `ρ = 1/4`,
`n = 0`, `g = 1/8`, `η^j = 1/3`, `B^j = 1`, `L(0) = X(0) = 1`, `K(0) = 1/2`, `f(k) = k^{1/2}`. -/
noncomputable def krx_example4 : krx_Economy where
  θ := 2
  ρ := 1 / 4
  n := 0
  g := 1 / 8
  ηA := 1 / 3
  ηM := 1 / 3
  ηS := 1 / 3
  γA := 0
  γS := 0
  BA := 1
  BM := 1
  BS := 1
  L0 := 1
  X0 := 1
  K0 := 1 / 2
  f := fun k => k ^ (1 / 2 : ℝ)

/-- Non-vacuity of Exercises 20.4 (2) and 20.6: in economy 4 (`k(0) = 1/2 < k* = 1`) an
equilibrium satisfying the maximum principle exists and its effective capital–labour ratio
rises monotonically to `k* = 1`. -/
theorem exercise_20_6_instance :
    ∃ k c : ℝ → ℝ, Tendsto k atTop (𝓝 1) ∧ StrictMonoOn k (Ici 0) ∧
      krx_Equilibrium krx_example4 (krx_detrendedPath krx_example4 k c) ∧
      krx_MaxPrinciple krx_example4 (krx_detrendedPath krx_example4 k c) := by
  have hE : krx_Admissible krx_example4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [krx_example4, stoneGeary_elasticity]
  have hε : krx_ε krx_example4 = 2 := by
    norm_num [krx_ε, krx_example4, stoneGeary_elasticity]
  have hfun : (fun k => krx_example4.BM * krx_example4.f k) = fun k : ℝ => k ^ (1 / 2 : ℝ) := by
    funext k; simp [krx_example4]
  have hP : CassPrimitives (fun k => krx_example4.BM * krx_example4.f k)
      (crraUtility (krx_ε krx_example4))
      (krx_example4.ρ - krx_example4.n - (1 - krx_ε krx_example4) * krx_example4.g)
      (krx_example4.n + krx_example4.g + 0) := by
    rw [hfun, hε]
    exact AKMM.ContinuousTime.ramseySaddle_primitives (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [krx_example4]) (by norm_num [krx_example4])
  have hks : cassSteady hP = 1 := by
    refine cassSteady_eq hP one_pos ?_
    rw [hfun, hε]
    have := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := 1 / 2) (Or.inl one_ne_zero)
    rw [this.deriv]
    norm_num [krx_example4]
  obtain ⟨k, c, -, hlim, hmono, hcpos, hcond⟩ := exercise_20_4_2 hE
    (by norm_num [krx_Δ, krx_example4]) (by norm_num [krx_example4]) hP
    (by norm_num [krx_example4]) (by rw [hks]; norm_num [krx_example4])
  rw [hks] at hlim
  have := hcond (by
    have := hcpos 0 le_rfl
    simp only [krx_example4, krx_pS]
    positivity)
  exact ⟨k, c, hlim, hmono, this.1, this.2.1⟩

end KRXDynamics

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Kongsamut–Rebelo–Xie: Exercises 20.7, 20.8 and 20.10 (Acemoglu §20.6)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 20.7, 20.8 and 20.10,
MS pp. 845–846.

**Exercise 20.7** (Cobb–Douglas sectors `Y^j = (K^j)^{α_j}(B^j L^j)^{1−α_j}`).
* (1) `krx_cobbDouglas_marginal`: marginal products `αY/K`, `(1 − α)Y/L`; `exercise_20_7_1`:
  profit maximisation gives `K^j/L^j = α_j w/((1 − α_j) r)` (capital–labour ratios now differ
  across sectors) and the unit-cost price `p^j = (r/α_j)^{α_j}(w/((1 − α_j)B^j))^{1−α_j}`.
* (2) `exercise_20_7_2`: with `γ^A > 0`, (20.19) cannot hold at all dates when consumption of
  agriculture and manufactures grows at a common nonzero rate and the relative price of
  agriculture at any constant rate.

**Exercise 20.8** (two goods, land `Z`, no capital; `krxLand_Equilibrium`).
* (1) `exercise_20_8_1`: in equilibrium the agricultural employment share `s = L^A/L` solves
  `φ(s) = κ X^{−ζ}`, `φ(s) = (η^A + η^M/ζ)s^ζ − η^A s^{ζ−1}`, and land rent is
  `R = ((1 − ζ)/ζ) X L^A/Z`; conversely every solution is an equilibrium
  (`exercise_20_8_1_exists`); `exercise_20_8_1_unique`: when agriculture with all labour exceeds
  subsistence (`κX^{−ζ} < η^M/ζ`) the equation has exactly one solution in `(0, 1)`.
* (2) `exercise_20_8_2`: the share of manufacturing employment `1 − s` is strictly increasing in
  `X` (hence over time when `X` grows).
* (3) `exercise_20_8_3`: land rents are strictly increasing in `X`.

**Exercise 20.10** (final good `Y = (Y^A − γ^A)^{η^A}(Y^M)^{η^M}(Y^S + γ^S)^{η^S}`).
* (1) `exercise_20_10_1`: the final-good producer's cost-minimising input mix is the
  Stone–Geary system (20.10)–(20.11) with `Y^j` in place of `c^j`.
* (2) `exercise_20_10_aggregate`: with identical sectoral technologies the maximal final output
  is `κ(B^M X L f(k) − Δ)^{Ση}`, `Δ = B^M(γ^A/B^A − γ^S/B^S)`; under (20.21) and `Ση = 1` it is
  `κB^M X L f(k)`, a constant-returns aggregate technology (`exercise_20_10_2_crs`), so the
  economy with investment out of the final good is the canonical model of Chapter 8; the
  printed claim that it has no CGP is false when (20.21) holds (see the notes).
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology

section KRXExercises

/-- Acemoglu, Exercise 20.7 (1), MS p. 845: for `Y = K^α (B L)^{1−α}` (`K, B, L > 0`), the
marginal products are `∂Y/∂K = αY/K` and `∂Y/∂L = (1 − α)Y/L`. -/
theorem krx_cobbDouglas_marginal {α B K L : ℝ} (hB : 0 < B) (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun K' => K' ^ α * (B * L) ^ (1 - α)) (α * (K ^ α * (B * L) ^ (1 - α)) / K) K ∧
      HasDerivAt (fun L' => K ^ α * (B * L') ^ (1 - α))
        ((1 - α) * (K ^ α * (B * L) ^ (1 - α)) / L) L := by
  refine ⟨?_, ?_⟩
  · have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).mul_const ((B * L) ^ (1 - α))
    convert h using 1
    rw [Real.rpow_sub_one hK.ne']
    field_simp
  · have h1 : HasDerivAt (fun L' => B * L') B L := by
      simpa using (hasDerivAt_id' L).const_mul B
    have h := (h1.rpow_const (p := 1 - α) (Or.inl (mul_pos hB hL).ne')).const_mul (K ^ α)
    convert h using 1
    rw [Real.rpow_sub_one (mul_pos hB hL).ne']
    field_simp

/-- Acemoglu, Exercise 20.7 (1), MS p. 845 (the analogue of Proposition 20.1): if the factor
prices equal the value marginal products of a Cobb–Douglas sector,
`r = p α Y/K`, `w = p (1 − α) Y/L`, then `K/L = α w/((1 − α) r)` and the price equals unit cost,
`p = (r/α)^α (w/((1 − α)B))^{1−α}`. -/
theorem exercise_20_7_1 {α B K L p r w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hK : 0 < K) (hL : 0 < L) (hp : 0 < p)
    (hr : r = p * (α * (K ^ α * (B * L) ^ (1 - α)) / K))
    (hw : w = p * ((1 - α) * (K ^ α * (B * L) ^ (1 - α)) / L)) :
    K / L = α * w / ((1 - α) * r) ∧
      p = (r / α) ^ α * (w / ((1 - α) * B)) ^ (1 - α) := by
  set Y := K ^ α * (B * L) ^ (1 - α) with hY
  have hY0 : 0 < Y := by positivity
  have h1α : 0 < 1 - α := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  refine ⟨?_, ?_⟩
  · rw [hr, hw]
    field_simp
  · have e1 : r / α = p * Y / K := by rw [hr]; field_simp
    have e2 : w / ((1 - α) * B) = p * Y / (B * L) := by rw [hw]; field_simp
    rw [e1, e2, Real.div_rpow (by positivity) hK.le, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hp.le hY0.le, Real.mul_rpow hp.le hY0.le]
    have hsum : p ^ α * p ^ (1 - α) = p := by
      rw [← Real.rpow_add hp]; simp
    have hsumY : Y ^ α * Y ^ (1 - α) = Y := by
      rw [← Real.rpow_add hY0]; simp
    have e : p ^ α * Y ^ α / K ^ α * (p ^ (1 - α) * Y ^ (1 - α) / (B * L) ^ (1 - α)) =
        (p ^ α * p ^ (1 - α)) * (Y ^ α * Y ^ (1 - α)) / (K ^ α * (B * L) ^ (1 - α)) := by ring
    rw [e, hsum, hsumY, ← hY]
    field_simp

/-- Acemoglu, Exercise 20.7 (2), MS p. 845, the algebraic core: with `γ^A > 0`, positive initial
consumption and price, (20.19) `p^A(c^A − γ^A)/η^A = c^M/η^M` cannot hold for all `t > 0` when
`c^A` and `c^M` grow at a common rate `g_b ≠ 0` and `p^A` at a constant rate `π`. -/
theorem exercise_20_7_2 {ηA ηM γA pA0 cA0 cM0 π gb : ℝ} (hA : 0 < ηA) (hM : 0 < ηM)
    (hγ : 0 < γA) (hp : 0 < pA0) (hc : 0 < cA0) (hgb : gb ≠ 0) :
    ¬ ∀ t, 0 < t → pA0 * Real.exp (π * t) * (cA0 * Real.exp (gb * t) - γA) / ηA =
      cM0 * Real.exp (gb * t) / ηM := by
  intro h
  have key : ∀ t, 0 < t → (pA0 * cA0 * ηM) * Real.exp ((π + gb) * t) +
      (-(pA0 * γA * ηM)) * Real.exp (π * t) + (-(ηA * cM0)) * Real.exp (gb * t) = 0 :=
    fun t ht => by
      have e := h t ht
      rw [div_eq_div_iff hA.ne' hM.ne'] at e
      rw [show (π + gb) * t = π * t + gb * t by ring, Real.exp_add]
      linear_combination e
  by_cases hπ : π = 0
  · -- `π = 0`: `(p c ηM − ηA c^M) e^{g_b t} − p γ ηM = 0`
    have k2 : ∀ t, 0 < t → (pA0 * cA0 * ηM - ηA * cM0) * Real.exp (gb * t) +
        (-(pA0 * γA * ηM)) = 0 := fun t ht => by
      have := key t ht
      rw [hπ, zero_add, zero_mul, Real.exp_zero, mul_one] at this
      linarith
    obtain ⟨-, h2⟩ := krx_two_exp hgb k2
    have : 0 < pA0 * γA * ηM := by positivity
    linarith
  · by_cases hπg : π = gb
    · -- `π = g_b`: divide by `e^{g_b t}`: `p c ηM e^{g_b t} − (p γ ηM + ηA c^M) = 0`
      have k2 : ∀ t, 0 < t → (pA0 * cA0 * ηM) * Real.exp (gb * t) +
          (-(pA0 * γA * ηM) - ηA * cM0) = 0 := fun t ht => by
        have e := key t ht
        rw [hπg, show (gb + gb) * t = gb * t + gb * t by ring, Real.exp_add] at e
        have hpos := Real.exp_pos (gb * t)
        have : Real.exp (gb * t) * ((pA0 * cA0 * ηM) * Real.exp (gb * t) +
            (-(pA0 * γA * ηM) - ηA * cM0)) = 0 := by linear_combination e
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd h1 hpos.ne'
        · exact h1
      obtain ⟨h1, -⟩ := krx_two_exp hgb k2
      have : 0 < pA0 * cA0 * ηM := by positivity
      linarith
    · -- three distinct rates `π + g_b, π, g_b`; divide by `e^{g_b t}`
      have k3 : ∀ t, 0 < t → (pA0 * cA0 * ηM) * Real.exp (π * t) +
          (-(pA0 * γA * ηM)) * Real.exp ((π - gb) * t) + (-(ηA * cM0)) = 0 := fun t ht => by
        have e := key t ht
        have hpos := Real.exp_pos (gb * t)
        rw [show (π + gb) * t = π * t + gb * t by ring, Real.exp_add,
          show π * t = (π - gb) * t + gb * t by ring, Real.exp_add] at e
        have : Real.exp (gb * t) * ((pA0 * cA0 * ηM) * Real.exp ((π - gb) * t + gb * t) +
            (-(pA0 * γA * ηM)) * Real.exp ((π - gb) * t) + (-(ηA * cM0))) = 0 := by
          rw [Real.exp_add]; linear_combination e
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd h1 hpos.ne'
        · rw [show (π - gb) * t + gb * t = π * t by ring] at h1
          exact h1
      obtain ⟨h1, -, -⟩ := krx_three_exp hπ (sub_ne_zero.mpr hπg)
        (fun h' => hgb (by linarith)) k3
      have : 0 < pA0 * cA0 * ηM := by positivity
      linarith

/-- Acemoglu, Exercise 20.8, MS p. 845: a competitive equilibrium at a date with technology
`X`, labour `L` and land `Z` (no capital, manufactures the numeraire): labour-market clearing,
both sectors active, wages equal to marginal products (`Y^A = (XL^A)^ζ Z^{1−ζ}`, `Y^M = XL^M`),
land rent equal to the marginal product of land, goods-market clearing, and the household's
Stone–Geary first-order condition `p^A(c^A − γ^A)/η^A = c^M/η^M` with `c^A > γ^A`. -/
structure krxLand_Equilibrium (ζ ηA ηM γA L X Zl : ℝ) (LA LM pA w R cA cM : ℝ) : Prop where
  labour : LA + LM = L
  LA_pos : 0 < LA
  LM_pos : 0 < LM
  wM : w = X
  wA : w = pA * (ζ * X ^ ζ * LA ^ (ζ - 1) * Zl ^ (1 - ζ))
  rent : R = pA * ((1 - ζ) * (X * LA) ^ ζ * Zl ^ (-ζ))
  agri : cA * L = (X * LA) ^ ζ * Zl ^ (1 - ζ)
  manuf : cM * L = X * LM
  subsist : γA < cA
  foc : pA * (cA - γA) / ηA = cM / ηM

/-- The function `φ(s) = (η^A + η^M/ζ)s^ζ − η^A s^{ζ−1}` whose level set gives the agricultural
employment share. -/
noncomputable def krxLand_phi (ζ ηA ηM s : ℝ) : ℝ :=
  (ηA + ηM / ζ) * s ^ ζ - ηA * s ^ (ζ - 1)

/-- The constant `κ = η^M γ^A L^{1−ζ}/(ζ Z^{1−ζ})`. -/
noncomputable def krxLand_kappa (ζ ηM γA L Zl : ℝ) : ℝ :=
  ηM * γA * L ^ (1 - ζ) / (ζ * Zl ^ (1 - ζ))

/-- Acemoglu, Exercise 20.8 (1), MS p. 845: in equilibrium the agricultural employment share
`s = L^A/L` solves `φ(s) = κ X^{−ζ}`, manufacturing employment is `L^M = (1 − s)L`, and land rent
is `R = ((1 − ζ)/ζ) X L^A/Z`. -/
theorem exercise_20_8_1 {ζ ηA ηM γA L X Zl LA LM pA w R cA cM : ℝ} (hζ0 : 0 < ζ)
    (hA : 0 < ηA) (hM : 0 < ηM) (hL : 0 < L) (hX : 0 < X) (hZ : 0 < Zl)
    (h : krxLand_Equilibrium ζ ηA ηM γA L X Zl LA LM pA w R cA cM) :
    krxLand_phi ζ ηA ηM (LA / L) = krxLand_kappa ζ ηM γA L Zl * X ^ (-ζ) ∧
      LM = (1 - LA / L) * L ∧ R = (1 - ζ) / ζ * X * LA / Zl := by
  have hLA := h.LA_pos
  have hXz : 0 < X ^ ζ := Real.rpow_pos_of_pos hX ζ
  have hLAz : 0 < LA ^ ζ := Real.rpow_pos_of_pos hLA ζ
  have hZz : 0 < Zl ^ (1 - ζ) := Real.rpow_pos_of_pos hZ _
  have hLA1 : LA ^ (ζ - 1) = LA ^ ζ / LA := Real.rpow_sub_one hLA.ne' ζ
  -- the price of agriculture
  have hpA : pA = X * LA / (ζ * X ^ ζ * LA ^ ζ * Zl ^ (1 - ζ)) := by
    have e := h.wA
    rw [h.wM, hLA1] at e
    rw [eq_div_iff (by positivity)]
    field_simp at e
    linarith
  have hYA : (X * LA) ^ ζ = X ^ ζ * LA ^ ζ := Real.mul_rpow hX.le hLA.le
  -- `p^A c^A L = X L^A/ζ`
  have hcA : cA = X ^ ζ * LA ^ ζ * Zl ^ (1 - ζ) / L := by
    rw [eq_div_iff hL.ne', h.agri, hYA]
  have hcM : cM = X * LM / L := by rw [eq_div_iff hL.ne', h.manuf]
  have hfoc := h.foc
  rw [div_eq_div_iff hA.ne' hM.ne', hpA, hcA, hcM] at hfoc
  have hLM : LM = L - LA := by linarith [h.labour]
  rw [hLM] at hfoc
  -- convert to the share
  have hs : 0 < LA / L := div_pos hLA hL
  have hsz : (LA / L) ^ ζ = LA ^ ζ / L ^ ζ := Real.div_rpow hLA.le hL.le ζ
  have hs1 : (LA / L) ^ (ζ - 1) = (LA / L) ^ ζ / (LA / L) := Real.rpow_sub_one hs.ne' ζ
  have hLz : 0 < L ^ ζ := Real.rpow_pos_of_pos hL ζ
  have hL1 : L ^ (1 - ζ) = L / L ^ ζ := by
    rw [Real.rpow_sub hL, Real.rpow_one]
  have hZ1 : Zl ^ (-ζ) = Zl ^ (1 - ζ) / Zl := by
    rw [show -ζ = (1 - ζ) - 1 by ring, Real.rpow_sub_one hZ.ne']
  have hXn : X ^ (-ζ) = 1 / X ^ ζ := by rw [Real.rpow_neg hX.le, one_div]
  refine ⟨?_, by rw [hLM]; field_simp, ?_⟩
  · unfold krxLand_phi krxLand_kappa
    rw [hs1, hsz, hL1, hXn]
    field_simp
    field_simp at hfoc
    linear_combination hfoc
  · rw [h.rent, hpA, hYA, hZ1]
    field_simp

/-- Acemoglu, Exercise 20.8 (1), MS p. 845, converse: every agricultural employment level
`L^A ∈ (0, L)` whose share solves `φ(L^A/L) = κX^{−ζ}` is supported by a competitive
equilibrium (wage `X`, the price, rent and consumptions given by the marginal-product and
market-clearing conditions). -/
theorem exercise_20_8_1_exists {ζ ηA ηM γA L X Zl LA : ℝ} (hζ0 : 0 < ζ) (hA : 0 < ηA)
    (hM : 0 < ηM) (hL : 0 < L) (hX : 0 < X) (hZ : 0 < Zl) (hLA : 0 < LA) (hLAL : LA < L)
    (hφ : krxLand_phi ζ ηA ηM (LA / L) = krxLand_kappa ζ ηM γA L Zl * X ^ (-ζ)) :
    ∃ pA R cA cM, krxLand_Equilibrium ζ ηA ηM γA L X Zl LA (L - LA) pA X R cA cM := by
  have hXz : 0 < X ^ ζ := Real.rpow_pos_of_pos hX ζ
  have hLAz : 0 < LA ^ ζ := Real.rpow_pos_of_pos hLA ζ
  have hZz : 0 < Zl ^ (1 - ζ) := Real.rpow_pos_of_pos hZ _
  have hLA1 : LA ^ (ζ - 1) = LA ^ ζ / LA := Real.rpow_sub_one hLA.ne' ζ
  set pA := X * LA / (ζ * X ^ ζ * LA ^ ζ * Zl ^ (1 - ζ)) with hpA
  have hpA0 : 0 < pA := by positivity
  set cA := (X * LA) ^ ζ * Zl ^ (1 - ζ) / L with hcA
  set cM := X * (L - LA) / L with hcM
  have hYA : (X * LA) ^ ζ = X ^ ζ * LA ^ ζ := Real.mul_rpow hX.le hLA.le
  -- the first-order condition, cross-multiplied, from the share equation
  have hs : 0 < LA / L := div_pos hLA hL
  have hsz : (LA / L) ^ ζ = LA ^ ζ / L ^ ζ := Real.div_rpow hLA.le hL.le ζ
  have hs1 : (LA / L) ^ (ζ - 1) = (LA / L) ^ ζ / (LA / L) := Real.rpow_sub_one hs.ne' ζ
  have hLz : 0 < L ^ ζ := Real.rpow_pos_of_pos hL ζ
  have hL1 : L ^ (1 - ζ) = L / L ^ ζ := by rw [Real.rpow_sub hL, Real.rpow_one]
  have hXn : X ^ (-ζ) = 1 / X ^ ζ := by rw [Real.rpow_neg hX.le, one_div]
  have hfoc : LA * (X ^ ζ * LA ^ ζ * Zl ^ (1 - ζ) - L * γA) * ηM =
      ζ * X ^ ζ * LA ^ ζ * Zl ^ (1 - ζ) * (L - LA) * ηA := by
    unfold krxLand_phi krxLand_kappa at hφ
    rw [hs1, hsz, hL1, hXn] at hφ
    field_simp at hφ
    linear_combination hφ
  have hfoc' : pA * (cA - γA) / ηA = cM / ηM := by
    rw [div_eq_div_iff hA.ne' hM.ne', hpA, hcA, hcM, hYA]
    field_simp
    linear_combination hfoc
  have hcM0 : 0 < cM := by
    have : 0 < L - LA := by linarith
    positivity
  refine ⟨pA, pA * ((1 - ζ) * (X * LA) ^ ζ * Zl ^ (-ζ)), cA, cM, by ring, hLA,
    by linarith, rfl, ?_, rfl, ?_, ?_, ?_, hfoc'⟩
  · rw [hpA, hLA1]; field_simp
  · rw [hcA]; field_simp
  · rw [hcM]; field_simp
  · have h1 : 0 < cM / ηM := div_pos hcM0 hM
    rw [← hfoc'] at h1
    have h2 : 0 < pA * (cA - γA) := by
      have := mul_pos h1 hA
      rwa [div_mul_cancel₀ _ hA.ne'] at this
    have := pos_of_mul_pos_right h2 hpA0.le
    linarith

/-- `φ` is strictly increasing on `(0, ∞)` for `0 < ζ < 1`. -/
theorem krxLand_phi_strictMono {ζ ηA ηM : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < ηA)
    (hM : 0 < ηM) : StrictMonoOn (krxLand_phi ζ ηA ηM) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  unfold krxLand_phi
  have h1 : x ^ ζ < y ^ ζ := Real.rpow_lt_rpow hx.le hxy hζ0
  have h2 : y ^ (ζ - 1) < x ^ (ζ - 1) := Real.rpow_lt_rpow_of_neg hx hxy (by linarith)
  have ha : 0 < ηA + ηM / ζ := by positivity
  nlinarith

/-- Acemoglu, Exercise 20.8 (1), MS p. 845: if `0 < κX^{−ζ} < η^M/ζ` (agriculture with all the
labour would produce more than subsistence), the share equation `φ(s) = κX^{−ζ}` has exactly
one solution `s ∈ (0, 1)`. -/
theorem exercise_20_8_1_unique {ζ ηA ηM C : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < ηA)
    (hM : 0 < ηM) (hC0 : 0 < C) (hC1 : C < ηM / ζ) :
    ∃! s, s ∈ Ioo (0 : ℝ) 1 ∧ krxLand_phi ζ ηA ηM s = C := by
  set a := ηA + ηM / ζ with ha
  have ha0 : 0 < a := by positivity
  set s0 := ηA / a with hs0
  have hs00 : 0 < s0 := div_pos hA ha0
  have hs01 : s0 < 1 := by
    rw [div_lt_one ha0]; have : 0 < ηM / ζ := by positivity
    linarith
  have hphi0 : krxLand_phi ζ ηA ηM s0 = 0 := by
    unfold krxLand_phi
    rw [Real.rpow_sub_one hs00.ne', ← ha]
    field_simp
    simp only [hs0]
    field_simp
    ring
  have hphi1 : krxLand_phi ζ ηA ηM 1 = ηM / ζ := by
    unfold krxLand_phi; simp only [Real.one_rpow]; ring
  have hcont : ContinuousOn (krxLand_phi ζ ηA ηM) (Icc s0 1) := by
    unfold krxLand_phi
    refine (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl ?_)).sub
      (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl ?_)) <;>
      exact (lt_of_lt_of_le hs00 hx.1).ne'
  obtain ⟨s, hs, hsC⟩ := intermediate_value_Icc hs01.le hcont
    (show C ∈ Icc (krxLand_phi ζ ηA ηM s0) (krxLand_phi ζ ηA ηM 1) by
      rw [hphi0, hphi1]; exact ⟨hC0.le, hC1.le⟩)
  have hs1 : s < 1 := by
    rcases hs.2.lt_or_eq with h1 | h1
    · exact h1
    · rw [h1, hphi1] at hsC; linarith
  have hmono := krxLand_phi_strictMono hζ0 hζ1 hA hM
  refine ⟨s, ⟨⟨lt_of_lt_of_le hs00 hs.1, hs1⟩, hsC⟩, fun s' ⟨hs', hs'C⟩ => ?_⟩
  exact hmono.injOn hs'.1 (lt_of_lt_of_le hs00 hs.1) (hs'C.trans hsC.symm)

/-- Acemoglu, Exercise 20.8 (2), MS p. 845: the agricultural share solving `φ(s) = κX^{−ζ}` is
strictly decreasing in `X`, so the manufacturing employment share `1 − s` is strictly increasing
in `X` (and over time when `X` grows). -/
theorem exercise_20_8_2 {ζ ηA ηM κ X1 X2 s1 s2 : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < ηA)
    (hM : 0 < ηM) (hκ : 0 < κ) (hX1 : 0 < X1) (hX12 : X1 < X2) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (h1 : krxLand_phi ζ ηA ηM s1 = κ * X1 ^ (-ζ)) (h2 : krxLand_phi ζ ηA ηM s2 = κ * X2 ^ (-ζ)) :
    s2 < s1 ∧ 1 - s1 < 1 - s2 := by
  have hX : X2 ^ (-ζ) < X1 ^ (-ζ) := Real.rpow_lt_rpow_of_neg hX1 hX12 (by linarith)
  have hlt : krxLand_phi ζ ηA ηM s2 < krxLand_phi ζ ηA ηM s1 := by
    rw [h1, h2]; exact mul_lt_mul_of_pos_left hX hκ
  have : s2 < s1 := by
    by_contra hc
    have hc' := not_lt.mp hc
    have := (krxLand_phi_strictMono hζ0 hζ1 hA hM).monotoneOn hs1 hs2 hc'
    linarith
  exact ⟨this, by linarith⟩

/-- Acemoglu, Exercise 20.8 (3), MS p. 845: land rents `R = ((1 − ζ)/ζ) X s L/Z` are strictly
increasing in `X`: `X s(X)` rises although `s(X)` falls (from `a − η^A/s = κ(Xs)^{−ζ}`). -/
theorem exercise_20_8_3 {ζ ηA ηM κ X1 X2 s1 s2 L Zl : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hA : 0 < ηA) (hM : 0 < ηM) (hκ : 0 < κ) (hX1 : 0 < X1) (hX12 : X1 < X2) (hs1 : 0 < s1)
    (hs2 : 0 < s2) (hL : 0 < L) (hZ : 0 < Zl)
    (h1 : krxLand_phi ζ ηA ηM s1 = κ * X1 ^ (-ζ)) (h2 : krxLand_phi ζ ηA ηM s2 = κ * X2 ^ (-ζ)) :
    (1 - ζ) / ζ * X1 * (s1 * L) / Zl < (1 - ζ) / ζ * X2 * (s2 * L) / Zl := by
  have hX2 : 0 < X2 := hX1.trans hX12
  obtain ⟨hs, -⟩ := exercise_20_8_2 hζ0 hζ1 hA hM hκ hX1 hX12 hs1 hs2 h1 h2
  -- `a − η^A/s = κ (X s)^{−ζ}`
  have key : ∀ X s : ℝ, 0 < X → 0 < s → krxLand_phi ζ ηA ηM s = κ * X ^ (-ζ) →
      (ηA + ηM / ζ) - ηA / s = κ * (X * s) ^ (-ζ) := fun X s hX hs h => by
    unfold krxLand_phi at h
    have hsz : 0 < s ^ ζ := Real.rpow_pos_of_pos hs ζ
    rw [Real.rpow_sub_one hs.ne', Real.rpow_neg hX.le] at h
    rw [Real.mul_rpow hX.le hs.le, Real.rpow_neg hX.le, Real.rpow_neg hs.le]
    have hXz : 0 < X ^ ζ := Real.rpow_pos_of_pos hX ζ
    field_simp at h ⊢
    linear_combination h
  have k1 := key X1 s1 hX1 hs1 h1
  have k2 := key X2 s2 hX2 hs2 h2
  have hdiv : ηA / s1 < ηA / s2 := div_lt_div_of_pos_left hA hs2 hs
  have hlt : κ * (X2 * s2) ^ (-ζ) < κ * (X1 * s1) ^ (-ζ) := by linarith
  have hlt' : (X2 * s2) ^ (-ζ) < (X1 * s1) ^ (-ζ) := lt_of_mul_lt_mul_left hlt hκ.le
  have hprod : X1 * s1 < X2 * s2 := by
    by_contra hc
    have hc' := not_lt.mp hc
    have : (X1 * s1) ^ (-ζ) ≤ (X2 * s2) ^ (-ζ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hX2 hs2) hc' (by linarith)
    linarith
  have hc : 0 < (1 - ζ) / ζ * L / Zl := by
    have : 0 < 1 - ζ := by linarith
    positivity
  have e : ∀ X s : ℝ, (1 - ζ) / ζ * X * (s * L) / Zl = (1 - ζ) / ζ * L / Zl * (X * s) :=
    fun X s => by ring
  rw [e, e]
  exact mul_lt_mul_of_pos_left hprod hc

/-- Acemoglu, Exercise 20.10 (1), MS p. 846: the final-good producer combining intermediates
`Y^A, Y^M, Y^S` at prices `p^A, 1, p^S` obtains the most final output from a given outlay with
the Stone–Geary input mix, which satisfies (20.10)–(20.11) with `Y^j` in place of `c^j`. -/
theorem exercise_20_10_1 {ηA ηM ηS γA γS pA pS YA YM YS Z : ℝ} (hA : 0 < ηA) (hM : 0 < ηM)
    (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS) (hYA : γA < YA) (hYM : 0 < YM)
    (hYS : 0 < YS + γS) (hZ : stoneGeary_supernumerary γA γS pA pS YA YM YS ≤ Z) :
    stoneGeary_aggregator ηA ηM ηS γA γS YA YM YS ≤
        stoneGeary_aggregator ηA ηM ηS γA γS (stoneGeary_demandA ηA ηM ηS γA pA Z)
          (stoneGeary_demandM ηA ηM ηS Z) (stoneGeary_demandS ηA ηM ηS γS pS Z) ∧
      pA * (stoneGeary_demandA ηA ηM ηS γA pA Z - γA) / ηA =
        stoneGeary_demandM ηA ηM ηS Z / ηM ∧
      pS * (stoneGeary_demandS ηA ηM ηS γS pS Z + γS) / ηS =
        stoneGeary_demandM ηA ηM ηS Z / ηM :=
  ⟨stoneGeary_aggregator_le hA hM hS hpA hpS hYA hYM hYS hZ, equation_20_10 hA hM hS hpA,
    equation_20_11 hA hM hS hpS⟩

/-- Acemoglu, Exercise 20.10 (2), MS p. 846, the aggregate technology. With identical sectoral
technologies at a common effective capital–labour ratio `k` (`Y^j = B^j X L^j f(k)`,
`L^A + L^M + L^S = L`, `f(k) > 0`), final output satisfies
`Y ≤ κ (B^M X L f(k) − Δ)^{Ση}` (prices `B^M/B^A`, `B^M/B^S`, `Δ = B^M(γ^A/B^A − γ^S/B^S)`), with
equality at the Stone–Geary allocation. -/
theorem exercise_20_10_aggregate {ηA ηM ηS γA γS BA BM BS X f LA LM LS : ℝ} (hA : 0 < ηA)
    (hM : 0 < ηM) (hS : 0 < ηS) (hBA : 0 < BA) (hBM : 0 < BM) (hBS : 0 < BS)
    (hYA : γA < BA * X * LA * f) (hYM : 0 < BM * X * LM * f) (hYS : 0 < BS * X * LS * f + γS) :
    stoneGeary_aggregator ηA ηM ηS γA γS (BA * X * LA * f) (BM * X * LM * f)
        (BS * X * LS * f) ≤
      stoneGeary_kappa ηA ηM ηS (BM / BA) (BM / BS) *
        (BM * X * (LA + LM + LS) * f - (BM / BA * γA - BM / BS * γS)) ^ (ηA + ηM + ηS) := by
  have hpA : 0 < BM / BA := div_pos hBM hBA
  have hpS : 0 < BM / BS := div_pos hBM hBS
  have hsup : stoneGeary_supernumerary γA γS (BM / BA) (BM / BS) (BA * X * LA * f)
      (BM * X * LM * f) (BS * X * LS * f) =
      BM * X * (LA + LM + LS) * f - (BM / BA * γA - BM / BS * γS) := by
    unfold stoneGeary_supernumerary
    field_simp
    ring
  have hZ : 0 < BM * X * (LA + LM + LS) * f - (BM / BA * γA - BM / BS * γS) := by
    rw [← hsup]
    unfold stoneGeary_supernumerary
    have := mul_pos hpA (sub_pos.mpr hYA)
    have := mul_pos hpS hYS
    linarith
  have h := stoneGeary_aggregator_le hA hM hS hpA hpS hYA hYM hYS hsup.le
  rwa [stoneGeary_aggregator_demand hA hM hS hpA hpS hZ] at h

/-- Acemoglu, Exercise 20.10 (2), MS p. 846: under (20.21) (`Δ = 0`) and `Ση = 1` the maximal
final output `κ(B^M X L f(k) − Δ)^{Ση}` is `κ B^M X L f(k) = κ B^M F(K, XL)`, homogeneous of
degree one in `(K, XL)`: the economy with investment out of the final good is the canonical
neoclassical growth model. -/
theorem exercise_20_10_2_crs {ηA ηM ηS γA γS BA BM BS N fk κ : ℝ}
    (h21 : γA / BA = γS / BS) (hη : ηA + ηM + ηS = 1) :
    κ * (BM * N * fk - (BM / BA * γA - BM / BS * γS)) ^ (ηA + ηM + ηS) = κ * BM * N * fk := by
  have : BM / BA * γA - BM / BS * γS = 0 := by
    rw [show BM / BA * γA = BM * (γA / BA) by ring, show BM / BS * γS = BM * (γS / BS) by ring,
      h21, sub_self]
  rw [this, sub_zero, hη, Real.rpow_one]
  ring

end KRXExercises

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Non-balanced growth from the supply side: general insights (Acemoglu §20.2.1)

Acemoglu, *Introduction to Modern Economic Growth*, §20.2.1, MS pp. 821–825, (20.23)–(20.33),
Propositions 20.5–20.6 and Exercise 20.11.

Sectors produce `Y_s = A_s G_s(K_s, L_s) = A_s L_s g_s(k_s)` with `k_s = K_s/L_s` and intensive
forms `g_s` with `g_s > 0`, `g_s′ > 0`, `g_s″ < 0` ((20.29)); the final good `F(Y₁, Y₂)` has
constant returns.

* Constant returns make the partial derivatives of `F` homogeneous of degree zero
  (`supplySide_partial_homogeneous`), so the relative price (20.26) is a function of `Y₁/Y₂`
  (`supplySide_relative_price`).
* The algebraic core of the proof of Proposition 20.5: (20.33) and the differentiated wage–rental
  condition force `k̇₁ = k̇₂ = 0` when `σ₁ ≠ σ₂` (`supplySide_kdot_zero`). As printed the proof
  stops there; the contradiction needs one more step (with `k_s` constant and equal sectoral
  growth, `K̇_s/K_s = L̇_s/L_s` in both sectors, so `K̇/K = L̇/L`, contradicting capital deepening).
* Proposition 20.5 (`proposition_20_5`), with the complete proof.
* Proposition 20.6 for `N` sectors, corrected (`proposition_20_6`): with technological progress
  balanced across **all** sectors, factor-proportion differences between two sectors and capital
  deepening, the sectoral growth rates are not all equal. As printed (balanced progress between
  `i` and `j` only, conclusion `Ẏ_i/Y_i ≠ Ẏ_j/Y_j`) it is false for `N = 3`
  (`proposition_20_6_printed_false`: a third, capital-intensive sector with slower technological
  progress absorbs the capital deepening while sectors 1 and 2 grow at the same rate);
  Exercise 20.11 (`exercise_20_11`).
* The Rybczynski analogy (MS p. 825): the open-economy theorem at fixed goods prices, from MWG
  Proposition 15.D.2 (`supplySide_rybczynski`).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set

section SupplySide

/-- Constant returns make the partial derivatives of `F` homogeneous of degree zero:
`∂₁F(cx, cy) = ∂₁F(x, y)` for `c, x, y > 0`. -/
theorem supplySide_partial_homogeneous {F D₁ : ℝ → ℝ → ℝ}
    (hF : ∀ c x y, 0 < c → 0 < x → 0 < y → F (c * x) (c * y) = c * F x y)
    (hD₁ : ∀ x y, 0 < x → 0 < y → HasDerivAt (fun u => F u y) (D₁ x y) x) {c x y : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) : D₁ (c * x) (c * y) = D₁ x y := by
  have h1 : HasDerivAt (fun u => F (c * u) (c * y)) (D₁ (c * x) (c * y) * c) x := by
    have := (hD₁ (c * x) (c * y) (by positivity) (by positivity)).comp x
      ((hasDerivAt_id x).const_mul c)
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun u => c * F u y) (c * D₁ x y) x := (hD₁ x y hx hy).const_mul c
  have h1' : HasDerivAt (fun u => c * F u y) (D₁ (c * x) (c * y) * c) x := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with u hu
    exact (hF c u y hc hu hy).symm
  have := h1'.unique h2
  rw [mul_comm] at this
  exact mul_left_cancel₀ hc.ne' this

/-- The same for the second partial derivative. -/
theorem supplySide_partial_homogeneous₂ {F D₂ : ℝ → ℝ → ℝ}
    (hF : ∀ c x y, 0 < c → 0 < x → 0 < y → F (c * x) (c * y) = c * F x y)
    (hD₂ : ∀ x y, 0 < x → 0 < y → HasDerivAt (fun u => F x u) (D₂ x y) y) {c x y : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) : D₂ (c * x) (c * y) = D₂ x y := by
  have h1 : HasDerivAt (fun u => F (c * x) (c * u)) (D₂ (c * x) (c * y) * c) y := by
    have := (hD₂ (c * x) (c * y) (by positivity) (by positivity)).comp y
      ((hasDerivAt_id y).const_mul c)
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun u => c * F x u) (c * D₂ x y) y := (hD₂ x y hx hy).const_mul c
  have h1' : HasDerivAt (fun u => c * F x u) (D₂ (c * x) (c * y) * c) y := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with u hu
    exact (hF c x u hc hx hu).symm
  have := h1'.unique h2
  rw [mul_comm] at this
  exact mul_left_cancel₀ hc.ne' this

/-- Acemoglu, (20.26), MS p. 823, with constant returns: the relative price
`∂₁F(Y₁,Y₂)/∂₂F(Y₁,Y₂)` depends only on `Y₁/Y₂`. -/
theorem supplySide_relative_price {F D₁ D₂ : ℝ → ℝ → ℝ}
    (hF : ∀ c x y, 0 < c → 0 < x → 0 < y → F (c * x) (c * y) = c * F x y)
    (hD₁ : ∀ x y, 0 < x → 0 < y → HasDerivAt (fun u => F u y) (D₁ x y) x)
    (hD₂ : ∀ x y, 0 < x → 0 < y → HasDerivAt (fun u => F x u) (D₂ x y) y) {y₁ y₂ : ℝ}
    (h1 : 0 < y₁) (h2 : 0 < y₂) :
    D₁ y₁ y₂ / D₂ y₁ y₂ = D₁ (y₁ / y₂) 1 / D₂ (y₁ / y₂) 1 := by
  have e1 := supplySide_partial_homogeneous hF hD₁ (c := y₂) (x := y₁ / y₂) (y := 1) h2
    (by positivity) one_pos
  have e2 := supplySide_partial_homogeneous₂ hF hD₂ (c := y₂) (x := y₁ / y₂) (y := 1) h2
    (by positivity) one_pos
  rw [mul_div_cancel₀ _ h2.ne', mul_one] at e1 e2
  rw [e1, e2]

/-- The algebraic core of the proof of Proposition 20.5 (MS p. 824). With `g_s > 0`, `g_s′ > 0`,
`g_s″ < 0` evaluated at `k_s > 0`, (20.33) `g₁″k̇₁/g₁′ = g₂″k̇₂/g₂′`, the differentiated
wage–rental condition `(g₁g₁″/g₁′²)k̇₁ = (g₂g₂″/g₂′²)k̇₂`, the level condition
`g₁/g₁′ − k₁ = g₂/g₂′ − k₂` and `σ₁ ≠ σ₂` (`σ_s = g_s′k_s/g_s`) give `k̇₁ = k̇₂ = 0`. -/
theorem supplySide_kdot_zero {G₁ G₁' G₁'' G₂ G₂' G₂'' k₁ k₂ kd₁ kd₂ : ℝ} (h1 : 0 < G₁)
    (h1' : 0 < G₁') (h1'' : G₁'' < 0) (h2 : 0 < G₂) (h2' : 0 < G₂') (h2'' : G₂'' < 0)
    (hR : G₁'' * kd₁ / G₁' = G₂'' * kd₂ / G₂')
    (hW : G₁ * G₁'' / G₁' ^ 2 * kd₁ = G₂ * G₂'' / G₂' ^ 2 * kd₂)
    (hlev : G₁ / G₁' - k₁ = G₂ / G₂' - k₂) (hσ : G₁' * k₁ / G₁ ≠ G₂' * k₂ / G₂) :
    kd₁ = 0 ∧ kd₂ = 0 := by
  set X := G₁'' * kd₁ / G₁'
  have hW' : G₁ / G₁' * X = G₂ / G₂' * X := by
    have e1 : G₁ * G₁'' / G₁' ^ 2 * kd₁ = G₁ / G₁' * X := by simp only [X]; field_simp
    have e2 : G₂ * G₂'' / G₂' ^ 2 * kd₂ = G₂ / G₂' * (G₂'' * kd₂ / G₂') := by field_simp
    rw [← e1, hW, e2, ← hR]
  have hX : X = 0 := by
    by_contra hX
    have heq : G₁ / G₁' = G₂ / G₂' := mul_right_cancel₀ hX hW'
    have hk : k₁ = k₂ := by linarith
    apply hσ
    rw [hk]
    have : G₁' / G₁ = G₂' / G₂ := by
      rw [← inv_div, heq, inv_div]
    calc G₁' * k₂ / G₁ = G₁' / G₁ * k₂ := by ring
      _ = G₂' / G₂ * k₂ := by rw [this]
      _ = G₂' * k₂ / G₂ := by ring
  have hk1 : kd₁ = 0 := by
    simp only [X] at hX
    rcases div_eq_zero_iff.1 hX with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h h1''.ne
      · exact h
    · exact absurd h h1'.ne'
  refine ⟨hk1, ?_⟩
  have : G₂'' * kd₂ / G₂' = 0 := by rw [← hR]; exact hX
  rcases div_eq_zero_iff.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h h2''.ne
    · exact h
  · exact absurd h h2'.ne'

/-- Derivatives along a sector's path: `k = K/L`, `Y = A L g(k)`, `A g′(k)` (the interest rate
up to the price) and `g(k)/g′(k) − k` (the wage–rental ratio). -/
theorem supplySide_sector {g g' g'' : ℝ → ℝ} (hg : ∀ x, 0 < x → HasDerivAt g (g' x) x)
    (hg' : ∀ x, 0 < x → HasDerivAt g' (g'' x) x) (hg'0 : ∀ x, 0 < x → 0 < g' x)
    {K L A : ℝ → ℝ} {t K' L' A' : ℝ} (hK : 0 < K t) (hL : 0 < L t) (dK : HasDerivAt K K' t)
    (dL : HasDerivAt L L' t) (dA : HasDerivAt A A' t) :
    HasDerivAt (fun τ => K τ / L τ) ((K' * L t - K t * L') / L t ^ 2) t ∧
      HasDerivAt (fun τ => A τ * L τ * g (K τ / L τ))
        (A' * L t * g (K t / L t) + A t * L' * g (K t / L t) +
          A t * L t * (g' (K t / L t) * ((K' * L t - K t * L') / L t ^ 2))) t ∧
      HasDerivAt (fun τ => A τ * g' (K τ / L τ))
        (A' * g' (K t / L t) + A t * (g'' (K t / L t) * ((K' * L t - K t * L') / L t ^ 2))) t ∧
      HasDerivAt (fun τ => g (K τ / L τ) / g' (K τ / L τ) - K τ / L τ)
        ((g' (K t / L t) * ((K' * L t - K t * L') / L t ^ 2) * g' (K t / L t) -
            g (K t / L t) * (g'' (K t / L t) * ((K' * L t - K t * L') / L t ^ 2))) /
          g' (K t / L t) ^ 2 - (K' * L t - K t * L') / L t ^ 2) t := by
  have hk : HasDerivAt (fun τ => K τ / L τ) ((K' * L t - K t * L') / L t ^ 2) t :=
    dK.div dL hL.ne'
  have hkpos : 0 < K t / L t := div_pos hK hL
  have hgk := (hg _ hkpos).comp t hk
  have hg'k := (hg' _ hkpos).comp t hk
  refine ⟨hk, ?_, ?_, ?_⟩
  · have := (dA.mul dL).mul hgk
    exact this.congr_deriv (by simp only [Function.comp_apply, Pi.mul_apply]; ring)
  · exact dA.mul hg'k
  · exact (hgk.div hg'k (hg'0 _ hkpos).ne').sub hk

/-- The two-sector core of Propositions 20.5–20.6: if the relative price `p₁/p₂` is stationary
at `t`, (20.31)–(20.32) hold at all dates, technological progress is balanced and `σ₁ ≠ σ₂`, then
`k̇₁ = k̇₂ = 0` at `t` (via (20.33) and `supplySide_kdot_zero`). -/
theorem supplySide_pair {g₁ g₁' g₁'' g₂ g₂' g₂'' : ℝ → ℝ}
    {K₁ K₂ L₁ L₂ A₁ A₂ p₁ p₂ : ℝ → ℝ} {t K₁' K₂' L₁' L₂' A₁' A₂' : ℝ}
    (hg₁ : ∀ x, 0 < x → HasDerivAt g₁ (g₁' x) x) (hg₁' : ∀ x, 0 < x → HasDerivAt g₁' (g₁'' x) x)
    (hg₂ : ∀ x, 0 < x → HasDerivAt g₂ (g₂' x) x) (hg₂' : ∀ x, 0 < x → HasDerivAt g₂' (g₂'' x) x)
    (pg₁ : ∀ x, 0 < x → 0 < g₁ x ∧ 0 < g₁' x ∧ g₁'' x < 0)
    (pg₂ : ∀ x, 0 < x → 0 < g₂ x ∧ 0 < g₂' x ∧ g₂'' x < 0)
    (pK₁ : ∀ τ, 0 < K₁ τ) (pK₂ : ∀ τ, 0 < K₂ τ) (pL₁ : ∀ τ, 0 < L₁ τ) (pL₂ : ∀ τ, 0 < L₂ τ)
    (pA₁ : ∀ τ, 0 < A₁ τ) (pA₂ : ∀ τ, 0 < A₂ τ) (pp₁ : ∀ τ, 0 < p₁ τ) (pp₂ : ∀ τ, 0 < p₂ τ)
    (h31 : ∀ τ, p₁ τ * A₁ τ * g₁' (K₁ τ / L₁ τ) = p₂ τ * A₂ τ * g₂' (K₂ τ / L₂ τ))
    (h32 : ∀ τ, p₁ τ * A₁ τ * (g₁ (K₁ τ / L₁ τ) - g₁' (K₁ τ / L₁ τ) * (K₁ τ / L₁ τ)) =
      p₂ τ * A₂ τ * (g₂ (K₂ τ / L₂ τ) - g₂' (K₂ τ / L₂ τ) * (K₂ τ / L₂ τ)))
    (dK₁ : HasDerivAt K₁ K₁' t) (dK₂ : HasDerivAt K₂ K₂' t) (dL₁ : HasDerivAt L₁ L₁' t)
    (dL₂ : HasDerivAt L₂ L₂' t) (dA₁ : HasDerivAt A₁ A₁' t) (dA₂ : HasDerivAt A₂ A₂' t)
    (hbal : A₁' / A₁ t = A₂' / A₂ t)
    (hσ : g₁' (K₁ t / L₁ t) * (K₁ t / L₁ t) / g₁ (K₁ t / L₁ t) ≠
      g₂' (K₂ t / L₂ t) * (K₂ t / L₂ t) / g₂ (K₂ t / L₂ t))
    (hQ0 : HasDerivAt (fun τ => p₁ τ / p₂ τ) 0 t) :
    (K₁' * L₁ t - K₁ t * L₁') / L₁ t ^ 2 = 0 ∧ (K₂' * L₂ t - K₂ t * L₂') / L₂ t ^ 2 = 0 := by
  -- notation
  set k₁ := K₁ t / L₁ t with hk₁
  set k₂ := K₂ t / L₂ t with hk₂
  have k₁0 : 0 < k₁ := div_pos (pK₁ t) (pL₁ t)
  have k₂0 : 0 < k₂ := div_pos (pK₂ t) (pL₂ t)
  obtain ⟨G₁0, G₁'0, G₁''0⟩ := pg₁ k₁ k₁0
  obtain ⟨G₂0, G₂'0, G₂''0⟩ := pg₂ k₂ k₂0
  obtain ⟨dk₁, dY₁, dr₁, dω₁⟩ := supplySide_sector hg₁ hg₁' (fun x hx => (pg₁ x hx).2.1) (pK₁ t)
    (pL₁ t) dK₁ dL₁ dA₁
  obtain ⟨dk₂, dY₂, dr₂, dω₂⟩ := supplySide_sector hg₂ hg₂' (fun x hx => (pg₂ x hx).2.1) (pK₂ t)
    (pL₂ t) dK₂ dL₂ dA₂
  set kd₁ := (K₁' * L₁ t - K₁ t * L₁') / L₁ t ^ 2 with hkd₁
  set kd₂ := (K₂' * L₂ t - K₂ t * L₂') / L₂ t ^ 2 with hkd₂
  -- by (20.31), `p₁/p₂ = A₂g₂′(k₂)/(A₁g₁′(k₁))`
  have hQ : HasDerivAt (fun τ => p₁ τ / p₂ τ)
      (((A₂' * g₂' k₂ + A₂ t * (g₂'' k₂ * kd₂)) * (A₁ t * g₁' k₁) -
        A₂ t * g₂' k₂ * (A₁' * g₁' k₁ + A₁ t * (g₁'' k₁ * kd₁))) / (A₁ t * g₁' k₁) ^ 2) t := by
    have hM : 0 < A₁ t * g₁' k₁ := mul_pos (pA₁ t) G₁'0
    have := dr₂.div dr₁ hM.ne'
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    have h := h31 τ
    have := pp₂ τ; have := pA₁ τ
    have := (pg₁ _ (div_pos (pK₁ τ) (pL₁ τ))).2.1
    simp only [Pi.div_apply]
    rw [div_eq_div_iff (pp₂ τ).ne' (by positivity)]
    linear_combination h
  have hQe := hQ.unique hQ0
  have hA₁ := pA₁ t; have hA₂ := pA₂ t
  set a := A₁' / A₁ t with ha
  have hA₁' : A₁' = a * A₁ t := by rw [ha]; field_simp
  have hA₂' : A₂' = a * A₂ t := by rw [hbal]; field_simp
  have e33 : g₁'' k₁ * kd₁ / g₁' k₁ = g₂'' k₂ * kd₂ / g₂' k₂ := by
    rw [div_eq_zero_iff] at hQe
    rcases hQe with h | h
    · rw [hA₁', hA₂'] at h
      have key : A₁ t * A₂ t * (g₂'' k₂ * kd₂ * g₁' k₁ - g₂' k₂ * (g₁'' k₁ * kd₁)) = 0 := by
        linear_combination h
      have hAA : A₁ t * A₂ t ≠ 0 := by positivity
      have := (mul_eq_zero.1 key).resolve_left hAA
      rw [div_eq_div_iff G₁'0.ne' G₂'0.ne']
      linarith
    · exfalso; have : 0 < (A₁ t * g₁' k₁) ^ 2 := by positivity
      linarith
  -- step 2: the wage–rental ratio `g/g′ − k` is equal across sectors at all dates
  have hω : ∀ τ, g₁ (K₁ τ / L₁ τ) / g₁' (K₁ τ / L₁ τ) - K₁ τ / L₁ τ =
      g₂ (K₂ τ / L₂ τ) / g₂' (K₂ τ / L₂ τ) - K₂ τ / L₂ τ := fun τ => by
    have h1 := h31 τ; have h2 := h32 τ
    have q1 := (pg₁ _ (div_pos (pK₁ τ) (pL₁ τ))).2.1
    have q2 := (pg₂ _ (div_pos (pK₂ τ) (pL₂ τ))).2.1
    have := pp₁ τ; have := pp₂ τ; have := pA₁ τ; have := pA₂ τ
    have hr0 : 0 < p₁ τ * A₁ τ * g₁' (K₁ τ / L₁ τ) := by positivity
    have e1 : g₁ (K₁ τ / L₁ τ) / g₁' (K₁ τ / L₁ τ) - K₁ τ / L₁ τ =
        p₁ τ * A₁ τ * (g₁ (K₁ τ / L₁ τ) - g₁' (K₁ τ / L₁ τ) * (K₁ τ / L₁ τ)) /
          (p₁ τ * A₁ τ * g₁' (K₁ τ / L₁ τ)) := by field_simp
    have e2 : g₂ (K₂ τ / L₂ τ) / g₂' (K₂ τ / L₂ τ) - K₂ τ / L₂ τ =
        p₂ τ * A₂ τ * (g₂ (K₂ τ / L₂ τ) - g₂' (K₂ τ / L₂ τ) * (K₂ τ / L₂ τ)) /
          (p₂ τ * A₂ τ * g₂' (K₂ τ / L₂ τ)) := by field_simp
    rw [e1, e2, h2, h1]
  have hωd := dω₁.unique (by
    have e : (fun τ => g₁ (K₁ τ / L₁ τ) / g₁' (K₁ τ / L₁ τ) - K₁ τ / L₁ τ) =
        fun τ => g₂ (K₂ τ / L₂ τ) / g₂' (K₂ τ / L₂ τ) - K₂ τ / L₂ τ := funext hω
    rw [e]; exact dω₂)
  have es : ∀ {G G' G'' kd : ℝ}, 0 < G' →
      (G' * kd * G' - G * (G'' * kd)) / G' ^ 2 - kd = -(G * G'' / G' ^ 2 * kd) := by
    intro G G' G'' kd hG'
    field_simp
    ring
  rw [es G₁'0, es G₂'0] at hωd
  have hW : g₁ k₁ * g₁'' k₁ / g₁' k₁ ^ 2 * kd₁ = g₂ k₂ * g₂'' k₂ / g₂' k₂ ^ 2 * kd₂ := by
    linarith
  -- step 3: hence `k̇₁ = k̇₂ = 0`
  obtain ⟨z₁, z₂⟩ := supplySide_kdot_zero G₁0 G₁'0 G₁''0 G₂0 G₂'0 G₂''0 e33 hW (hω t) hσ
  exact ⟨z₁, z₂⟩

/-- Acemoglu, Proposition 20.5, MS p. 823, with the complete proof. Two sectors with intensive
technologies `g_s` (`g_s > 0`, `g_s′ > 0`, `g_s″ < 0`), a constant-returns final good `F` with
partial derivatives `D₁, D₂` (prices from (20.26), smooth in `Y₁/Y₂`), and an equilibrium
((20.31)–(20.32) at all dates). If at time `t` there are factor-proportion differences
(`σ₁ ≠ σ₂`), balanced technological progress (`Ȧ₁/A₁ = Ȧ₂/A₂`) and capital deepening
(`K̇/K > L̇/L`), then growth is not balanced: `Ẏ₁/Y₁ ≠ Ẏ₂/Y₂`. -/
theorem proposition_20_5 {g₁ g₁' g₁'' g₂ g₂' g₂'' : ℝ → ℝ} {F D₁ D₂ : ℝ → ℝ → ℝ}
    {K₁ K₂ L₁ L₂ A₁ A₂ p₁ p₂ : ℝ → ℝ} {t K₁' K₂' L₁' L₂' A₁' A₂' : ℝ}
    (hg₁ : ∀ x, 0 < x → HasDerivAt g₁ (g₁' x) x) (hg₁' : ∀ x, 0 < x → HasDerivAt g₁' (g₁'' x) x)
    (hg₂ : ∀ x, 0 < x → HasDerivAt g₂ (g₂' x) x) (hg₂' : ∀ x, 0 < x → HasDerivAt g₂' (g₂'' x) x)
    (pg₁ : ∀ x, 0 < x → 0 < g₁ x ∧ 0 < g₁' x ∧ g₁'' x < 0)
    (pg₂ : ∀ x, 0 < x → 0 < g₂ x ∧ 0 < g₂' x ∧ g₂'' x < 0)
    (hF : ∀ c x y, 0 < c → 0 < x → 0 < y → F (c * x) (c * y) = c * F x y)
    (hD₁ : ∀ x y, 0 < x → 0 < y → HasDerivAt (fun u => F u y) (D₁ x y) x)
    (hD₂ : ∀ x y, 0 < x → 0 < y → HasDerivAt (fun u => F x u) (D₂ x y) y)
    (hΦ : DifferentiableAt ℝ (fun u => D₁ u 1 / D₂ u 1)
      (A₁ t * L₁ t * g₁ (K₁ t / L₁ t) / (A₂ t * L₂ t * g₂ (K₂ t / L₂ t))))
    (pK₁ : ∀ τ, 0 < K₁ τ) (pK₂ : ∀ τ, 0 < K₂ τ) (pL₁ : ∀ τ, 0 < L₁ τ) (pL₂ : ∀ τ, 0 < L₂ τ)
    (pA₁ : ∀ τ, 0 < A₁ τ) (pA₂ : ∀ τ, 0 < A₂ τ) (pp₁ : ∀ τ, 0 < p₁ τ) (pp₂ : ∀ τ, 0 < p₂ τ)
    (h26 : ∀ τ, p₁ τ / p₂ τ = D₁ (A₁ τ * L₁ τ * g₁ (K₁ τ / L₁ τ)) (A₂ τ * L₂ τ * g₂ (K₂ τ / L₂ τ)) /
      D₂ (A₁ τ * L₁ τ * g₁ (K₁ τ / L₁ τ)) (A₂ τ * L₂ τ * g₂ (K₂ τ / L₂ τ)))
    (h31 : ∀ τ, p₁ τ * A₁ τ * g₁' (K₁ τ / L₁ τ) = p₂ τ * A₂ τ * g₂' (K₂ τ / L₂ τ))
    (h32 : ∀ τ, p₁ τ * A₁ τ * (g₁ (K₁ τ / L₁ τ) - g₁' (K₁ τ / L₁ τ) * (K₁ τ / L₁ τ)) =
      p₂ τ * A₂ τ * (g₂ (K₂ τ / L₂ τ) - g₂' (K₂ τ / L₂ τ) * (K₂ τ / L₂ τ)))
    (dK₁ : HasDerivAt K₁ K₁' t) (dK₂ : HasDerivAt K₂ K₂' t) (dL₁ : HasDerivAt L₁ L₁' t)
    (dL₂ : HasDerivAt L₂ L₂' t) (dA₁ : HasDerivAt A₁ A₁' t) (dA₂ : HasDerivAt A₂ A₂' t)
    (hbal : A₁' / A₁ t = A₂' / A₂ t)
    (hdeep : (L₁' + L₂') / (L₁ t + L₂ t) < (K₁' + K₂') / (K₁ t + K₂ t))
    (hσ : g₁' (K₁ t / L₁ t) * (K₁ t / L₁ t) / g₁ (K₁ t / L₁ t) ≠
      g₂' (K₂ t / L₂ t) * (K₂ t / L₂ t) / g₂ (K₂ t / L₂ t))
    {y₁ y₂ : ℝ} (hy₁ : HasDerivAt (fun τ => A₁ τ * L₁ τ * g₁ (K₁ τ / L₁ τ)) y₁ t)
    (hy₂ : HasDerivAt (fun τ => A₂ τ * L₂ τ * g₂ (K₂ τ / L₂ τ)) y₂ t) :
    y₁ / (A₁ t * L₁ t * g₁ (K₁ t / L₁ t)) ≠ y₂ / (A₂ t * L₂ t * g₂ (K₂ t / L₂ t)) := by
  intro hgrowth
  -- notation
  set k₁ := K₁ t / L₁ t with hk₁
  set k₂ := K₂ t / L₂ t with hk₂
  have k₁0 : 0 < k₁ := div_pos (pK₁ t) (pL₁ t)
  have k₂0 : 0 < k₂ := div_pos (pK₂ t) (pL₂ t)
  obtain ⟨G₁0, G₁'0, G₁''0⟩ := pg₁ k₁ k₁0
  obtain ⟨G₂0, G₂'0, G₂''0⟩ := pg₂ k₂ k₂0
  obtain ⟨dk₁, dY₁, dr₁, dω₁⟩ := supplySide_sector hg₁ hg₁' (fun x hx => (pg₁ x hx).2.1) (pK₁ t)
    (pL₁ t) dK₁ dL₁ dA₁
  obtain ⟨dk₂, dY₂, dr₂, dω₂⟩ := supplySide_sector hg₂ hg₂' (fun x hx => (pg₂ x hx).2.1) (pK₂ t)
    (pL₂ t) dK₂ dL₂ dA₂
  set kd₁ := (K₁' * L₁ t - K₁ t * L₁') / L₁ t ^ 2 with hkd₁
  set kd₂ := (K₂' * L₂ t - K₂ t * L₂') / L₂ t ^ 2 with hkd₂
  set Y₁ := A₁ t * L₁ t * g₁ k₁ with hY₁
  set Y₂ := A₂ t * L₂ t * g₂ k₂ with hY₂
  have pY₁ : 0 < Y₁ := by have := pA₁ t; have := pL₁ t; positivity
  have pY₂ : 0 < Y₂ := by have := pA₂ t; have := pL₂ t; positivity
  have ey₁ := hy₁.unique dY₁
  have ey₂ := hy₂.unique dY₂
  -- step 1: the relative price is stationary at `t`
  have hR : HasDerivAt (fun τ => A₁ τ * L₁ τ * g₁ (K₁ τ / L₁ τ) /
      (A₂ τ * L₂ τ * g₂ (K₂ τ / L₂ τ))) 0 t := by
    have := hy₁.div hy₂ pY₂.ne'
    refine this.congr_deriv ?_
    rw [div_eq_div_iff pY₁.ne' pY₂.ne'] at hgrowth
    rw [div_eq_zero_iff]; left; linarith
  have hQ0 : HasDerivAt (fun τ => p₁ τ / p₂ τ) 0 t := by
    have := hΦ.hasDerivAt.comp t hR
    rw [mul_zero] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp only [Function.comp_apply]
    rw [h26 τ, supplySide_relative_price hF hD₁ hD₂]
    · have := pA₁ τ; have := pL₁ τ; have := (pg₁ _ (div_pos (pK₁ τ) (pL₁ τ))).1; positivity
    · have := pA₂ τ; have := pL₂ τ; have := (pg₂ _ (div_pos (pK₂ τ) (pL₂ τ))).1; positivity
  obtain ⟨z₁, z₂⟩ : kd₁ = 0 ∧ kd₂ = 0 := supplySide_pair hg₁ hg₁' hg₂ hg₂' pg₁ pg₂ pK₁ pK₂ pL₁
    pL₂ pA₁ pA₂ pp₁ pp₂
    h31 h32 dK₁ dK₂ dL₁ dL₂ dA₁ dA₂ hbal hσ hQ0
  have hA₁ := pA₁ t; have hA₂ := pA₂ t
  set a := A₁' / A₁ t with ha
  have hA₁' : A₁' = a * A₁ t := by rw [ha]; field_simp
  have hA₂' : A₂' = a * A₂ t := by rw [hbal]; field_simp
  -- step 4 (missing in the book): equal growth then gives `K̇/K = L̇/L`
  rw [z₁, mul_zero, mul_zero, add_zero] at ey₁
  rw [z₂, mul_zero, mul_zero, add_zero] at ey₂
  have hl : L₁' / L₁ t = L₂' / L₂ t := by
    rw [ey₁, ey₂, hA₁', hA₂'] at hgrowth
    have := pL₁ t; have := pL₂ t
    have f1 : (a * A₁ t * L₁ t * g₁ k₁ + A₁ t * L₁' * g₁ k₁) / Y₁ = a + L₁' / L₁ t := by
      rw [hY₁]; field_simp
    have f2 : (a * A₂ t * L₂ t * g₂ k₂ + A₂ t * L₂' * g₂ k₂) / Y₂ = a + L₂' / L₂ t := by
      rw [hY₂]; field_simp
    rw [f1, f2] at hgrowth
    linarith
  have hK₁ : K₁' = K₁ t * (L₁' / L₁ t) := by
    have := pL₁ t
    rw [hkd₁, div_eq_zero_iff] at z₁
    rcases z₁ with h | h
    · field_simp; linarith
    · exfalso; have : 0 < L₁ t ^ 2 := by positivity
      linarith
  have hK₂ : K₂' = K₂ t * (L₁' / L₁ t) := by
    have := pL₂ t
    rw [hkd₂, div_eq_zero_iff] at z₂
    rcases z₂ with h | h
    · rw [hl]; field_simp; linarith
    · exfalso; have : 0 < L₂ t ^ 2 := by positivity
      linarith
  have hL₂ : L₂' = L₂ t * (L₁' / L₁ t) := by
    rw [hl]; have := pL₂ t; field_simp
  have hKs : (K₁' + K₂') / (K₁ t + K₂ t) = L₁' / L₁ t := by
    rw [hK₁, hK₂]; have := pK₁ t; have := pK₂ t; field_simp
  have hLs : (L₁' + L₂') / (L₁ t + L₂ t) = L₁' / L₁ t := by
    rw [hL₂]; have := pL₁ t; have := pL₂ t; field_simp
  rw [hKs, hLs] at hdeep
  exact lt_irrefl _ hdeep

/-- The Rybczynski analogy, Acemoglu MS p. 825 (via MWG Proposition 15.D.2 and the factor price
equalization theorem): in the open-economy `2 × 2` model at given goods prices, inside the cone of
diversification, an increase in the endowment of factor 1 leaves factor prices unchanged and is
absorbed entirely by the output mix (the good intensive in factor 1 expands, the other contracts).
Proposition 20.5 is the closed-economy counterpart, where relative prices do adjust. -/
theorem supplySide_rybczynski {M : MWG.GeneralEquilibriumExamples.TwoByTwo} (hM : M.IsModel)
    (hFI : M.FactorIntensity) {p zbar w w' q q' : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw : MWG.ConsumerChoice.StrictlyPositive w) (hw' : MWG.ConsumerChoice.StrictlyPositive w')
    (hq : ∀ j, 0 < q j) (hq' : ∀ j, 0 < q' j)
    (h : MWG.GeneralEquilibriumExamples.IsFactorEqm M.f p zbar w (fun j => q j • M.a j w))
    (h' : MWG.GeneralEquilibriumExamples.IsFactorEqm M.f p (zbar + ![δ, 0]) w'
      (fun j => q' j • M.a j w')) :
    w = w' ∧ q 0 < q' 0 ∧ q' 1 < q 1 := by
  obtain ⟨hpc, -⟩ := (MWG.GeneralEquilibriumExamples.TwoByTwo.interior_eqm_iff hM hw hq).1 h
  obtain ⟨hpc', -⟩ := (MWG.GeneralEquilibriumExamples.TwoByTwo.interior_eqm_iff hM hw' hq').1 h'
  exact ⟨MWG.GeneralEquilibriumExamples.TwoByTwo.factor_price_equalization hM hFI hw hw'
      (fun j => (hpc j).symm) (fun j => (hpc' j).symm),
    MWG.GeneralEquilibriumExamples.TwoByTwo.proposition_15_D_2 hM hFI hδ hw hw' hq hq' h h'⟩

/-- Acemoglu, Proposition 20.6, MS p. 825, corrected (`N` sectors). Relative prices are smooth
functions of the output ratios `Y_l/Y_i` (as for any constant-returns aggregator with smooth
partial derivatives, cf. `supplySide_relative_price`), (20.31)–(20.32) hold in every sector at all
dates with common `r`, `w`. If technological progress is balanced across **all** sectors, there
are factor-proportion differences between sectors `i` and `j` and there is capital deepening, then
growth is not balanced: the sectoral growth rates are not all equal. (As printed — balanced
progress only between `i` and `j`, conclusion `Ẏ_i/Y_i ≠ Ẏ_j/Y_j` — it is false:
`proposition_20_6_printed_false`.) -/
theorem proposition_20_6 {N : ℕ} {g g' g'' : Fin N → ℝ → ℝ} {Φ : Fin N → (Fin N → ℝ) → ℝ}
    {K L A p : Fin N → ℝ → ℝ} {r w : ℝ → ℝ} {t : ℝ} {K' L' A' y : Fin N → ℝ} (i j : Fin N)
    (hg : ∀ m x, 0 < x → HasDerivAt (g m) (g' m x) x)
    (hg' : ∀ m x, 0 < x → HasDerivAt (g' m) (g'' m x) x)
    (pg : ∀ m x, 0 < x → 0 < g m x ∧ 0 < g' m x ∧ g'' m x < 0)
    (pK : ∀ m τ, 0 < K m τ) (pL : ∀ m τ, 0 < L m τ) (pA : ∀ m τ, 0 < A m τ)
    (pp : ∀ m τ, 0 < p m τ)
    (hP : ∀ m τ, p m τ / p i τ = Φ m (fun l => A l τ * L l τ * g l (K l τ / L l τ) /
      (A i τ * L i τ * g i (K i τ / L i τ))))
    (hΦ : ∀ m, DifferentiableAt ℝ (Φ m) (fun l => A l t * L l t * g l (K l t / L l t) /
      (A i t * L i t * g i (K i t / L i t))))
    (hr : ∀ m τ, p m τ * A m τ * g' m (K m τ / L m τ) = r τ)
    (hw : ∀ m τ, p m τ * A m τ * (g m (K m τ / L m τ) - g' m (K m τ / L m τ) * (K m τ / L m τ)) =
      w τ)
    (dK : ∀ m, HasDerivAt (K m) (K' m) t) (dL : ∀ m, HasDerivAt (L m) (L' m) t)
    (dA : ∀ m, HasDerivAt (A m) (A' m) t) (hbal : ∀ m, A' m / A m t = A' i / A i t)
    (hdeep : (∑ m, L' m) / (∑ m, L m t) < (∑ m, K' m) / (∑ m, K m t))
    (hσ : g' i (K i t / L i t) * (K i t / L i t) / g i (K i t / L i t) ≠
      g' j (K j t / L j t) * (K j t / L j t) / g j (K j t / L j t))
    (hy : ∀ m, HasDerivAt (fun τ => A m τ * L m τ * g m (K m τ / L m τ)) (y m) t) :
    ¬ ∀ m, y m / (A m t * L m t * g m (K m t / L m t)) =
      y i / (A i t * L i t * g i (K i t / L i t)) := by
  intro hall
  have pY : ∀ m τ, 0 < A m τ * L m τ * g m (K m τ / L m τ) := fun m τ => by
    have := pA m τ; have := pL m τ; have := (pg m _ (div_pos (pK m τ) (pL m τ))).1; positivity
  -- all relative prices are stationary at `t`
  have hR : HasDerivAt (fun τ => fun l => A l τ * L l τ * g l (K l τ / L l τ) /
      (A i τ * L i τ * g i (K i τ / L i τ))) 0 t := by
    rw [hasDerivAt_pi]
    intro l
    have := (hy l).div (hy i) (pY i t).ne'
    refine this.congr_deriv ?_
    have h := hall l
    rw [div_eq_div_iff (pY l t).ne' (pY i t).ne'] at h
    simp only [Pi.zero_apply]
    rw [div_eq_zero_iff]; left; linarith
  have hst : ∀ m, HasDerivAt (fun τ => p m τ / p i τ) 0 t := fun m => by
    have := (hΦ m).hasFDerivAt.comp_hasDerivAt t hR
    rw [map_zero] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun τ => hP m τ)
  have hst' : HasDerivAt (fun τ => p i τ / p j τ) 0 t := by
    have := ((hst j).inv (by rw [div_ne_zero_iff]; exact ⟨(pp j t).ne', (pp i t).ne'⟩)).congr_deriv
      (by simp : -0 / (p j t / p i t) ^ 2 = (0 : ℝ))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp only [Pi.inv_apply, inv_div]
  -- the pair `(i, j)`
  obtain ⟨zi, zj⟩ := supplySide_pair (hg i) (hg' i) (hg j) (hg' j) (pg i) (pg j) (pK i) (pK j)
    (pL i) (pL j) (pA i) (pA j) (pp i) (pp j) (fun τ => (hr i τ).trans (hr j τ).symm)
    (fun τ => (hw i τ).trans (hw j τ).symm) (dK i) (dK j) (dL i) (dL j) (dA i) (dA j)
    (hbal j).symm hσ hst'
  -- every sector: `ω_m(k_m) = w/r = ω_i(k_i)`, so `k̇_m = 0`
  have hkd : ∀ m, (K' m * L m t - K m t * L' m) / L m t ^ 2 = 0 := by
    intro m
    have hω : ∀ τ, g m (K m τ / L m τ) / g' m (K m τ / L m τ) - K m τ / L m τ =
        g i (K i τ / L i τ) / g' i (K i τ / L i τ) - K i τ / L i τ := fun τ => by
      have q1 := (pg m _ (div_pos (pK m τ) (pL m τ))).2.1
      have q2 := (pg i _ (div_pos (pK i τ) (pL i τ))).2.1
      have := pp m τ; have := pp i τ; have := pA m τ; have := pA i τ
      have e1 : g m (K m τ / L m τ) / g' m (K m τ / L m τ) - K m τ / L m τ =
          w τ / r τ := by
        rw [← hw m τ, ← hr m τ]; field_simp
      have e2 : g i (K i τ / L i τ) / g' i (K i τ / L i τ) - K i τ / L i τ =
          w τ / r τ := by
        rw [← hw i τ, ← hr i τ]; field_simp
      rw [e1, e2]
    obtain ⟨-, -, -, dωm⟩ := supplySide_sector (hg m) (hg' m) (fun x hx => (pg m x hx).2.1)
      (pK m t) (pL m t) (dK m) (dL m) (dA m)
    obtain ⟨-, -, -, dωi⟩ := supplySide_sector (hg i) (hg' i) (fun x hx => (pg i x hx).2.1)
      (pK i t) (pL i t) (dK i) (dL i) (dA i)
    have e := dωm.unique (by rw [funext hω]; exact dωi)
    rw [zi] at e
    obtain ⟨G0, G'0, G''0⟩ := pg m _ (div_pos (pK m t) (pL m t))
    obtain ⟨Gi0, Gi'0, -⟩ := pg i _ (div_pos (pK i t) (pL i t))
    set kd := (K' m * L m t - K m t * L' m) / L m t ^ 2
    have es : (g' m (K m t / L m t) * kd * g' m (K m t / L m t) -
        g m (K m t / L m t) * (g'' m (K m t / L m t) * kd)) / g' m (K m t / L m t) ^ 2 - kd =
        -(g m (K m t / L m t) * g'' m (K m t / L m t) / g' m (K m t / L m t) ^ 2 * kd) := by
      field_simp; ring
    have e0 : (g' i (K i t / L i t) * 0 * g' i (K i t / L i t) -
        g i (K i t / L i t) * (g'' i (K i t / L i t) * 0)) / g' i (K i t / L i t) ^ 2 - 0 = 0 := by
      ring
    rw [es, e0] at e
    have hc : g m (K m t / L m t) * g'' m (K m t / L m t) / g' m (K m t / L m t) ^ 2 ≠ 0 := by
      apply div_ne_zero (mul_ne_zero G0.ne' G''0.ne) (by positivity)
    have := neg_eq_zero.1 e
    exact (mul_eq_zero.1 this).resolve_left hc
  -- all labour inputs grow at the common rate `ℓ`, and so do the capital inputs
  have hYd : ∀ m, y m = A' m * L m t * g m (K m t / L m t) +
      A m t * L' m * g m (K m t / L m t) := by
    intro m
    obtain ⟨-, dYm, -, -⟩ := supplySide_sector (hg m) (hg' m) (fun x hx => (pg m x hx).2.1)
      (pK m t) (pL m t) (dK m) (dL m) (dA m)
    rw [(hy m).unique dYm, hkd m, mul_zero, mul_zero, add_zero]
  have hgr : ∀ m, y m / (A m t * L m t * g m (K m t / L m t)) = A' i / A i t + L' m / L m t := by
    intro m
    have := pA m t; have := pL m t; have := (pg m _ (div_pos (pK m t) (pL m t))).1
    rw [hYd m, ← hbal m]
    field_simp
  have hl : ∀ m, L' m = L m t * (L' i / L i t) := fun m => by
    have h := hall m
    rw [hgr m, hgr i] at h
    have := pL m t
    have h' : L' m / L m t = L' i / L i t := by linarith
    rw [← h']; field_simp
  have hk : ∀ m, K' m = K m t * (L' i / L i t) := fun m => by
    have h := hkd m
    have := pL m t
    rw [div_eq_zero_iff] at h
    rcases h with h | h
    · have h1 : K' m * L m t = K m t * L' m := by linarith
      rw [hl m] at h1
      have : K' m * L m t = (K m t * (L' i / L i t)) * L m t := by rw [h1]; ring
      exact mul_right_cancel₀ (pL m t).ne' this
    · exfalso; have : 0 < L m t ^ 2 := by positivity
      linarith
  have sK : 0 < ∑ m, K m t := by
    have := Finset.sum_pos (fun m _ => pK m t) ⟨i, Finset.mem_univ i⟩
    exact this
  have sL : 0 < ∑ m, L m t := Finset.sum_pos (fun m _ => pL m t) ⟨i, Finset.mem_univ i⟩
  have eK : (∑ m, K' m) / (∑ m, K m t) = L' i / L i t := by
    rw [Finset.sum_congr rfl fun m _ => hk m, ← Finset.sum_mul]
    field_simp
  have eL : (∑ m, L' m) / (∑ m, L m t) = L' i / L i t := by
    rw [Finset.sum_congr rfl fun m _ => hl m, ← Finset.sum_mul]
    field_simp
  rw [eK, eL] at hdeep
  exact lt_irrefl _ hdeep

/-- Proposition 20.6 as printed: balanced progress between `i` and `j` only, conclusion
`Ẏ_i/Y_i ≠ Ẏ_j/Y_j` (hypotheses otherwise as in `proposition_20_6`). -/
def proposition_20_6_printed : Prop :=
  ∀ (N : ℕ) (i j : Fin N) (g g' g'' : Fin N → ℝ → ℝ) (Φ : Fin N → (Fin N → ℝ) → ℝ)
    (K L A p : Fin N → ℝ → ℝ) (r w : ℝ → ℝ) (t : ℝ) (K' L' A' y : Fin N → ℝ),
    (∀ m x, 0 < x → HasDerivAt (g m) (g' m x) x) →
    (∀ m x, 0 < x → HasDerivAt (g' m) (g'' m x) x) →
    (∀ m x, 0 < x → 0 < g m x ∧ 0 < g' m x ∧ g'' m x < 0) →
    (∀ m τ, 0 < K m τ) → (∀ m τ, 0 < L m τ) → (∀ m τ, 0 < A m τ) → (∀ m τ, 0 < p m τ) →
    (∀ m τ, p m τ / p i τ = Φ m (fun l => A l τ * L l τ * g l (K l τ / L l τ) /
      (A i τ * L i τ * g i (K i τ / L i τ)))) →
    (∀ m, DifferentiableAt ℝ (Φ m) (fun l => A l t * L l t * g l (K l t / L l t) /
      (A i t * L i t * g i (K i t / L i t)))) →
    (∀ m τ, p m τ * A m τ * g' m (K m τ / L m τ) = r τ) →
    (∀ m τ, p m τ * A m τ * (g m (K m τ / L m τ) - g' m (K m τ / L m τ) * (K m τ / L m τ)) =
      w τ) →
    (∀ m, HasDerivAt (K m) (K' m) t) → (∀ m, HasDerivAt (L m) (L' m) t) →
    (∀ m, HasDerivAt (A m) (A' m) t) → A' i / A i t = A' j / A j t →
    (∑ m, L' m) / (∑ m, L m t) < (∑ m, K' m) / (∑ m, K m t) →
    g' i (K i t / L i t) * (K i t / L i t) / g i (K i t / L i t) ≠
      g' j (K j t / L j t) * (K j t / L j t) / g j (K j t / L j t) →
    (∀ m, HasDerivAt (fun τ => A m τ * L m τ * g m (K m τ / L m τ)) (y m) t) →
    y i / (A i t * L i t * g i (K i t / L i t)) ≠ y j / (A j t * L j t * g j (K j t / L j t))

/-- `k ↦ k/(c + k)`: positive, increasing, strictly concave on `(0, ∞)`. -/
theorem supplySide_rational_g {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun k => k / (c + k)) (c / (c + x) ^ 2) x ∧
      HasDerivAt (fun k => c / (c + k) ^ 2) (-2 * c / (c + x) ^ 3) x ∧
      0 < x / (c + x) ∧ 0 < c / (c + x) ^ 2 ∧ -2 * c / (c + x) ^ 3 < 0 := by
  have h0 : c + x ≠ 0 := by positivity
  refine ⟨?_, ?_, by positivity, by positivity, by
    apply div_neg_of_neg_of_pos (by linarith) (by positivity)⟩
  · have := (hasDerivAt_id x).div ((hasDerivAt_id x).const_add c) h0
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring
  · have := (hasDerivAt_const x c).div (((hasDerivAt_id x).const_add c).pow 2) (pow_ne_zero 2 h0)
    refine this.congr_deriv ?_
    simp only [id]; norm_num; field_simp

theorem supplySide_ex_deriv_div (c a : ℝ) :
    HasDerivAt (fun τ => c * exp (a * τ) / (2 + exp τ) ^ 2) (c * (3 * a - 2) / 27) 0 := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul a).exp).const_mul c
  have h2 := ((hasDerivAt_exp (0 : ℝ)).const_add 2).pow 2
  have := h1.div h2 (pow_ne_zero 2 (by positivity))
  refine this.congr_deriv ?_
  simp only [id, mul_zero, exp_zero]
  norm_num
  ring

theorem supplySide_ex_deriv_mul (c a : ℝ) :
    HasDerivAt (fun τ => c * exp (a * τ) * (2 + exp τ) ^ 2) (c * (9 * a + 6)) 0 := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul a).exp).const_mul c
  have h2 := ((hasDerivAt_exp (0 : ℝ)).const_add 2).pow 2
  have := h1.mul h2
  refine this.congr_deriv ?_
  simp only [id, mul_zero, exp_zero]
  norm_num
  ring

/-- Proposition 20.6 as printed is false. Three sectors with `g_m(k) = k/(c_m + k)`,
`c = (1, 1/4, 4)`, constant capital–labour ratios `k = (2, 1, 4)` (so `w/r = 4` in all sectors,
`σ₁ = 1/3 ≠ σ₂ = 1/5`), outputs `Y₁ = Y₂ = 1`, `Y₃ = e^{−t}` and the prices `p_m = F²/Y_m²` of the
constant-returns aggregator `F = (1/Y₁ + 1/Y₂ + 1/Y₃)⁻¹` (`r = 1`, `w = 4`). Technological progress
is balanced between sectors 1 and 2 (`A₁ ∝ A₂ ∝ (2 + e^t)²`) but not with sector 3. At `t = 0`
there is capital deepening (`K̇/K = −17/93 > L̇/L = −73/177`: labour moves into the
capital-intensive sector 3) while sectors 1 and 2 grow at the same rate `0`. -/
theorem proposition_20_6_printed_false : ¬ proposition_20_6_printed := by
  intro h
  set cs : Fin 3 → ℝ := ![1, 1 / 4, 4] with hcs
  set kc : Fin 3 → ℝ := ![1 / 3, 1 / 5, 1 / 2] with hkc
  set lc : Fin 3 → ℝ := ![1 / 6, 1 / 5, 1 / 8] with hlc
  set ea : Fin 3 → ℝ := ![0, 0, 1] with hea
  set ac : Fin 3 → ℝ := ![9, 25 / 4, 16] with hac
  set aa : Fin 3 → ℝ := ![0, 0, -2] with haa
  set pa : Fin 3 → ℝ := ![0, 0, 2] with hpa
  have cs0 : ∀ m, 0 < cs m := fun m => by fin_cases m <;> norm_num [hcs]
  have kc0 : ∀ m, 0 < kc m := fun m => by fin_cases m <;> norm_num [hkc]
  have lc0 : ∀ m, 0 < lc m := fun m => by fin_cases m <;> norm_num [hlc]
  have ac0 : ∀ m, 0 < ac m := fun m => by fin_cases m <;> norm_num [hac]
  set S : ℝ → ℝ := fun τ => 2 + exp τ with hS
  have S0 : ∀ τ, 0 < S τ := fun τ => by simp only [hS]; positivity
  set g : Fin 3 → ℝ → ℝ := fun m k => k / (cs m + k)
  set g' : Fin 3 → ℝ → ℝ := fun m k => cs m / (cs m + k) ^ 2
  set g'' : Fin 3 → ℝ → ℝ := fun m k => -2 * cs m / (cs m + k) ^ 3
  set K : Fin 3 → ℝ → ℝ := fun m τ => kc m * exp (ea m * τ) / (2 + exp τ) ^ 2
  set L : Fin 3 → ℝ → ℝ := fun m τ => lc m * exp (ea m * τ) / (2 + exp τ) ^ 2
  set A : Fin 3 → ℝ → ℝ := fun m τ => ac m * exp (aa m * τ) * (2 + exp τ) ^ 2
  set p : Fin 3 → ℝ → ℝ := fun m τ => 1 * exp (pa m * τ) / (2 + exp τ) ^ 2
  set Φ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun m v => (v m)⁻¹ ^ 2
  have hkl : ∀ m τ, K m τ / L m τ = kc m / lc m := fun m τ => by
    have := lc0 m; simp only [K, L]; field_simp
  have hpa_aa : ∀ m, pa m + aa m = 0 := fun m => by fin_cases m <;> norm_num [hpa, haa]
  have hY : ∀ m τ, A m τ * L m τ * g m (K m τ / L m τ) =
      ac m * lc m * (kc m / lc m) / (cs m + kc m / lc m) * exp ((aa m + ea m) * τ) := by
    intro m τ
    rw [hkl]
    simp only [A, L, g]
    rw [add_mul, exp_add]
    have := S0 τ; simp only [hS] at this
    field_simp
  have hYc : ∀ m, ac m * lc m * (kc m / lc m) / (cs m + kc m / lc m) = 1 := fun m => by
    fin_cases m <;> norm_num [hac, hlc, hkc, hcs]
  have hYe : ∀ m τ, A m τ * L m τ * g m (K m τ / L m τ) = exp ((aa m + ea m) * τ) := fun m τ => by
    rw [hY, hYc, one_mul]
  have hae : ∀ m, aa m + ea m = -(pa m / 2) := fun m => by
    fin_cases m <;> norm_num [hpa, haa, hea]
  -- the hypotheses of the printed statement
  have hg : ∀ m x, 0 < x → HasDerivAt (g m) (g' m x) x := fun m x hx =>
    (supplySide_rational_g (cs0 m) hx).1
  have hg' : ∀ m x, 0 < x → HasDerivAt (g' m) (g'' m x) x := fun m x hx =>
    (supplySide_rational_g (cs0 m) hx).2.1
  have pg : ∀ m x, 0 < x → 0 < g m x ∧ 0 < g' m x ∧ g'' m x < 0 := fun m x hx =>
    (supplySide_rational_g (cs0 m) hx).2.2
  have pK : ∀ m τ, 0 < K m τ := fun m τ => by have := kc0 m; simp only [K]; positivity
  have pL : ∀ m τ, 0 < L m τ := fun m τ => by have := lc0 m; simp only [L]; positivity
  have pA : ∀ m τ, 0 < A m τ := fun m τ => by have := ac0 m; simp only [A]; positivity
  have pp : ∀ m τ, 0 < p m τ := fun m τ => by simp only [p]; positivity
  have hP : ∀ m τ, p m τ / p 0 τ = Φ m (fun l => A l τ * L l τ * g l (K l τ / L l τ) /
      (A 0 τ * L 0 τ * g 0 (K 0 τ / L 0 τ))) := fun m τ => by
    have h0 : pa 0 = 0 := by simp [hpa]
    have hq : (exp (-(pa m / 2) * τ) / exp (-(pa 0 / 2) * τ))⁻¹ ^ 2 = exp (pa m * τ) := by
      rw [h0, show -((0 : ℝ) / 2) * τ = 0 by ring, exp_zero, div_one, ← exp_neg, ← exp_nat_mul]
      congr 1; push_cast; ring
    simp only [Φ, hYe, hae]
    rw [hq]
    simp only [p, h0, zero_mul, exp_zero]
    have := S0 τ; simp only [hS] at this
    field_simp
  have hΦ : ∀ m, DifferentiableAt ℝ (Φ m) (fun l => A l 0 * L l 0 * g l (K l 0 / L l 0) /
      (A 0 0 * L 0 0 * g 0 (K 0 0 / L 0 0))) := fun m => by
    have hne : (fun l => A l 0 * L l 0 * g l (K l 0 / L l 0) /
        (A 0 0 * L 0 0 * g 0 (K 0 0 / L 0 0))) m ≠ 0 := by
      simp only [hYe]; positivity
    simp only [Φ]
    have : DifferentiableAt ℝ (fun v : Fin 3 → ℝ => v m) (fun l => A l 0 * L l 0 *
        g l (K l 0 / L l 0) / (A 0 0 * L 0 0 * g 0 (K 0 0 / L 0 0))) :=
      (differentiable_apply m).differentiableAt
    exact (this.inv hne).pow 2
  have hr : ∀ m τ, p m τ * A m τ * g' m (K m τ / L m τ) = 1 := fun m τ => by
    rw [hkl]
    simp only [p, A, g']
    have hc : ac m * cs m / (cs m + kc m / lc m) ^ 2 = 1 := by
      fin_cases m <;> norm_num [hac, hlc, hkc, hcs]
    have := S0 τ; simp only [hS] at this
    have e : exp (pa m * τ) * exp (aa m * τ) = 1 := by
      rw [← exp_add, ← add_mul, hpa_aa, zero_mul, exp_zero]
    have hd : (cs m + kc m / lc m) ≠ 0 := by have := cs0 m; have := kc0 m; have := lc0 m;
                                              positivity
    calc 1 * exp (pa m * τ) / (2 + exp τ) ^ 2 * (ac m * exp (aa m * τ) * (2 + exp τ) ^ 2) *
          (cs m / (cs m + kc m / lc m) ^ 2)
        = (exp (pa m * τ) * exp (aa m * τ)) * (ac m * cs m / (cs m + kc m / lc m) ^ 2) := by
          field_simp
      _ = 1 := by rw [e, hc, one_mul]
  have hw : ∀ m τ, p m τ * A m τ * (g m (K m τ / L m τ) - g' m (K m τ / L m τ) *
      (K m τ / L m τ)) = 4 := fun m τ => by
    rw [hkl]
    simp only [p, A, g, g']
    have hc : ac m * (kc m / lc m / (cs m + kc m / lc m) - cs m / (cs m + kc m / lc m) ^ 2 *
        (kc m / lc m)) = 4 := by
      fin_cases m <;> norm_num [hac, hlc, hkc, hcs]
    have := S0 τ; simp only [hS] at this
    have e : exp (pa m * τ) * exp (aa m * τ) = 1 := by
      rw [← exp_add, ← add_mul, hpa_aa, zero_mul, exp_zero]
    calc 1 * exp (pa m * τ) / (2 + exp τ) ^ 2 * (ac m * exp (aa m * τ) * (2 + exp τ) ^ 2) *
          (kc m / lc m / (cs m + kc m / lc m) - cs m / (cs m + kc m / lc m) ^ 2 * (kc m / lc m))
        = (exp (pa m * τ) * exp (aa m * τ)) * (ac m * (kc m / lc m / (cs m + kc m / lc m) -
            cs m / (cs m + kc m / lc m) ^ 2 * (kc m / lc m))) := by
          field_simp
      _ = 4 := by rw [e, hc, one_mul]
  have dK : ∀ m, HasDerivAt (K m) (kc m * (3 * ea m - 2) / 27) 0 := fun m =>
    supplySide_ex_deriv_div (kc m) (ea m)
  have dL : ∀ m, HasDerivAt (L m) (lc m * (3 * ea m - 2) / 27) 0 := fun m =>
    supplySide_ex_deriv_div (lc m) (ea m)
  have dA : ∀ m, HasDerivAt (A m) (ac m * (9 * aa m + 6)) 0 := fun m =>
    supplySide_ex_deriv_mul (ac m) (aa m)
  have hbal : ac 0 * (9 * aa 0 + 6) / A 0 0 = ac 1 * (9 * aa 1 + 6) / A 1 0 := by
    simp only [A, hac, haa, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdeep : (∑ m, lc m * (3 * ea m - 2) / 27) / (∑ m, L m 0) <
      (∑ m, kc m * (3 * ea m - 2) / 27) / (∑ m, K m 0) := by
    simp only [K, L, Fin.sum_univ_three, hkc, hlc, hea]
    norm_num
  have hσ : g' 0 (K 0 0 / L 0 0) * (K 0 0 / L 0 0) / g 0 (K 0 0 / L 0 0) ≠
      g' 1 (K 1 0 / L 1 0) * (K 1 0 / L 1 0) / g 1 (K 1 0 / L 1 0) := by
    rw [hkl, hkl]
    simp only [g, g', hcs, hkc, hlc, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hy : ∀ m, HasDerivAt (fun τ => A m τ * L m τ * g m (K m τ / L m τ))
      (![0, 0, -1] m) 0 := fun m => by
    have e : (fun τ => A m τ * L m τ * g m (K m τ / L m τ)) = fun τ => exp ((aa m + ea m) * τ) :=
      funext (hYe m)
    rw [e]
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (aa m + ea m)).exp
    refine this.congr_deriv ?_
    simp only [id, mul_zero, exp_zero, mul_one]
    fin_cases m <;> norm_num [haa, hea]
  have := h 3 0 1 g g' g'' Φ K L A p (fun _ => 1) (fun _ => 4) 0 _ _ _ _ hg hg' pg pK pL pA pp hP
    hΦ hr hw dK dL dA hbal hdeep hσ hy
  apply this
  simp

/-- The aggregator of `proposition_20_6_printed_false`: `F(Y) = (1/Y₁ + 1/Y₂ + 1/Y₃)⁻¹` has constant
returns and `∂F/∂Y₁ = F²/Y₁²` (by symmetry the same for each coordinate), so along
`Y = (1, 1, e^{−t})` the prices `p_m = F²/Y_m²` are `(2+e^t)^{−2}`, `(2+e^t)^{−2}` and
`e^{2t}(2+e^t)^{−2}`,
as used there. -/
theorem supplySide_harmonic_partial {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    HasDerivAt (fun u => (1 / u + 1 / y + 1 / z)⁻¹) ((1 / x + 1 / y + 1 / z)⁻¹ ^ 2 / x ^ 2) x ∧
      ∀ c, 0 < c → (1 / (c * x) + 1 / (c * y) + 1 / (c * z))⁻¹ = c * (1 / x + 1 / y + 1 / z)⁻¹ := by
  have hS : 0 < 1 / x + 1 / y + 1 / z := by positivity
  refine ⟨?_, fun c hc => ?_⟩
  · have h1 : HasDerivAt (fun u => 1 / u + 1 / y + 1 / z) (-(1 / x ^ 2)) x := by
      have := ((hasDerivAt_inv hx.ne').add_const (1 / y)).add_const (1 / z)
      simpa [one_div] using this
    have := h1.inv hS.ne'
    refine this.congr_deriv ?_
    field_simp
  · field_simp

theorem supplySide_example_prices (τ : ℝ) :
    (1 / 1 + 1 / 1 + 1 / exp (-τ))⁻¹ ^ 2 / 1 ^ 2 = 1 * exp (0 * τ) / (2 + exp τ) ^ 2 ∧
      (1 / 1 + 1 / 1 + 1 / exp (-τ))⁻¹ ^ 2 / exp (-τ) ^ 2 = 1 * exp (2 * τ) / (2 + exp τ) ^ 2 := by
  have e : 1 / exp (-τ) = exp τ := by rw [exp_neg, one_div, inv_inv]
  rw [e]
  have : (0 : ℝ) < 2 + exp τ := by positivity
  constructor
  · rw [zero_mul, exp_zero]; field_simp; ring
  · rw [exp_neg, show 2 * τ = τ + τ by ring, exp_add]; field_simp; ring

/-- Acemoglu, Exercise 20.11, MS p. 846: "prove Proposition 20.6". As printed the proposition is
false (`proposition_20_6_printed_false`); the corrected statement is `proposition_20_6`. -/
theorem exercise_20_11 : ¬ proposition_20_6_printed := proposition_20_6_printed_false

end SupplySide

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Acemoglu–Guerrieri: the static equilibrium (Acemoglu §20.2.2, (20.34)–(20.57))

Acemoglu, *Introduction to Modern Economic Growth*, §20.2.2, MS pp. 825–830. Two intermediates
`Y₁ = A₁K₁^{α₁}L₁^{1−α₁}`, `Y₂ = A₂K₂^{α₂}L₂^{1−α₂}` with `α₁ < α₂` (20.37) are combined by the CES
aggregator (20.34) with elasticity `ε` and weight `γ`.

* The economy `AcemogluGuerrieri` and its standing assumptions `AcemogluGuerrieri.Valid`
  (instance `acemogluGuerrieri_example_valid`).
* (20.34) the aggregator `AcemogluGuerrieri.cesOutput`; (20.41) the intermediate prices are the
  partial derivatives of (20.34) (`equation_20_41`) and satisfy the numeraire condition
  (`equation_20_41_numeraire`).
* Exercise 20.12: the Cobb–Douglas marginal products (`acemogluGuerrieri_mpl`,
  `acemogluGuerrieri_mpk`) and (20.42)–(20.45) (`exercise_20_12`).
* (20.46)–(20.47): equivalent form of the allocation equations (`equation_20_46_47`), `λ > κ`
  (`acemogluGuerrieri_lam_gt`). Existence and uniqueness of the static equilibrium for every
  `K, L, A₁, A₂ > 0` (`acemogluGuerrieri_static_exists_unique`): in the coordinate
  `u = log(κ/(1−κ))` the equilibrium condition is `ψ(u) = T(K, L, A₁, A₂)` with `ψ` strictly
  increasing, `ψ′ = D/ε`, `D = 1 + (1−ε)(α₂−α₁)(κ−λ) > 0` (`acemogluGuerrieri_D_pos`); `ψ` is an
  order isomorphism of `ℝ` (`AcemogluGuerrieri.psiIso`), so the equilibrium share
  `AcemogluGuerrieri.kappa` is a differentiable function of the state.
* Proposition 20.7, (20.48)–(20.49): `equation_20_48`, `equation_20_49`, `proposition_20_7`.
* (20.50) `equation_20_50`; (20.51) `equation_20_51` together with the closed form
  `σ_K = α₁α₂/(α₁(1−κ)+α₂κ)`.
* Proposition 20.8: (20.52) `equation_20_52`; (20.53) corrected (`equation_20_53`: the derivative
  is positive iff `(α₂−α₁)(1−ε) > 0`; as printed "`< 0` iff" it is false,
  `equation_20_53_printed_false`); (20.54) `equation_20_54`; (20.55) `equation_20_55`;
  (20.56) with the book's `Ω` (`equation_20_56`); (20.57) corrected (`equation_20_57`; the
  printed sign `+Ω` is false, `equation_20_57_printed_false`); `proposition_20_8`.
* Exercise 20.13 (`exercise_20_13`, = Proposition 20.7).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set

section AcemogluGuerrieriStatic

/-- Acemoglu §20.2.2, MS pp. 826–827: the parameters of the Acemoglu–Guerrieri economy, the
capital elasticities `α₁, α₂` of (20.36), the weight `γ` and the elasticity of substitution `ε`
of the aggregator (20.34). -/
structure AcemogluGuerrieri where
  /-- capital elasticity of sector 1 -/
  α₁ : ℝ
  /-- capital elasticity of sector 2 -/
  α₂ : ℝ
  /-- weight of sector 1 in (20.34) -/
  γ : ℝ
  /-- elasticity of substitution between the two intermediates -/
  ε : ℝ

/-- The standing assumptions: `0 < α₁ < α₂ < 1` ((20.37)), `γ ∈ (0,1)`, `ε > 0`. -/
structure AcemogluGuerrieri.Valid (E : AcemogluGuerrieri) : Prop where
  α₁_pos : 0 < E.α₁
  α₁_lt_α₂ : E.α₁ < E.α₂
  α₂_lt_one : E.α₂ < 1
  γ_pos : 0 < E.γ
  γ_lt_one : E.γ < 1
  ε_pos : 0 < E.ε

namespace AcemogluGuerrieri

variable (E : AcemogluGuerrieri)

/-- The logistic function `σ(u) = 1/(1 + e^{−u})`. -/
noncomputable def logistic (u : ℝ) : ℝ := 1 / (1 + exp (-u))

/-- The exponent `(1 − ε)/ε` of (20.46). -/
noncomputable def β : ℝ := (1 - E.ε) / E.ε

/-- The constant `c = (α₁/α₂)((1−α₂)/(1−α₁))` of (20.47). -/
noncomputable def c : ℝ := E.α₁ * (1 - E.α₂) / (E.α₂ * (1 - E.α₁))

/-- `d = −log c > 0`: the shift between the coordinates of `κ` and `λ`. -/
noncomputable def d : ℝ := -log E.c

/-- The constant `(α₂/α₁)((1−γ)/γ)` of (20.46). -/
noncomputable def B : ℝ := E.α₂ * (1 - E.γ) / (E.α₁ * E.γ)

/-- (20.47): the labour share of sector 1 as a function of its capital share. -/
noncomputable def lam (κ : ℝ) : ℝ := (1 + E.c * ((1 - κ) / κ))⁻¹

/-- (20.36), sector 1 output with `K₁ = κK`, `L₁ = λL`. -/
noncomputable def Y₁ (A₁ K L κ l : ℝ) : ℝ := A₁ * (κ * K) ^ E.α₁ * (l * L) ^ (1 - E.α₁)

/-- (20.36), sector 2 output with `K₂ = (1−κ)K`, `L₂ = (1−λ)L`. -/
noncomputable def Y₂ (A₂ K L κ l : ℝ) : ℝ :=
  A₂ * ((1 - κ) * K) ^ E.α₂ * ((1 - l) * L) ^ (1 - E.α₂)

/-- (20.34): the CES aggregator `[γY₁^{(ε−1)/ε} + (1−γ)Y₂^{(ε−1)/ε}]^{ε/(ε−1)}`. -/
noncomputable def cesOutput (y₁ y₂ : ℝ) : ℝ :=
  (E.γ * y₁ ^ ((E.ε - 1) / E.ε) + (1 - E.γ) * y₂ ^ ((E.ε - 1) / E.ε)) ^ (E.ε / (E.ε - 1))

/-- (20.46)–(20.47): `κ ∈ (0,1)` is a static equilibrium capital share at `(K, L, A₁, A₂)`:
`κ = [1 + (α₂/α₁)((1−γ)/γ)(Y₁/Y₂)^{(1−ε)/ε}]⁻¹` with `λ` from (20.47). -/
def StaticEqm (K L A₁ A₂ κ : ℝ) : Prop :=
  0 < κ ∧ κ < 1 ∧
    κ = (1 + E.B * (E.Y₁ A₁ K L κ (E.lam κ) / E.Y₂ A₂ K L κ (E.lam κ)) ^ E.β)⁻¹

/-- The `(κ, λ)` part of `log(Y₁/Y₂)` in the coordinate `u`, `κ = σ(u)`, `λ = σ(u + d)`. -/
noncomputable def h (u : ℝ) : ℝ :=
  E.α₁ * log (logistic u) + (1 - E.α₁) * log (logistic (u + E.d)) -
    E.α₂ * log (1 - logistic u) - (1 - E.α₂) * log (1 - logistic (u + E.d))

/-- The derivative of `h`: `1 + (α₂ − α₁)(κ − λ)`. -/
noncomputable def h' (u : ℝ) : ℝ := 1 + (E.α₂ - E.α₁) * (logistic u - logistic (u + E.d))

/-- The equilibrium map: (20.46) reads `ψ(u) = T`. -/
noncomputable def ψ (u : ℝ) : ℝ := u + E.β * E.h u

/-- The derivative of `ψ`, equal to `D/ε`. -/
noncomputable def ψ' (u : ℝ) : ℝ := 1 + E.β * E.h' u

/-- The right side of (20.46) in the coordinate `u`:
`T = −log B − β(log A₁ − log A₂ + (α₁ − α₂)(log K − log L))`. -/
noncomputable def target (K L A₁ A₂ : ℝ) : ℝ :=
  -log E.B - E.β * (log A₁ - log A₂ + (E.α₁ - E.α₂) * (log K - log L))

/-- The denominator `D = 1 + (1 − ε)(α₂ − α₁)(κ − λ)` of Propositions 20.7–20.8. -/
noncomputable def D (κ l : ℝ) : ℝ := 1 + (1 - E.ε) * (E.α₂ - E.α₁) * (κ - l)

/-- (20.50) in terms of the allocation: `w/r = ((1−α₁)/α₁)(κK)/(λL)`. -/
noncomputable def wageRental (K L κ : ℝ) : ℝ := (1 - E.α₁) / E.α₁ * (κ * K) / (E.lam κ * L)

/-- The book's `Ω` in (20.56)–(20.57). -/
noncomputable def Ω (κ : ℝ) : ℝ :=
  (1 + E.α₁ / E.α₂ * (1 / κ - 1))⁻¹ - ((1 - E.α₁) / (1 - E.α₂) + E.α₁ / E.α₂ * (1 / κ - 1))⁻¹

/-- (20.51) in closed form: the aggregate capital share as a function of `κ`. -/
noncomputable def sigmaK (κ : ℝ) : ℝ := E.α₁ * E.α₂ / (E.α₁ * (1 - κ) + E.α₂ * κ)

end AcemogluGuerrieri

open AcemogluGuerrieri

/-- A concrete economy satisfying the standing assumptions. -/
theorem acemogluGuerrieri_example_valid :
    AcemogluGuerrieri.Valid ⟨1 / 3, 2 / 3, 1 / 2, 1 / 2⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

variable {E : AcemogluGuerrieri}

theorem acemogluGuerrieri_logistic_pos (u : ℝ) : 0 < logistic u := by
  unfold logistic; positivity

theorem acemogluGuerrieri_one_sub_logistic (u : ℝ) :
    1 - logistic u = exp (-u) / (1 + exp (-u)) := by
  unfold logistic
  have : 0 < 1 + exp (-u) := by positivity
  field_simp
  ring

theorem acemogluGuerrieri_logistic_lt_one (u : ℝ) : logistic u < 1 := by
  have h := acemogluGuerrieri_one_sub_logistic u
  have : 0 < exp (-u) / (1 + exp (-u)) := by positivity
  linarith

theorem acemogluGuerrieri_logistic_strictMono : StrictMono logistic := by
  intro x y hxy
  unfold logistic
  have h1 : exp (-y) < exp (-x) := exp_lt_exp.2 (by linarith)
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

/-- `(1 − σ(u))/σ(u) = e^{−u}`. -/
theorem acemogluGuerrieri_logistic_odds (u : ℝ) :
    (1 - logistic u) / logistic u = exp (-u) := by
  rw [acemogluGuerrieri_one_sub_logistic]
  unfold logistic
  have : 0 < 1 + exp (-u) := by positivity
  field_simp

/-- Every `κ ∈ (0,1)` is `σ(log(κ/(1−κ)))`. -/
theorem acemogluGuerrieri_logistic_logit {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    logistic (log (κ / (1 - κ))) = κ := by
  unfold logistic
  have h1' : 0 < 1 - κ := by linarith
  rw [← log_inv, exp_log (by positivity), inv_div]
  field_simp
  ring

theorem acemogluGuerrieri_hasDerivAt_log_logistic (u : ℝ) :
    HasDerivAt (fun v => log (logistic v)) (1 - logistic u) u := by
  have e : (fun v => log (logistic v)) = fun v => -log (1 + exp (-v)) := by
    funext v
    unfold logistic
    rw [one_div, log_inv]
  rw [e, acemogluGuerrieri_one_sub_logistic]
  have hp : (1 + exp (-u)) ≠ 0 := by positivity
  have h := (((hasDerivAt_neg u).exp).const_add 1).log hp
  convert h.neg using 1
  ring

theorem acemogluGuerrieri_hasDerivAt_log_one_sub_logistic (u : ℝ) :
    HasDerivAt (fun v => log (1 - logistic v)) (-logistic u) u := by
  have e : (fun v => log (1 - logistic v)) = fun v => -v - log (1 + exp (-v)) := by
    funext v
    rw [acemogluGuerrieri_one_sub_logistic, log_div (by positivity) (by positivity), log_exp]
  rw [e]
  have hp : (1 + exp (-u)) ≠ 0 := by positivity
  have h := (hasDerivAt_neg u).sub ((((hasDerivAt_neg u).exp).const_add 1).log hp)
  convert h using 1
  unfold logistic
  field_simp
  ring

theorem acemogluGuerrieri_c_pos (hv : E.Valid) : 0 < E.c := by
  have := hv.α₁_pos; have := hv.α₁_lt_α₂; have := hv.α₂_lt_one
  unfold c
  apply div_pos <;> apply mul_pos <;> linarith

theorem acemogluGuerrieri_c_lt_one (hv : E.Valid) : E.c < 1 := by
  have := hv.α₁_pos; have := hv.α₁_lt_α₂; have := hv.α₂_lt_one
  unfold c
  rw [div_lt_one (by apply mul_pos <;> linarith)]
  nlinarith

theorem acemogluGuerrieri_d_pos (hv : E.Valid) : 0 < E.d := by
  unfold d
  have := log_neg (acemogluGuerrieri_c_pos hv) (acemogluGuerrieri_c_lt_one hv)
  linarith

theorem acemogluGuerrieri_B_pos (hv : E.Valid) : 0 < E.B := by
  have := hv.α₁_pos; have := hv.α₁_lt_α₂; have := hv.γ_pos; have := hv.γ_lt_one
  unfold B
  apply div_pos <;> apply mul_pos <;> linarith

/-- (20.47) in the coordinate `u`: `λ(σ(u)) = σ(u + d)`. -/
theorem acemogluGuerrieri_lam_logistic (hv : E.Valid) (u : ℝ) :
    E.lam (logistic u) = logistic (u + E.d) := by
  unfold lam
  rw [acemogluGuerrieri_logistic_odds]
  unfold logistic d
  rw [neg_add, neg_neg, exp_add, exp_log (acemogluGuerrieri_c_pos hv)]
  field_simp

/-- `λ > κ` for `κ ∈ (0,1)` (since `α₁ < α₂`), MS p. 828. -/
theorem acemogluGuerrieri_lam_gt (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    κ < E.lam κ := by
  rw [← acemogluGuerrieri_logistic_logit h0 h1, acemogluGuerrieri_lam_logistic hv]
  exact acemogluGuerrieri_logistic_strictMono (by linarith [acemogluGuerrieri_d_pos hv])

theorem acemogluGuerrieri_lam_pos (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    0 < E.lam κ := by
  rw [← acemogluGuerrieri_logistic_logit h0 h1, acemogluGuerrieri_lam_logistic hv]
  exact acemogluGuerrieri_logistic_pos _

theorem acemogluGuerrieri_lam_lt_one (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    E.lam κ < 1 := by
  rw [← acemogluGuerrieri_logistic_logit h0 h1, acemogluGuerrieri_lam_logistic hv]
  exact acemogluGuerrieri_logistic_lt_one _

/-- `D = 1 + (1 − ε)(α₂ − α₁)(κ − λ) > 0` for every `κ ∈ (0,1)` with `λ = λ(κ)`. -/
theorem acemogluGuerrieri_D_pos (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    0 < E.D κ (E.lam κ) := by
  have hl := acemogluGuerrieri_lam_gt hv h0 h1
  have hl1 := acemogluGuerrieri_lam_lt_one hv h0 h1
  have := hv.α₁_pos; have := hv.α₁_lt_α₂; have := hv.α₂_lt_one; have := hv.ε_pos
  unfold D
  rcases le_or_gt E.ε 1 with he | he
  · have h2 : (1 - E.ε) * (E.α₂ - E.α₁) * (κ - E.lam κ) ≥ -((E.α₂ - E.α₁) * 1) := by
      have h3 : 0 ≤ 1 - E.ε := by linarith
      have h4 : 1 - E.ε ≤ 1 := by linarith
      nlinarith [mul_nonneg h3 (by linarith : (0:ℝ) ≤ E.α₂ - E.α₁)]
    nlinarith
  · have : 0 < (E.ε - 1) * (E.α₂ - E.α₁) * (E.lam κ - κ) := by
      apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith

theorem acemogluGuerrieri_hasDerivAt_h (u : ℝ) : HasDerivAt E.h (E.h' u) u := by
  have hs : HasDerivAt (fun v => v + E.d) 1 u := (hasDerivAt_id u).add_const _
  have h1 := acemogluGuerrieri_hasDerivAt_log_logistic u
  have h2 := (acemogluGuerrieri_hasDerivAt_log_logistic (u + E.d)).comp u hs
  have h3 := acemogluGuerrieri_hasDerivAt_log_one_sub_logistic u
  have h4 := (acemogluGuerrieri_hasDerivAt_log_one_sub_logistic (u + E.d)).comp u hs
  have hh := (((h1.const_mul E.α₁).add (h2.const_mul (1 - E.α₁))).sub
    (h3.const_mul E.α₂)).sub (h4.const_mul (1 - E.α₂))
  unfold AcemogluGuerrieri.h AcemogluGuerrieri.h'
  convert hh using 1
  · funext v
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_def]
  · ring

theorem acemogluGuerrieri_hasDerivAt_ψ (u : ℝ) : HasDerivAt E.ψ (E.ψ' u) u := by
  unfold ψ ψ'
  exact (hasDerivAt_id u).add ((acemogluGuerrieri_hasDerivAt_h u).const_mul E.β)

/-- `ψ′ = D/ε` at `κ = σ(u)`, `λ = σ(u+d)`. -/
theorem acemogluGuerrieri_ψ'_eq (hv : E.Valid) (u : ℝ) :
    E.ψ' u = E.D (logistic u) (logistic (u + E.d)) / E.ε := by
  have := hv.ε_pos
  unfold ψ' β h' D
  field_simp
  ring

/-- `ψ′ ≥ min 1 (1/ε) > 0`. -/
theorem acemogluGuerrieri_ψ'_ge (hv : E.Valid) (u : ℝ) : min 1 (1 / E.ε) ≤ E.ψ' u := by
  have he := hv.ε_pos
  have hd := acemogluGuerrieri_d_pos hv
  have hlt : logistic u < logistic (u + E.d) :=
    acemogluGuerrieri_logistic_strictMono (by linarith)
  have h0 := acemogluGuerrieri_logistic_pos u
  have h1 := acemogluGuerrieri_logistic_lt_one (u + E.d)
  have := hv.α₁_lt_α₂; have := hv.α₁_pos; have := hv.α₂_lt_one
  have hh1 : E.h' u ≤ 1 := by
    unfold h'; nlinarith
  have hh0 : 0 ≤ E.h' u := by
    unfold h'; nlinarith
  unfold ψ'
  rcases le_or_gt E.ε 1 with hle | hlt'
  · have : 0 ≤ E.β := by unfold β; apply div_nonneg <;> linarith
    have : 0 ≤ E.β * E.h' u := mul_nonneg this hh0
    exact (min_le_left _ _).trans (by linarith)
  · have hb : E.β = 1 / E.ε - 1 := by unfold β; field_simp
    have hb0 : E.β < 0 := by
      unfold β; exact div_neg_of_neg_of_pos (by linarith) he
    refine (min_le_right _ _).trans ?_
    rw [hb] at hb0 ⊢
    nlinarith

theorem acemogluGuerrieri_ψ'_pos (hv : E.Valid) (u : ℝ) : 0 < E.ψ' u :=
  lt_of_lt_of_le (lt_min one_pos (one_div_pos.2 hv.ε_pos)) (acemogluGuerrieri_ψ'_ge hv u)

theorem acemogluGuerrieri_ψ_strictMono (hv : E.Valid) : StrictMono E.ψ :=
  strictMono_of_hasDerivAt_pos acemogluGuerrieri_hasDerivAt_ψ (acemogluGuerrieri_ψ'_pos hv)

theorem acemogluGuerrieri_ψ_surjective (hv : E.Valid) : Function.Surjective E.ψ := by
  set m := min 1 (1 / E.ε)
  have hm : 0 < m := lt_min one_pos (one_div_pos.2 hv.ε_pos)
  have hmono : Monotone (fun u => E.ψ u - m * u) := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun u => E.ψ' u - m) (fun u => ?_) ?_
    · exact (acemogluGuerrieri_hasDerivAt_ψ u).sub ((hasDerivAt_id u).const_mul m |>.congr_deriv
        (by simp))
    · intro u; simp only [Pi.zero_apply, sub_nonneg]; exact acemogluGuerrieri_ψ'_ge hv u
  have hcont : Continuous E.ψ := continuous_iff_continuousAt.2 fun u =>
    (acemogluGuerrieri_hasDerivAt_ψ u).continuousAt
  intro y
  set a := (y - E.ψ 0) / m
  have hup : y ≤ E.ψ (|a|) := by
    have := hmono (abs_nonneg a)
    simp only [mul_zero, sub_zero] at this
    have ha : a ≤ |a| := le_abs_self a
    have : y - E.ψ 0 = m * a := by unfold a; field_simp
    nlinarith
  have hlo : E.ψ (-|a|) ≤ y := by
    have := hmono (neg_nonpos.2 (abs_nonneg a))
    simp only [mul_zero, sub_zero] at this
    have ha : -|a| ≤ a := neg_abs_le a
    have : y - E.ψ 0 = m * a := by unfold a; field_simp
    nlinarith
  exact intermediate_value_univ (-|a|) (|a|) hcont ⟨hlo, hup⟩

namespace AcemogluGuerrieri

/-- `ψ` as an order isomorphism of `ℝ`. -/
noncomputable def psiIso (hv : E.Valid) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective E.ψ (acemogluGuerrieri_ψ_strictMono hv)
    (acemogluGuerrieri_ψ_surjective hv)

/-- The equilibrium coordinate `u* = ψ⁻¹(T(K, L, A₁, A₂))`. -/
noncomputable def uStar (hv : E.Valid) (K L A₁ A₂ : ℝ) : ℝ :=
  (E.psiIso hv).symm (E.target K L A₁ A₂)

/-- The equilibrium capital share of sector 1, `κ = σ(u*)`. -/
noncomputable def kappa (hv : E.Valid) (K L A₁ A₂ : ℝ) : ℝ := logistic (E.uStar hv K L A₁ A₂)

end AcemogluGuerrieri

theorem acemogluGuerrieri_ψ_uStar (hv : E.Valid) (K L A₁ A₂ : ℝ) :
    E.ψ (E.uStar hv K L A₁ A₂) = E.target K L A₁ A₂ :=
  (E.psiIso hv).apply_symm_apply _

/-- `log(Y₁/Y₂) = log A₁ − log A₂ + (α₁ − α₂)(log K − log L) + h(u)` at `κ = σ(u)`. -/
theorem acemogluGuerrieri_log_ratio (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (u : ℝ) :
    log (E.Y₁ A₁ K L (logistic u) (E.lam (logistic u)) /
        E.Y₂ A₂ K L (logistic u) (E.lam (logistic u))) =
      log A₁ - log A₂ + (E.α₁ - E.α₂) * (log K - log L) + E.h u := by
  rw [acemogluGuerrieri_lam_logistic hv]
  have k0 := acemogluGuerrieri_logistic_pos u
  have k1 : 0 < 1 - logistic u := by linarith [acemogluGuerrieri_logistic_lt_one u]
  have l0 := acemogluGuerrieri_logistic_pos (u + E.d)
  have l1 : 0 < 1 - logistic (u + E.d) := by
    linarith [acemogluGuerrieri_logistic_lt_one (u + E.d)]
  unfold Y₁ Y₂ h
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity), log_rpow (by positivity),
    log_rpow (by positivity), log_rpow (by positivity), log_mul k0.ne' hK.ne',
    log_mul l0.ne' hL.ne', log_mul k1.ne' hK.ne', log_mul l1.ne' hL.ne']
  ring

/-- (20.46)–(20.47) in the coordinate `u`: `σ(u)` is a static equilibrium iff `ψ(u) = T`. -/
theorem acemogluGuerrieri_staticEqm_iff (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (u : ℝ) :
    E.StaticEqm K L A₁ A₂ (logistic u) ↔ E.ψ u = E.target K L A₁ A₂ := by
  have hB := acemogluGuerrieri_B_pos hv
  have k0 := acemogluGuerrieri_logistic_pos u
  have hk1 := acemogluGuerrieri_logistic_lt_one u
  set X := E.Y₁ A₁ K L (logistic u) (E.lam (logistic u)) /
    E.Y₂ A₂ K L (logistic u) (E.lam (logistic u)) with hX
  have hXpos : 0 < X := by
    rw [hX, acemogluGuerrieri_lam_logistic hv]
    have l0 := acemogluGuerrieri_logistic_pos (u + E.d)
    have k1 : 0 < 1 - logistic u := by linarith
    have l1 : 0 < 1 - logistic (u + E.d) := by
      linarith [acemogluGuerrieri_logistic_lt_one (u + E.d)]
    unfold Y₁ Y₂; positivity
  have hlog := acemogluGuerrieri_log_ratio hv hK hL hA₁ hA₂ u
  rw [← hX] at hlog
  have key : logistic u = (1 + E.B * X ^ E.β)⁻¹ ↔ exp (-u) = E.B * X ^ E.β := by
    rw [← acemogluGuerrieri_logistic_odds]
    constructor
    · intro h; rw [h]; field_simp; ring
    · intro h
      have hq : 0 < E.B * X ^ E.β := by positivity
      rw [← h]
      have := k0.ne'
      field_simp
      ring
  unfold StaticEqm
  rw [← hX]
  simp only [k0, hk1, true_and]
  rw [key]
  have hBX : 0 < E.B * X ^ E.β := by positivity
  constructor
  · intro h
    have := congrArg log h
    rw [log_exp, log_mul hB.ne' (rpow_pos_of_pos hXpos _).ne', log_rpow hXpos, hlog] at this
    unfold ψ target
    linarith
  · intro h
    rw [← exp_log hBX, log_mul hB.ne' (rpow_pos_of_pos hXpos _).ne', log_rpow hXpos, hlog]
    congr 1
    unfold ψ target at h
    linarith

/-- Existence and uniqueness of the static equilibrium (MS pp. 827–828): for all `K, L, A₁,
A₂ > 0`, `κ = AcemogluGuerrieri.kappa` solves (20.46)–(20.47), and it is the only solution in
`(0,1)`. -/
theorem acemogluGuerrieri_static_exists_unique (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K)
    (hL : 0 < L) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    E.StaticEqm K L A₁ A₂ (E.kappa hv K L A₁ A₂) ∧
      ∀ κ, E.StaticEqm K L A₁ A₂ κ → κ = E.kappa hv K L A₁ A₂ := by
  refine ⟨(acemogluGuerrieri_staticEqm_iff hv hK hL hA₁ hA₂ _).2
    (acemogluGuerrieri_ψ_uStar hv K L A₁ A₂), fun κ hκ => ?_⟩
  have h0 := hκ.1; have h1 := hκ.2.1
  rw [← acemogluGuerrieri_logistic_logit h0 h1] at hκ ⊢
  have := (acemogluGuerrieri_staticEqm_iff hv hK hL hA₁ hA₂ _).1 hκ
  unfold kappa uStar
  congr 1
  rw [← this]
  exact ((E.psiIso hv).symm_apply_apply _).symm

theorem acemogluGuerrieri_kappa_pos (hv : E.Valid) (K L A₁ A₂ : ℝ) :
    0 < E.kappa hv K L A₁ A₂ := acemogluGuerrieri_logistic_pos _

theorem acemogluGuerrieri_kappa_lt_one (hv : E.Valid) (K L A₁ A₂ : ℝ) :
    E.kappa hv K L A₁ A₂ < 1 := acemogluGuerrieri_logistic_lt_one _

/-- The equilibrium coordinate is differentiable along any differentiable path of the target. -/
theorem acemogluGuerrieri_hasDerivAt_symm (hv : E.Valid) {T : ℝ → ℝ} {T' x : ℝ}
    (hT : HasDerivAt T T' x) :
    HasDerivAt (fun y => (E.psiIso hv).symm (T y))
      (T' / E.ψ' ((E.psiIso hv).symm (T x))) x := by
  have hinv : HasDerivAt (fun y => (E.psiIso hv).symm y)
      (E.ψ' ((E.psiIso hv).symm (T x)))⁻¹ (T x) := by
    refine HasDerivAt.of_local_left_inverse ((E.psiIso hv).symm.continuous.continuousAt)
      ?_ (acemogluGuerrieri_ψ'_pos hv _).ne' (Eventually.of_forall fun y =>
        (E.psiIso hv).apply_symm_apply y)
    exact acemogluGuerrieri_hasDerivAt_ψ _
  exact (hinv.comp x hT).congr_deriv (by rw [div_eq_mul_inv, mul_comm])

/-- The comparative-statics engine: along `y ↦ T(y)` with `T′ = s`, `log κ` moves at rate
`(1 − κ)s/ψ′` and `log λ` at rate `(1 − λ)s/ψ′`. -/
theorem acemogluGuerrieri_hasDerivAt_log_kappa_lam (hv : E.Valid) {T : ℝ → ℝ} {s x : ℝ}
    (hT : HasDerivAt T s x) :
    HasDerivAt (fun y => log (logistic ((E.psiIso hv).symm (T y))))
        ((1 - logistic ((E.psiIso hv).symm (T x))) * (s / E.ψ' ((E.psiIso hv).symm (T x)))) x ∧
      HasDerivAt (fun y => log (logistic ((E.psiIso hv).symm (T y) + E.d)))
        ((1 - logistic ((E.psiIso hv).symm (T x) + E.d)) *
          (s / E.ψ' ((E.psiIso hv).symm (T x)))) x := by
  have hu := acemogluGuerrieri_hasDerivAt_symm hv hT
  constructor
  · exact (acemogluGuerrieri_hasDerivAt_log_logistic _).comp x hu
  · have := (acemogluGuerrieri_hasDerivAt_log_logistic _).comp x (hu.add_const E.d)
    exact this

/-- `β ε = 1 − ε`. -/
theorem acemogluGuerrieri_β_mul_ε (hv : E.Valid) : E.β * E.ε = 1 - E.ε := by
  unfold β; field_simp [hv.ε_pos.ne']

/-- The comparative-statics engine in the book's form: if the target moves at rate `s` then
`d log κ = (1 − κ) s ε / D` and `d log λ = (1 − λ) s ε / D`. -/
theorem acemogluGuerrieri_log_kappa_deriv (hv : E.Valid) {T : ℝ → ℝ} {s x K L A₁ A₂ : ℝ}
    (hT : HasDerivAt T s x) (hTx : T x = E.target K L A₁ A₂) :
    HasDerivAt (fun y => log (logistic ((E.psiIso hv).symm (T y))))
        ((1 - E.kappa hv K L A₁ A₂) * s * E.ε /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) x ∧
      HasDerivAt (fun y => log (E.lam (logistic ((E.psiIso hv).symm (T y)))))
        ((1 - E.lam (E.kappa hv K L A₁ A₂)) * s * E.ε /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) x := by
  obtain ⟨h1, h2⟩ := acemogluGuerrieri_hasDerivAt_log_kappa_lam hv hT
  have hu : (E.psiIso hv).symm (T x) = E.uStar hv K L A₁ A₂ := by rw [hTx]; rfl
  have hk : logistic (E.uStar hv K L A₁ A₂) = E.kappa hv K L A₁ A₂ := rfl
  have hl : logistic (E.uStar hv K L A₁ A₂ + E.d) = E.lam (E.kappa hv K L A₁ A₂) := by
    rw [← hk, acemogluGuerrieri_lam_logistic hv]
  rw [hu, acemogluGuerrieri_ψ'_eq hv, hk, hl] at h1 h2
  have hD := acemogluGuerrieri_D_pos hv (acemogluGuerrieri_kappa_pos hv K L A₁ A₂)
    (acemogluGuerrieri_kappa_lt_one hv K L A₁ A₂)
  have he := hv.ε_pos
  constructor
  · convert h1 using 1
    field_simp
  · have e : (fun y => log (E.lam (logistic ((E.psiIso hv).symm (T y))))) =
        fun y => log (logistic ((E.psiIso hv).symm (T y) + E.d)) := by
      funext y; rw [acemogluGuerrieri_lam_logistic hv]
    rw [e]
    convert h2 using 1
    field_simp

theorem acemogluGuerrieri_target_K (L A₁ A₂ x : ℝ) :
    HasDerivAt (fun y => E.target (exp y) L A₁ A₂) (-E.β * (E.α₁ - E.α₂)) x := by
  have e : (fun y => E.target (exp y) L A₁ A₂) = fun y =>
      -log E.B - E.β * (log A₁ - log A₂ + (E.α₁ - E.α₂) * (y - log L)) := by
    funext y; unfold target; rw [log_exp]
  rw [e]
  have := (((hasDerivAt_id x).sub_const (log L)).const_mul (E.α₁ - E.α₂)).const_add
    (log A₁ - log A₂) |>.const_mul E.β |>.const_sub (-log E.B)
  exact this.congr_deriv (by ring)

theorem acemogluGuerrieri_target_L (K A₁ A₂ x : ℝ) :
    HasDerivAt (fun y => E.target K (exp y) A₁ A₂) (E.β * (E.α₁ - E.α₂)) x := by
  have e : (fun y => E.target K (exp y) A₁ A₂) = fun y =>
      -log E.B - E.β * (log A₁ - log A₂ + (E.α₁ - E.α₂) * (log K - y)) := by
    funext y; unfold target; rw [log_exp]
  rw [e]
  have := (((hasDerivAt_id x).const_sub (log K)).const_mul (E.α₁ - E.α₂)).const_add
    (log A₁ - log A₂) |>.const_mul E.β |>.const_sub (-log E.B)
  exact this.congr_deriv (by ring)

theorem acemogluGuerrieri_target_A₁ (K L A₂ x : ℝ) :
    HasDerivAt (fun y => E.target K L (exp y) A₂) (-E.β) x := by
  have e : (fun y => E.target K L (exp y) A₂) = fun y =>
      -log E.B - E.β * (y - log A₂ + (E.α₁ - E.α₂) * (log K - log L)) := by
    funext y; unfold target; rw [log_exp]
  rw [e]
  have := (((hasDerivAt_id x).sub_const (log A₂)).add_const
    ((E.α₁ - E.α₂) * (log K - log L))).const_mul E.β |>.const_sub (-log E.B)
  exact this.congr_deriv (by ring)

theorem acemogluGuerrieri_target_A₂ (K L A₁ x : ℝ) :
    HasDerivAt (fun y => E.target K L A₁ (exp y)) E.β x := by
  have e : (fun y => E.target K L A₁ (exp y)) = fun y =>
      -log E.B - E.β * (log A₁ - y + (E.α₁ - E.α₂) * (log K - log L)) := by
    funext y; unfold target; rw [log_exp]
  rw [e]
  have := (((hasDerivAt_id x).const_sub (log A₁)).add_const
    ((E.α₁ - E.α₂) * (log K - log L))).const_mul E.β |>.const_sub (-log E.B)
  exact this.congr_deriv (by ring)

/-- Acemoglu, (20.48), MS p. 828: `d log κ/d log K = −d log κ/d log L =
(1 − ε)(α₂ − α₁)(1 − κ)/D`, positive iff `(α₂ − α₁)(1 − ε) > 0`. -/
theorem equation_20_48 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun x => log (E.kappa hv (exp x) L A₁ A₂))
        ((1 - E.ε) * (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log K) ∧
      HasDerivAt (fun x => log (E.kappa hv K (exp x) A₁ A₂))
        (-((1 - E.ε) * (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)))) (log L) ∧
      (0 < (1 - E.ε) * (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) ↔
        0 < (E.α₂ - E.α₁) * (1 - E.ε)) := by
  have hb := acemogluGuerrieri_β_mul_ε hv
  have k0 := acemogluGuerrieri_kappa_pos hv K L A₁ A₂
  have k1 := acemogluGuerrieri_kappa_lt_one hv K L A₁ A₂
  have hD := acemogluGuerrieri_D_pos hv k0 k1
  refine ⟨?_, ?_, ?_⟩
  · have := (acemogluGuerrieri_log_kappa_deriv hv (acemogluGuerrieri_target_K L A₁ A₂ (log K))
      (by rw [exp_log hK])).1
    refine this.congr_deriv ?_
    congr 1
    linear_combination (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) * hb
  · have := (acemogluGuerrieri_log_kappa_deriv hv (acemogluGuerrieri_target_L K A₁ A₂ (log L))
      (by rw [exp_log hL])).1
    refine this.congr_deriv ?_
    rw [← neg_div]
    congr 1
    linear_combination (E.α₁ - E.α₂) * (1 - E.kappa hv K L A₁ A₂) * hb
  · rw [div_pos_iff_of_pos_right hD]
    constructor
    · intro h
      have : 0 < 1 - E.kappa hv K L A₁ A₂ := by linarith
      have := pos_of_mul_pos_left (a := (1 - E.ε) * (E.α₂ - E.α₁)) h this.le
      linarith
    · intro h
      have : 0 < 1 - E.kappa hv K L A₁ A₂ := by linarith
      nlinarith

/-- Acemoglu, (20.49), MS p. 828: `d log κ/d log A₂ = −d log κ/d log A₁ = (1 − ε)(1 − κ)/D`,
positive iff `ε < 1`. -/
theorem equation_20_49 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    HasDerivAt (fun x => log (E.kappa hv K L A₁ (exp x)))
        ((1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log A₂) ∧
      HasDerivAt (fun x => log (E.kappa hv K L (exp x) A₂))
        (-((1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)))) (log A₁) ∧
      (0 < (1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) ↔ E.ε < 1) := by
  have hb := acemogluGuerrieri_β_mul_ε hv
  have k0 := acemogluGuerrieri_kappa_pos hv K L A₁ A₂
  have k1 := acemogluGuerrieri_kappa_lt_one hv K L A₁ A₂
  have hD := acemogluGuerrieri_D_pos hv k0 k1
  refine ⟨?_, ?_, ?_⟩
  · have := (acemogluGuerrieri_log_kappa_deriv hv (acemogluGuerrieri_target_A₂ K L A₁ (log A₂))
      (by rw [exp_log hA₂])).1
    refine this.congr_deriv ?_
    congr 1
    linear_combination (1 - E.kappa hv K L A₁ A₂) * hb
  · have := (acemogluGuerrieri_log_kappa_deriv hv (acemogluGuerrieri_target_A₁ K L A₂ (log A₁))
      (by rw [exp_log hA₁])).1
    refine this.congr_deriv ?_
    rw [← neg_div]
    congr 1
    linear_combination -(1 - E.kappa hv K L A₁ A₂) * hb
  · rw [div_pos_iff_of_pos_right hD]
    have : 0 < 1 - E.kappa hv K L A₁ A₂ := by linarith
    constructor
    · intro h
      have := pos_of_mul_pos_left (a := 1 - E.ε) h this.le
      linarith
    · intro h
      exact mul_pos (by linarith) this

/-- Acemoglu, Proposition 20.7, MS p. 828: (20.48) and (20.49). -/
theorem proposition_20_7 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    (HasDerivAt (fun x => log (E.kappa hv (exp x) L A₁ A₂))
        ((1 - E.ε) * (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log K) ∧
      HasDerivAt (fun x => log (E.kappa hv K (exp x) A₁ A₂))
        (-((1 - E.ε) * (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)))) (log L) ∧
      (0 < (1 - E.ε) * (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) ↔
        0 < (E.α₂ - E.α₁) * (1 - E.ε))) ∧
    (HasDerivAt (fun x => log (E.kappa hv K L A₁ (exp x)))
        ((1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log A₂) ∧
      HasDerivAt (fun x => log (E.kappa hv K L (exp x) A₂))
        (-((1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)))) (log A₁) ∧
      (0 < (1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) ↔ E.ε < 1)) :=
  ⟨equation_20_48 hv hK hL, equation_20_49 hv hA₁ hA₂⟩

/-- Acemoglu, Exercise 20.13, MS p. 846: prove Proposition 20.7. -/
theorem exercise_20_13 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    HasDerivAt (fun x => log (E.kappa hv (exp x) L A₁ A₂))
        ((1 - E.ε) * (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log K) ∧
      HasDerivAt (fun x => log (E.kappa hv K L A₁ (exp x)))
        ((1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log A₂) :=
  ⟨(proposition_20_7 hv hK hL hA₁ hA₂).1.1, (proposition_20_7 hv hK hL hA₁ hA₂).2.1⟩

/-- Two positive reals with equal logarithms are equal. -/
theorem acemogluGuerrieri_eq_of_log_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : log a = log b) :
    a = b := by
  rw [← exp_log ha, ← exp_log hb, h]

theorem acemogluGuerrieri_S_pos (hv : E.Valid) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h2 : 0 < y₂) :
    0 < E.γ * y₁ ^ ((E.ε - 1) / E.ε) + (1 - E.γ) * y₂ ^ ((E.ε - 1) / E.ε) := by
  have := hv.γ_pos; have := hv.γ_lt_one
  have : 0 < 1 - E.γ := by linarith
  positivity

theorem acemogluGuerrieri_cesOutput_pos (hv : E.Valid) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h2 : 0 < y₂) :
    0 < E.cesOutput y₁ y₂ :=
  rpow_pos_of_pos (acemogluGuerrieri_S_pos hv h1 h2) _

/-- `Y^{(ε−1)/ε} = γY₁^{(ε−1)/ε} + (1−γ)Y₂^{(ε−1)/ε}` for the aggregator (20.34). -/
theorem acemogluGuerrieri_cesOutput_rpow (hv : E.Valid) (hε : E.ε ≠ 1) {y₁ y₂ : ℝ}
    (h1 : 0 < y₁) (h2 : 0 < y₂) :
    E.cesOutput y₁ y₂ ^ ((E.ε - 1) / E.ε) =
      E.γ * y₁ ^ ((E.ε - 1) / E.ε) + (1 - E.γ) * y₂ ^ ((E.ε - 1) / E.ε) := by
  have hS := acemogluGuerrieri_S_pos hv h1 h2
  have he := hv.ε_pos
  have he1 : E.ε - 1 ≠ 0 := sub_ne_zero.2 hε
  unfold cesOutput
  rw [← rpow_mul hS.le]
  have : E.ε / (E.ε - 1) * ((E.ε - 1) / E.ε) = 1 := by field_simp
  rw [this, rpow_one]

/-- Acemoglu, (20.41), MS p. 827: with the final good as numeraire, the intermediate prices are
the marginal products of (20.34), `p₁ = γ(Y₁/Y)^{−1/ε}` and `p₂ = (1−γ)(Y₂/Y)^{−1/ε}` (`ε ≠ 1`). -/
theorem equation_20_41 (hv : E.Valid) (hε : E.ε ≠ 1) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h2 : 0 < y₂) :
    HasDerivAt (fun y => E.cesOutput y y₂) (E.γ * (y₁ / E.cesOutput y₁ y₂) ^ (-1 / E.ε)) y₁ ∧
      HasDerivAt (fun y => E.cesOutput y₁ y)
        ((1 - E.γ) * (y₂ / E.cesOutput y₁ y₂) ^ (-1 / E.ε)) y₂ := by
  have he := hv.ε_pos
  have he1 : E.ε - 1 ≠ 0 := sub_ne_zero.2 hε
  have hγ := hv.γ_pos
  have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have hS := acemogluGuerrieri_S_pos hv h1 h2
  have hY := acemogluGuerrieri_cesOutput_pos hv h1 h2
  set r := (E.ε - 1) / E.ε with hr
  set S := E.γ * y₁ ^ r + (1 - E.γ) * y₂ ^ r with hSdef
  have hlogY : log (E.cesOutput y₁ y₂) = E.ε / (E.ε - 1) * log S := by
    unfold cesOutput; rw [log_rpow hS]
  constructor
  · have hd := (((hasDerivAt_rpow_const (p := r) (Or.inl h1.ne')).const_mul E.γ).add_const
      ((1 - E.γ) * y₂ ^ r)).rpow_const (p := E.ε / (E.ε - 1)) (Or.inl hS.ne')
    refine hd.congr_deriv ?_
    have hpos : 0 < E.γ * (r * y₁ ^ (r - 1)) * (E.ε / (E.ε - 1)) * S ^ (E.ε / (E.ε - 1) - 1) := by
      have : 0 < r * (E.ε / (E.ε - 1)) := by
        rw [hr]; field_simp; norm_num
      have h3 : E.γ * (r * y₁ ^ (r - 1)) * (E.ε / (E.ε - 1)) * S ^ (E.ε / (E.ε - 1) - 1) =
          E.γ * (r * (E.ε / (E.ε - 1))) * y₁ ^ (r - 1) * S ^ (E.ε / (E.ε - 1) - 1) := by ring
      rw [h3]; positivity
    apply acemogluGuerrieri_eq_of_log_eq hpos (by positivity)
    have hrr : r * (E.ε / (E.ε - 1)) = 1 := by rw [hr]; field_simp
    have h3 : E.γ * (r * y₁ ^ (r - 1)) * (E.ε / (E.ε - 1)) * S ^ (E.ε / (E.ε - 1) - 1) =
        E.γ * y₁ ^ (r - 1) * S ^ (E.ε / (E.ε - 1) - 1) := by
      rw [show E.γ * (r * y₁ ^ (r - 1)) * (E.ε / (E.ε - 1)) * S ^ (E.ε / (E.ε - 1) - 1) =
        E.γ * (r * (E.ε / (E.ε - 1))) * y₁ ^ (r - 1) * S ^ (E.ε / (E.ε - 1) - 1) by ring, hrr,
        mul_one]
    rw [h3, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow h1, log_rpow hS, log_mul hγ.ne' (by positivity), log_rpow (by positivity),
      log_div h1.ne' hY.ne', hlogY, hr]
    field_simp
    ring
  · have hd := ((((hasDerivAt_rpow_const (p := r) (Or.inl h2.ne')).const_mul (1 - E.γ)).const_add
      (E.γ * y₁ ^ r))).rpow_const (p := E.ε / (E.ε - 1)) (Or.inl hS.ne')
    refine hd.congr_deriv ?_
    have hrr : r * (E.ε / (E.ε - 1)) = 1 := by rw [hr]; field_simp
    have h3 : (1 - E.γ) * (r * y₂ ^ (r - 1)) * (E.ε / (E.ε - 1)) * S ^ (E.ε / (E.ε - 1) - 1) =
        (1 - E.γ) * y₂ ^ (r - 1) * S ^ (E.ε / (E.ε - 1) - 1) := by
      rw [show (1 - E.γ) * (r * y₂ ^ (r - 1)) * (E.ε / (E.ε - 1)) * S ^ (E.ε / (E.ε - 1) - 1) =
        (1 - E.γ) * (r * (E.ε / (E.ε - 1))) * y₂ ^ (r - 1) * S ^ (E.ε / (E.ε - 1) - 1) by ring,
        hrr, mul_one]
    rw [h3]
    apply acemogluGuerrieri_eq_of_log_eq (by positivity) (by positivity)
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow h2, log_rpow hS, log_mul hγ1.ne' (by positivity), log_rpow (by positivity),
      log_div h2.ne' hY.ne', hlogY, hr]
    field_simp
    ring

/-- Acemoglu, MS p. 827, the numeraire condition: the prices (20.41) satisfy
`[γ^ε p₁^{1−ε} + (1−γ)^ε p₂^{1−ε}]^{1/(1−ε)} = 1`. -/
theorem equation_20_41_numeraire (hv : E.Valid) (hε : E.ε ≠ 1) {y₁ y₂ : ℝ} (h1 : 0 < y₁)
    (h2 : 0 < y₂) :
    (E.γ ^ E.ε * (E.γ * (y₁ / E.cesOutput y₁ y₂) ^ (-1 / E.ε)) ^ (1 - E.ε) +
      (1 - E.γ) ^ E.ε * ((1 - E.γ) * (y₂ / E.cesOutput y₁ y₂) ^ (-1 / E.ε)) ^ (1 - E.ε)) ^
        (1 / (1 - E.ε)) = 1 := by
  have he := hv.ε_pos
  have hγ := hv.γ_pos
  have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have hS := acemogluGuerrieri_S_pos hv h1 h2
  have hY := acemogluGuerrieri_cesOutput_pos hv h1 h2
  have hYr := acemogluGuerrieri_cesOutput_rpow hv hε h1 h2
  set Y := E.cesOutput y₁ y₂
  set r := (E.ε - 1) / E.ε with hr
  have term : ∀ {g y : ℝ}, 0 < g → 0 < y →
      g ^ E.ε * (g * (y / Y) ^ (-1 / E.ε)) ^ (1 - E.ε) = g * y ^ r / Y ^ r := by
    intro g y hg hy
    apply acemogluGuerrieri_eq_of_log_eq (by positivity) (by positivity)
    rw [log_mul (by positivity) (by positivity), log_rpow hg, log_rpow (by positivity),
      log_mul hg.ne' (by positivity), log_rpow (by positivity), log_div hy.ne' hY.ne',
      log_div (by positivity) (by positivity), log_mul hg.ne' (by positivity), log_rpow hy,
      log_rpow hY, hr]
    field_simp
    ring
  rw [term hγ h1, term hγ1 h2, ← add_div, hYr, div_self hS.ne', one_rpow]

/-- Exercise 20.12: the marginal product of labour of `A K^α L^{1−α}` is `(1−α)Y/L`. -/
theorem acemogluGuerrieri_mpl {A K α L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun l => A * K ^ α * l ^ (1 - α)) ((1 - α) * (A * K ^ α * L ^ (1 - α)) / L) L := by
  have := ((hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul (A * K ^ α))
  refine this.congr_deriv ?_
  rw [show 1 - α - 1 = (1 - α) - 1 by ring, rpow_sub_one hL.ne']
  ring

/-- Exercise 20.12: the marginal product of capital of `A K^α L^{1−α}` is `αY/K`. -/
theorem acemogluGuerrieri_mpk {A K α L : ℝ} (hK : 0 < K) :
    HasDerivAt (fun k => A * k ^ α * L ^ (1 - α)) (α * (A * K ^ α * L ^ (1 - α)) / K) K := by
  have := (((hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul A).mul_const
    (L ^ (1 - α)))
  refine this.congr_deriv ?_
  rw [rpow_sub_one hK.ne']
  ring

/-- Acemoglu, Exercise 20.12, MS p. 846: profit maximisation in the two sectors at the prices
(20.41) (`w = p_s ∂Y_s/∂L_s`, `r = p_s ∂Y_s/∂K_s`, marginal products from
`acemogluGuerrieri_mpl`, `acemogluGuerrieri_mpk`) gives (20.42)–(20.45). -/
theorem exercise_20_12 {Y Y₁ Y₂ K₁ K₂ L₁ L₂ w r : ℝ} (hY : 0 < Y) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (hw₁ : w = E.γ * (Y₁ / Y) ^ (-1 / E.ε) * ((1 - E.α₁) * Y₁ / L₁))
    (hw₂ : w = (1 - E.γ) * (Y₂ / Y) ^ (-1 / E.ε) * ((1 - E.α₂) * Y₂ / L₂))
    (hr₁ : r = E.γ * (Y₁ / Y) ^ (-1 / E.ε) * (E.α₁ * Y₁ / K₁))
    (hr₂ : r = (1 - E.γ) * (Y₂ / Y) ^ (-1 / E.ε) * (E.α₂ * Y₂ / K₂)) :
    E.γ * (1 - E.α₁) * (Y / Y₁) ^ (1 / E.ε) * (Y₁ / L₁) =
        (1 - E.γ) * (1 - E.α₂) * (Y / Y₂) ^ (1 / E.ε) * (Y₂ / L₂) ∧
      E.γ * E.α₁ * (Y / Y₁) ^ (1 / E.ε) * (Y₁ / K₁) =
        (1 - E.γ) * E.α₂ * (Y / Y₂) ^ (1 / E.ε) * (Y₂ / K₂) ∧
      w = E.γ * (1 - E.α₁) * (Y / Y₁) ^ (1 / E.ε) * (Y₁ / L₁) ∧
      r = E.γ * E.α₁ * (Y / Y₁) ^ (1 / E.ε) * (Y₁ / K₁) := by
  have flip : ∀ {y : ℝ}, 0 < y → (y / Y) ^ (-1 / E.ε) = (Y / y) ^ (1 / E.ε) := by
    intro y hy
    rw [neg_div, rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]
  rw [flip hY₁] at hw₁ hr₁
  rw [flip hY₂] at hw₂ hr₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc] at hw₁ hw₂
    calc _ = w := by rw [hw₁]; ring
      _ = _ := by rw [hw₂]; ring
  · calc _ = r := by rw [hr₁]; ring
      _ = _ := by rw [hr₂]; ring
  · rw [hw₁]; ring
  · rw [hr₁]; ring

/-- Acemoglu, (20.46)–(20.47), MS p. 828: combining market clearing (20.39)–(20.40) with
(20.42)–(20.43), the shares `κ = K₁/K` and `λ = L₁/L` satisfy (20.47) and (20.46), i.e. `κ` is a
static equilibrium in the sense of `AcemogluGuerrieri.StaticEqm`. -/
theorem equation_20_46_47 (hv : E.Valid) {Y A₁ A₂ K₁ K₂ L₁ L₂ : ℝ} (hY : 0 < Y) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h42 : E.γ * (1 - E.α₁) * (Y / (A₁ * K₁ ^ E.α₁ * L₁ ^ (1 - E.α₁))) ^ (1 / E.ε) *
        ((A₁ * K₁ ^ E.α₁ * L₁ ^ (1 - E.α₁)) / L₁) =
      (1 - E.γ) * (1 - E.α₂) * (Y / (A₂ * K₂ ^ E.α₂ * L₂ ^ (1 - E.α₂))) ^ (1 / E.ε) *
        ((A₂ * K₂ ^ E.α₂ * L₂ ^ (1 - E.α₂)) / L₂))
    (h43 : E.γ * E.α₁ * (Y / (A₁ * K₁ ^ E.α₁ * L₁ ^ (1 - E.α₁))) ^ (1 / E.ε) *
        ((A₁ * K₁ ^ E.α₁ * L₁ ^ (1 - E.α₁)) / K₁) =
      (1 - E.γ) * E.α₂ * (Y / (A₂ * K₂ ^ E.α₂ * L₂ ^ (1 - E.α₂))) ^ (1 / E.ε) *
        ((A₂ * K₂ ^ E.α₂ * L₂ ^ (1 - E.α₂)) / K₂)) :
    L₁ / (L₁ + L₂) = E.lam (K₁ / (K₁ + K₂)) ∧
      E.StaticEqm (K₁ + K₂) (L₁ + L₂) A₁ A₂ (K₁ / (K₁ + K₂)) := by
  have := hv.α₁_pos; have := hv.α₁_lt_α₂; have := hv.α₂_lt_one; have he := hv.ε_pos
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  set Y₁ := A₁ * K₁ ^ E.α₁ * L₁ ^ (1 - E.α₁) with hY₁
  set Y₂ := A₂ * K₂ ^ E.α₂ * L₂ ^ (1 - E.α₂) with hY₂
  have p1 : 0 < Y₁ := by positivity
  have p2 : 0 < Y₂ := by positivity
  set P₁ := E.γ * (Y / Y₁) ^ (1 / E.ε) * Y₁ with hP₁
  set P₂ := (1 - E.γ) * (Y / Y₂) ^ (1 / E.ε) * Y₂ with hP₂
  have q1 : 0 < P₁ := by positivity
  have q2 : 0 < P₂ := by positivity
  have e42 : (1 - E.α₁) * P₁ * L₂ = (1 - E.α₂) * P₂ * L₁ := by
    have : (1 - E.α₁) * P₁ / L₁ = (1 - E.α₂) * P₂ / L₂ := by
      calc (1 - E.α₁) * P₁ / L₁ = E.γ * (1 - E.α₁) * (Y / Y₁) ^ (1 / E.ε) * (Y₁ / L₁) := by
            rw [hP₁]; ring
        _ = _ := h42
        _ = (1 - E.α₂) * P₂ / L₂ := by rw [hP₂]; ring
    rw [div_eq_div_iff hL₁.ne' hL₂.ne'] at this; linarith
  have e43 : E.α₁ * P₁ * K₂ = E.α₂ * P₂ * K₁ := by
    have : E.α₁ * P₁ / K₁ = E.α₂ * P₂ / K₂ := by
      calc E.α₁ * P₁ / K₁ = E.γ * E.α₁ * (Y / Y₁) ^ (1 / E.ε) * (Y₁ / K₁) := by
            rw [hP₁]; ring
        _ = _ := h43
        _ = E.α₂ * P₂ / K₂ := by rw [hP₂]; ring
    rw [div_eq_div_iff hK₁.ne' hK₂.ne'] at this; linarith
  have hκ0 : 0 < K₁ / (K₁ + K₂) := by positivity
  have hκ1 : K₁ / (K₁ + K₂) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hodds : (1 - K₁ / (K₁ + K₂)) / (K₁ / (K₁ + K₂)) = K₂ / K₁ := by
    field_simp; ring
  have hlam : L₁ / (L₁ + L₂) = E.lam (K₁ / (K₁ + K₂)) := by
    unfold lam
    rw [hodds]
    have hden : 0 < E.α₂ * (1 - E.α₁) := by apply mul_pos <;> linarith
    have hc : E.c * (K₂ / K₁) = L₂ / L₁ := by
      unfold c
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) hL₁.ne']
      apply mul_right_cancel₀ q2.ne'
      linear_combination (L₂ * (1 - E.α₁)) * e43 - (E.α₁ * K₂) * e42
    rw [hc]
    field_simp
  refine ⟨hlam, hκ0, hκ1, ?_⟩
  rw [← hlam]
  have hk : K₁ / (K₁ + K₂) * (K₁ + K₂) = K₁ := by field_simp
  have hl : L₁ / (L₁ + L₂) * (L₁ + L₂) = L₁ := by field_simp
  have hk2 : (1 - K₁ / (K₁ + K₂)) * (K₁ + K₂) = K₂ := by field_simp; ring
  have hl2 : (1 - L₁ / (L₁ + L₂)) * (L₁ + L₂) = L₂ := by field_simp; ring
  unfold AcemogluGuerrieri.Y₁ AcemogluGuerrieri.Y₂
  rw [hk, hl, hk2, hl2, ← hY₁, ← hY₂]
  -- `K₂/K₁ = B (Y₁/Y₂)^β`
  have hratio : K₂ / K₁ = E.B * (Y₁ / Y₂) ^ E.β := by
    have hB := acemogluGuerrieri_B_pos hv
    have ha1 : 0 < E.α₁ := hv.α₁_pos
    have ha2 : 0 < E.α₂ := by linarith
    apply acemogluGuerrieri_eq_of_log_eq (by positivity) (by positivity)
    have h' : K₂ / K₁ = E.α₂ * P₂ / (E.α₁ * P₁) := by
      field_simp; linarith
    rw [h', log_div (by positivity) (by positivity), log_mul (by positivity) q2.ne',
      log_mul (by positivity) q1.ne', log_mul hB.ne' (by positivity), log_rpow (by positivity),
      log_div p1.ne' p2.ne', hP₁, hP₂, log_mul (by positivity) p1.ne',
      log_mul (by positivity) p2.ne', log_mul hγ.ne' (by positivity),
      log_mul hγ1.ne' (by positivity), log_rpow (by positivity), log_rpow (by positivity),
      log_div hY.ne' p1.ne', log_div hY.ne' p2.ne']
    unfold B β
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hγ1.ne',
      log_mul (by positivity) hγ.ne']
    field_simp
    ring
  rw [← hratio]
  field_simp

/-- Acemoglu, (20.50), MS p. 829: `w/r = ((1−α₁)/α₁)(K₁/L₁)` from (20.44)–(20.45). -/
theorem equation_20_50 {Y Y₁ K₁ L₁ w r : ℝ} (hv : E.Valid) (hY : 0 < Y) (hY₁ : 0 < Y₁)
    (hK₁ : 0 < K₁) (hL₁ : 0 < L₁)
    (hw : w = E.γ * (1 - E.α₁) * (Y / Y₁) ^ (1 / E.ε) * (Y₁ / L₁))
    (hr : r = E.γ * E.α₁ * (Y / Y₁) ^ (1 / E.ε) * (Y₁ / K₁)) :
    w / r = (1 - E.α₁) / E.α₁ * (K₁ / L₁) := by
  have := hv.α₁_pos; have := hv.γ_pos
  have : 0 < (Y / Y₁) ^ (1 / E.ε) := by positivity
  rw [hw, hr]
  field_simp

/-- Acemoglu, (20.51), MS p. 829: the capital share `σ_K = rK/Y = γα₁(Y₁/Y)^{(ε−1)/ε}κ⁻¹`, and in
the static equilibrium `σ_K = α₁α₂/(α₁(1−κ) + α₂κ)` (`ε ≠ 1`). -/
theorem equation_20_51 (hv : E.Valid) (hε : E.ε ≠ 1) {K L A₁ A₂ κ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hκ : E.StaticEqm K L A₁ A₂ κ) :
    E.γ * E.α₁ * (E.cesOutput (E.Y₁ A₁ K L κ (E.lam κ)) (E.Y₂ A₂ K L κ (E.lam κ)) /
          E.Y₁ A₁ K L κ (E.lam κ)) ^ (1 / E.ε) * (E.Y₁ A₁ K L κ (E.lam κ) / (κ * K)) * K /
        E.cesOutput (E.Y₁ A₁ K L κ (E.lam κ)) (E.Y₂ A₂ K L κ (E.lam κ)) =
      E.γ * E.α₁ * (E.Y₁ A₁ K L κ (E.lam κ) /
        E.cesOutput (E.Y₁ A₁ K L κ (E.lam κ)) (E.Y₂ A₂ K L κ (E.lam κ))) ^
          ((E.ε - 1) / E.ε) * κ⁻¹ ∧
    E.γ * E.α₁ * (E.Y₁ A₁ K L κ (E.lam κ) /
        E.cesOutput (E.Y₁ A₁ K L κ (E.lam κ)) (E.Y₂ A₂ K L κ (E.lam κ))) ^
          ((E.ε - 1) / E.ε) * κ⁻¹ = E.sigmaK κ := by
  obtain ⟨k0, k1, hk⟩ := hκ
  have l0 := acemogluGuerrieri_lam_pos hv k0 k1
  have l1 := acemogluGuerrieri_lam_lt_one hv k0 k1
  have k1' : 0 < 1 - κ := by linarith
  have l1' : 0 < 1 - E.lam κ := by linarith
  have he := hv.ε_pos
  have hγ := hv.γ_pos
  have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have ha1 := hv.α₁_pos
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  set Y₁ := E.Y₁ A₁ K L κ (E.lam κ) with hY₁
  set Y₂ := E.Y₂ A₂ K L κ (E.lam κ) with hY₂
  have p1 : 0 < Y₁ := by rw [hY₁]; unfold AcemogluGuerrieri.Y₁; positivity
  have p2 : 0 < Y₂ := by rw [hY₂]; unfold AcemogluGuerrieri.Y₂; positivity
  have hY := acemogluGuerrieri_cesOutput_pos hv p1 p2
  set Y := E.cesOutput Y₁ Y₂ with hYdef
  constructor
  · apply acemogluGuerrieri_eq_of_log_eq (by positivity) (by positivity)
    rw [log_div (by positivity) hY.ne', log_mul (by positivity) hK.ne',
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow (by positivity), log_div hY.ne' p1.ne', log_div p1.ne' (by positivity),
      log_mul k0.ne' hK.ne', log_mul (by positivity) (inv_ne_zero k0.ne'),
      log_mul (mul_ne_zero hγ.ne' ha1.ne') (rpow_pos_of_pos (div_pos p1 hY) _).ne',
      log_mul hγ.ne' ha1.ne', log_rpow (div_pos p1 hY), log_div p1.ne' hY.ne', log_inv]
    field_simp
    ring
  · set r := (E.ε - 1) / E.ε with hr
    have hYr := acemogluGuerrieri_cesOutput_rpow hv hε p1 p2
    rw [← hYdef] at hYr
    set a := Y₁ ^ r
    set b := Y₂ ^ r
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hXβ : (Y₁ / Y₂) ^ E.β = b / a := by
      have : E.β = -r := by rw [hr]; unfold β; field_simp; ring
      rw [this, rpow_neg (by positivity), div_rpow p1.le p2.le, inv_div]
    rw [hXβ] at hk
    have hk' : E.α₂ * (1 - E.γ) * b * κ = E.α₁ * E.γ * a * (1 - κ) := by
      unfold B at hk
      have hq : 0 < 1 + E.α₂ * (1 - E.γ) / (E.α₁ * E.γ) * (b / a) := by positivity
      have := congrArg (· * (1 + E.α₂ * (1 - E.γ) / (E.α₁ * E.γ) * (b / a))) hk
      simp only [inv_mul_cancel₀ hq.ne'] at this
      field_simp at this
      linear_combination this
    rw [div_rpow p1.le hY.le, hYr]
    unfold sigmaK
    have hd : 0 < E.α₁ * (1 - κ) + E.α₂ * κ := by positivity
    rw [show Y₁ ^ r = a from rfl]
    field_simp
    linear_combination -hk'

/-- `log(w/r) = log((1−α₁)/α₁) + log κ + log K − log λ − log L`. -/
theorem acemogluGuerrieri_log_wageRental (hv : E.Valid) {K L κ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (h0 : 0 < κ) (h1 : κ < 1) :
    log (E.wageRental K L κ) =
      log ((1 - E.α₁) / E.α₁) + log κ + log K - log (E.lam κ) - log L := by
  have := hv.α₁_pos; have : E.α₁ < 1 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have l0 := acemogluGuerrieri_lam_pos hv h0 h1
  unfold wageRental
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul h0.ne' hK.ne', log_mul l0.ne' hL.ne']
  ring

/-- The generic comparative statics of `log(w/r)`. -/
theorem acemogluGuerrieri_wageRental_deriv (hv : E.Valid) {T Kf Lf : ℝ → ℝ}
    {s qK qL x K L A₁ A₂ : ℝ} (hT : HasDerivAt T s x) (hTx : T x = E.target K L A₁ A₂)
    (hKf : ∀ y, 0 < Kf y) (hLf : ∀ y, 0 < Lf y) (hKd : HasDerivAt (fun y => log (Kf y)) qK x)
    (hLd : HasDerivAt (fun y => log (Lf y)) qL x) :
    HasDerivAt (fun y => log (E.wageRental (Kf y) (Lf y) (logistic ((E.psiIso hv).symm (T y)))))
      ((E.lam (E.kappa hv K L A₁ A₂) - E.kappa hv K L A₁ A₂) * s * E.ε /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) + qK - qL) x := by
  obtain ⟨h1, h2⟩ := acemogluGuerrieri_log_kappa_deriv hv hT hTx
  have e : (fun y => log (E.wageRental (Kf y) (Lf y) (logistic ((E.psiIso hv).symm (T y))))) =
      fun y => log ((1 - E.α₁) / E.α₁) + log (logistic ((E.psiIso hv).symm (T y))) +
        log (Kf y) - log (E.lam (logistic ((E.psiIso hv).symm (T y)))) - log (Lf y) := by
    funext y
    exact acemogluGuerrieri_log_wageRental hv (hKf y) (hLf y) (acemogluGuerrieri_logistic_pos _)
      (acemogluGuerrieri_logistic_lt_one _)
  rw [e]
  have := ((((h1.const_add (log ((1 - E.α₁) / E.α₁))).add hKd).sub h2).sub hLd)
  refine this.congr_deriv ?_
  have hD := acemogluGuerrieri_D_pos hv (acemogluGuerrieri_kappa_pos hv K L A₁ A₂)
    (acemogluGuerrieri_kappa_lt_one hv K L A₁ A₂)
  field_simp
  ring

/-- `log σ_K(κ) = log(α₁α₂) − log(α₁(1−κ) + α₂κ)` and its comparative statics. -/
theorem acemogluGuerrieri_sigmaK_deriv (hv : E.Valid) {T : ℝ → ℝ} {s x K L A₁ A₂ : ℝ}
    (hT : HasDerivAt T s x) (hTx : T x = E.target K L A₁ A₂) :
    HasDerivAt (fun y => log (E.sigmaK (logistic ((E.psiIso hv).symm (T y)))))
      (-((E.α₂ - E.α₁) * E.kappa hv K L A₁ A₂ /
          (E.α₁ * (1 - E.kappa hv K L A₁ A₂) + E.α₂ * E.kappa hv K L A₁ A₂)) *
        ((1 - E.kappa hv K L A₁ A₂) * s * E.ε /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)))) x := by
  have ha1 := hv.α₁_pos
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  obtain ⟨h1, -⟩ := acemogluGuerrieri_log_kappa_deriv hv hT hTx
  set k : ℝ → ℝ := fun y => logistic ((E.psiIso hv).symm (T y)) with hkdef
  have kpos : ∀ y, 0 < k y := fun y => acemogluGuerrieri_logistic_pos _
  have klt : ∀ y, k y < 1 := fun y => acemogluGuerrieri_logistic_lt_one _
  have hkx : k x = E.kappa hv K L A₁ A₂ := by
    simp only [hkdef, hTx]; rfl
  have hk : HasDerivAt k (k x * ((1 - E.kappa hv K L A₁ A₂) * s * E.ε /
      E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)))) x := by
    have := h1.exp
    have e : (fun y => exp (log (k y))) = k := funext fun y => exp_log (kpos y)
    rw [e, exp_log (kpos x)] at this
    exact this
  have hden : ∀ y, 0 < E.α₁ * (1 - k y) + E.α₂ * k y := fun y => by
    have := kpos y; have := klt y
    have : 0 < 1 - k y := by linarith
    positivity
  have e : (fun y => log (E.sigmaK (k y))) =
      fun y => log (E.α₁ * E.α₂) - log (E.α₁ * (1 - k y) + E.α₂ * k y) := by
    funext y
    unfold sigmaK
    rw [log_div (by positivity) (hden y).ne']
  rw [e]
  have hlin : HasDerivAt (fun y => E.α₁ * (1 - k y) + E.α₂ * k y)
      ((E.α₂ - E.α₁) * (k x * ((1 - E.kappa hv K L A₁ A₂) * s * E.ε /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))))) x := by
    have := ((hk.const_sub 1).const_mul E.α₁).add (hk.const_mul E.α₂)
    exact this.congr_deriv (by ring)
  have := (hlin.log (hden x).ne').const_sub (log (E.α₁ * E.α₂))
  refine this.congr_deriv ?_
  rw [hkx]
  field_simp

theorem acemogluGuerrieri_hasDerivAt_log_exp (x : ℝ) : HasDerivAt (fun y => log (exp y)) 1 x := by
  have e : (fun y => log (exp y)) = id := funext fun y => log_exp y
  rw [e]; exact hasDerivAt_id x

/-- Acemoglu, (20.52), MS p. 829: `d log(w/r)/d log K = −d log(w/r)/d log L = 1/D > 0`. -/
theorem equation_20_52 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun x => log (E.wageRental (exp x) L (E.kappa hv (exp x) L A₁ A₂)))
        (1 / E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log K) ∧
      HasDerivAt (fun x => log (E.wageRental K (exp x) (E.kappa hv K (exp x) A₁ A₂)))
        (-(1 / E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)))) (log L) ∧
      0 < 1 / E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) := by
  have hb := acemogluGuerrieri_β_mul_ε hv
  have hD := acemogluGuerrieri_D_pos hv (acemogluGuerrieri_kappa_pos hv K L A₁ A₂)
    (acemogluGuerrieri_kappa_lt_one hv K L A₁ A₂)
  refine ⟨?_, ?_, one_div_pos.2 hD⟩
  · have := acemogluGuerrieri_wageRental_deriv hv (Kf := exp) (Lf := fun _ => L)
      (acemogluGuerrieri_target_K L A₁ A₂ (log K)) (by rw [exp_log hK]) exp_pos (fun _ => hL)
      (acemogluGuerrieri_hasDerivAt_log_exp _) (hasDerivAt_const _ _)
    refine this.congr_deriv ?_
    field_simp
    unfold AcemogluGuerrieri.D
    linear_combination (E.lam (E.kappa hv K L A₁ A₂) - E.kappa hv K L A₁ A₂) *
      (E.α₂ - E.α₁) * hb
  · have := acemogluGuerrieri_wageRental_deriv hv (Kf := fun _ => K) (Lf := exp)
      (acemogluGuerrieri_target_L K A₁ A₂ (log L)) (by rw [exp_log hL]) (fun _ => hK) exp_pos
      (hasDerivAt_const _ _) (acemogluGuerrieri_hasDerivAt_log_exp _)
    refine this.congr_deriv ?_
    field_simp
    unfold AcemogluGuerrieri.D
    linear_combination (E.lam (E.kappa hv K L A₁ A₂) - E.kappa hv K L A₁ A₂) *
      (E.α₁ - E.α₂) * hb

/-- Acemoglu, (20.53), MS p. 829, corrected: `d log(w/r)/d log A₂ = −d log(w/r)/d log A₁ =
−(1−ε)(κ−λ)/D`, which is **positive** iff `(α₂ − α₁)(1 − ε) > 0` (printed: negative iff). -/
theorem equation_20_53 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K) (hL : 0 < L) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) :
    HasDerivAt (fun x => log (E.wageRental K L (E.kappa hv K L A₁ (exp x))))
        (-((1 - E.ε) * (E.kappa hv K L A₁ A₂ - E.lam (E.kappa hv K L A₁ A₂)) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)))) (log A₂) ∧
      HasDerivAt (fun x => log (E.wageRental K L (E.kappa hv K L (exp x) A₂)))
        ((1 - E.ε) * (E.kappa hv K L A₁ A₂ - E.lam (E.kappa hv K L A₁ A₂)) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log A₁) ∧
      (0 < -((1 - E.ε) * (E.kappa hv K L A₁ A₂ - E.lam (E.kappa hv K L A₁ A₂)) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) ↔
        0 < (E.α₂ - E.α₁) * (1 - E.ε)) := by
  have hb := acemogluGuerrieri_β_mul_ε hv
  have k0 := acemogluGuerrieri_kappa_pos hv K L A₁ A₂
  have k1 := acemogluGuerrieri_kappa_lt_one hv K L A₁ A₂
  have hD := acemogluGuerrieri_D_pos hv k0 k1
  have hl := acemogluGuerrieri_lam_gt hv k0 k1
  have ha := hv.α₁_lt_α₂
  refine ⟨?_, ?_, ?_⟩
  · have := acemogluGuerrieri_wageRental_deriv hv (Kf := fun _ => K) (Lf := fun _ => L)
      (acemogluGuerrieri_target_A₂ K L A₁ (log A₂)) (by rw [exp_log hA₂]) (fun _ => hK)
      (fun _ => hL) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    refine this.congr_deriv ?_
    field_simp
    linear_combination (E.lam (E.kappa hv K L A₁ A₂) - E.kappa hv K L A₁ A₂) * hb
  · have := acemogluGuerrieri_wageRental_deriv hv (Kf := fun _ => K) (Lf := fun _ => L)
      (acemogluGuerrieri_target_A₁ K L A₂ (log A₁)) (by rw [exp_log hA₁]) (fun _ => hK)
      (fun _ => hL) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    refine this.congr_deriv ?_
    field_simp
    linear_combination -(E.lam (E.kappa hv K L A₁ A₂) - E.kappa hv K L A₁ A₂) * hb
  · rw [neg_div', div_pos_iff_of_pos_right hD]
    constructor
    · intro h
      have : 0 < 1 - E.ε := by nlinarith
      exact mul_pos (by linarith) this
    · intro h
      have : 0 < 1 - E.ε := pos_of_mul_pos_right h (by linarith)
      nlinarith

/-- (20.53) as printed — "`d log(w/r)/d log A₂ < 0` iff `(α₂ − α₁)(1 − ε) > 0`" — is false: in the
economy `α₁ = 1/3, α₂ = 2/3, γ = 1/2, ε = 1/2` at `K = L = A₁ = A₂ = 1` the derivative is positive
although `(α₂ − α₁)(1 − ε) > 0`. -/
theorem equation_20_53_printed_false :
    ¬ ∀ (E : AcemogluGuerrieri) (hv : E.Valid) (K L A₁ A₂ q : ℝ), 0 < K → 0 < L → 0 < A₁ →
      0 < A₂ → HasDerivAt (fun x => log (E.wageRental K L (E.kappa hv K L A₁ (exp x)))) q
        (log A₂) → (q < 0 ↔ 0 < (E.α₂ - E.α₁) * (1 - E.ε)) := by
  intro h
  set E0 : AcemogluGuerrieri := ⟨1 / 3, 2 / 3, 1 / 2, 1 / 2⟩
  have hv := acemogluGuerrieri_example_valid
  obtain ⟨hd, -, hsign⟩ := equation_20_53 hv (K := 1) (L := 1) (A₁ := 1) (A₂ := 1) one_pos one_pos
    one_pos one_pos
  have hc : 0 < (E0.α₂ - E0.α₁) * (1 - E0.ε) := by norm_num [E0]
  have hpos := hsign.2 hc
  have := (h E0 hv 1 1 1 1 _ one_pos one_pos one_pos one_pos hd).2 hc
  linarith

/-- Acemoglu, (20.54), MS p. 829: `d log σ_K/d log K = −[(α₂−α₁)κ/(α₁(1−κ)+α₂κ)]·d log κ/d log K`,
negative iff `ε < 1`. -/
theorem equation_20_54 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K) :
    HasDerivAt (fun x => log (E.sigmaK (E.kappa hv (exp x) L A₁ A₂)))
        (-((E.α₂ - E.α₁) * E.kappa hv K L A₁ A₂ /
            (E.α₁ * (1 - E.kappa hv K L A₁ A₂) + E.α₂ * E.kappa hv K L A₁ A₂)) *
          ((1 - E.ε) * (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
            E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)))) (log K) ∧
      (-((E.α₂ - E.α₁) * E.kappa hv K L A₁ A₂ /
            (E.α₁ * (1 - E.kappa hv K L A₁ A₂) + E.α₂ * E.kappa hv K L A₁ A₂)) *
          ((1 - E.ε) * (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
            E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) < 0 ↔ E.ε < 1) := by
  have hb := acemogluGuerrieri_β_mul_ε hv
  have k0 := acemogluGuerrieri_kappa_pos hv K L A₁ A₂
  have k1 := acemogluGuerrieri_kappa_lt_one hv K L A₁ A₂
  have hD := acemogluGuerrieri_D_pos hv k0 k1
  have ha := hv.α₁_lt_α₂; have ha1 := hv.α₁_pos
  refine ⟨?_, ?_⟩
  · have := acemogluGuerrieri_sigmaK_deriv hv (acemogluGuerrieri_target_K L A₁ A₂ (log K))
      (by rw [exp_log hK])
    refine this.congr_deriv ?_
    congr 1
    congr 1
    linear_combination (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) * hb
  · have hM : 0 < E.α₁ * (1 - E.kappa hv K L A₁ A₂) + E.α₂ * E.kappa hv K L A₁ A₂ := by
      have : 0 < 1 - E.kappa hv K L A₁ A₂ := by linarith
      nlinarith
    have hP : 0 < (E.α₂ - E.α₁) * E.kappa hv K L A₁ A₂ /
        (E.α₁ * (1 - E.kappa hv K L A₁ A₂) + E.α₂ * E.kappa hv K L A₁ A₂) :=
      div_pos (mul_pos (by linarith) k0) hM
    have hQ : 0 < (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) :=
      div_pos (mul_pos (by linarith) (by linarith)) hD
    rw [show (1 - E.ε) * (E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) =
        (1 - E.ε) * ((E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) by ring]
    constructor
    · intro h
      by_contra hc
      have hc := not_lt.mp hc
      have : (1 - E.ε) * ((E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hQ.le
      nlinarith
    · intro h
      have : 0 < (1 - E.ε) * ((E.α₂ - E.α₁) * (1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) :=
        mul_pos (by linarith) hQ
      nlinarith

/-- Acemoglu, (20.55), MS p. 829: `d log σ_K/d log A₂ = −d log σ_K/d log A₁ =
−[(α₂−α₁)κ/(α₁(1−κ)+α₂κ)](1−ε)(1−κ)/D`, negative iff `(α₂ − α₁)(1 − ε) > 0`. -/
theorem equation_20_55 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    HasDerivAt (fun x => log (E.sigmaK (E.kappa hv K L A₁ (exp x))))
        (-((E.α₂ - E.α₁) * E.kappa hv K L A₁ A₂ /
            (E.α₁ * (1 - E.kappa hv K L A₁ A₂) + E.α₂ * E.kappa hv K L A₁ A₂)) *
          ((1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
            E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)))) (log A₂) ∧
      HasDerivAt (fun x => log (E.sigmaK (E.kappa hv K L (exp x) A₂)))
        (-(-((E.α₂ - E.α₁) * E.kappa hv K L A₁ A₂ /
            (E.α₁ * (1 - E.kappa hv K L A₁ A₂) + E.α₂ * E.kappa hv K L A₁ A₂)) *
          ((1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
            E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))))) (log A₁) ∧
      (-((E.α₂ - E.α₁) * E.kappa hv K L A₁ A₂ /
            (E.α₁ * (1 - E.kappa hv K L A₁ A₂) + E.α₂ * E.kappa hv K L A₁ A₂)) *
          ((1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
            E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) < 0 ↔
        0 < (E.α₂ - E.α₁) * (1 - E.ε)) := by
  have hb := acemogluGuerrieri_β_mul_ε hv
  have k0 := acemogluGuerrieri_kappa_pos hv K L A₁ A₂
  have k1 := acemogluGuerrieri_kappa_lt_one hv K L A₁ A₂
  have hD := acemogluGuerrieri_D_pos hv k0 k1
  have ha := hv.α₁_lt_α₂; have ha1 := hv.α₁_pos
  refine ⟨?_, ?_, ?_⟩
  · have := acemogluGuerrieri_sigmaK_deriv hv (acemogluGuerrieri_target_A₂ K L A₁ (log A₂))
      (by rw [exp_log hA₂])
    refine this.congr_deriv ?_
    congr 1
    congr 1
    linear_combination (1 - E.kappa hv K L A₁ A₂) * hb
  · have := acemogluGuerrieri_sigmaK_deriv hv (acemogluGuerrieri_target_A₁ K L A₂ (log A₁))
      (by rw [exp_log hA₁])
    refine this.congr_deriv ?_
    have e : (1 - E.kappa hv K L A₁ A₂) * -E.β * E.ε =
        -((1 - E.ε) * (1 - E.kappa hv K L A₁ A₂)) := by
      linear_combination -(1 - E.kappa hv K L A₁ A₂) * hb
    rw [e]; ring
  · have hM : 0 < E.α₁ * (1 - E.kappa hv K L A₁ A₂) + E.α₂ * E.kappa hv K L A₁ A₂ := by
      have : 0 < 1 - E.kappa hv K L A₁ A₂ := by linarith
      nlinarith
    have hP : 0 < (E.α₂ - E.α₁) * E.kappa hv K L A₁ A₂ /
        (E.α₁ * (1 - E.kappa hv K L A₁ A₂) + E.α₂ * E.kappa hv K L A₁ A₂) :=
      div_pos (mul_pos (by linarith) k0) hM
    have hQ : 0 < (1 - E.kappa hv K L A₁ A₂) /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) :=
      div_pos (by linarith) hD
    rw [show (1 - E.ε) * (1 - E.kappa hv K L A₁ A₂) /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) =
        (1 - E.ε) * ((1 - E.kappa hv K L A₁ A₂) /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) by ring]
    constructor
    · intro h
      by_contra hc
      have hc := not_lt.mp hc
      have h1 : 1 - E.ε ≤ 0 := by
        by_contra h2; have h2 := not_le.mp h2; nlinarith
      have : (1 - E.ε) * ((1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1 hQ.le
      nlinarith
    · intro h
      have h1 : 0 < 1 - E.ε := pos_of_mul_pos_right h (by linarith)
      have : 0 < (1 - E.ε) * ((1 - E.kappa hv K L A₁ A₂) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) := mul_pos h1 hQ
      nlinarith

/-- `Ω > 0` (since `α₁ < α₂`), MS p. 829. -/
theorem acemogluGuerrieri_Ω_pos (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) : 0 < E.Ω κ := by
  have ha := hv.α₁_lt_α₂; have ha1 := hv.α₁_pos; have ha2 := hv.α₂_lt_one
  have ht : 0 < E.α₁ / E.α₂ * (1 / κ - 1) := by
    have : 0 < 1 / κ - 1 := by rw [sub_pos, lt_div_iff₀ h0]; linarith
    have : 0 < E.α₁ / E.α₂ := div_pos ha1 (by linarith)
    positivity
  have hq : 1 < (1 - E.α₁) / (1 - E.α₂) := by rw [one_lt_div (by linarith)]; linarith
  unfold Ω
  rw [sub_pos]
  exact inv_strictAnti₀ (by positivity) (by linarith)

theorem acemogluGuerrieri_sigmaK_pos (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    0 < E.sigmaK κ := by
  have ha := hv.α₁_lt_α₂; have ha1 := hv.α₁_pos
  have : 0 < 1 - κ := by linarith
  unfold sigmaK
  apply div_pos (by nlinarith) (by nlinarith)

theorem acemogluGuerrieri_sigmaK_lt_one (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    E.sigmaK κ < 1 := by
  have ha := hv.α₁_lt_α₂; have ha1 := hv.α₁_pos; have ha2 := hv.α₂_lt_one
  have : 0 < 1 - κ := by linarith
  unfold sigmaK
  rw [div_lt_one (by nlinarith)]
  nlinarith

/-- The book's `Ω` form of the weight: `(α₂ − α₁)κ/(α₁(1−κ)+α₂κ) =
Ω (1 − σ_K)/σ_K (α₁/α₂)/κ`. -/
theorem acemogluGuerrieri_Ω_identity (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    (E.α₂ - E.α₁) * κ / (E.α₁ * (1 - κ) + E.α₂ * κ) =
      E.Ω κ * ((1 - E.sigmaK κ) / E.sigmaK κ) * (E.α₁ / E.α₂) / κ := by
  have ha := hv.α₁_lt_α₂; have ha1 := hv.α₁_pos; have ha2 := hv.α₂_lt_one
  have hk : 0 < 1 - κ := by linarith
  have hα2 : 0 < E.α₂ := by linarith
  have h1a : 0 < 1 - E.α₂ := by linarith
  have hM : 0 < E.α₁ * (1 - κ) + E.α₂ * κ := by nlinarith
  have hN : 0 < (1 - E.α₁) * E.α₂ * κ + E.α₁ * (1 - E.α₂) * (1 - κ) := by
    have : 0 < 1 - E.α₁ := by linarith
    positivity
  have e1 : 1 + E.α₁ / E.α₂ * (1 / κ - 1) = (E.α₁ * (1 - κ) + E.α₂ * κ) / (E.α₂ * κ) := by
    field_simp; ring
  have e2 : (1 - E.α₁) / (1 - E.α₂) + E.α₁ / E.α₂ * (1 / κ - 1) =
      ((1 - E.α₁) * E.α₂ * κ + E.α₁ * (1 - E.α₂) * (1 - κ)) / ((1 - E.α₂) * E.α₂ * κ) := by
    field_simp
  unfold Ω sigmaK
  rw [e1, e2, inv_div, inv_div]
  have hrel : (1 - E.α₁) * E.α₂ * κ + E.α₁ * (1 - E.α₂) * (1 - κ) =
      E.α₁ * (1 - κ) + E.α₂ * κ - E.α₁ * E.α₂ := by ring
  generalize (1 - E.α₁) * E.α₂ * κ + E.α₁ * (1 - E.α₂) * (1 - κ) = N at *
  have hs : 1 - E.α₁ * E.α₂ / (E.α₁ * (1 - κ) + E.α₂ * κ) = N / (E.α₁ * (1 - κ) + E.α₂ * κ) := by
    rw [hrel]; field_simp
  rw [hs]
  field_simp
  linear_combination -hrel

/-- Acemoglu, (20.56), MS p. 829, in the book's form:
`d log σ_K/d log K = −Ω (1−σ_K)/σ_K (α₁/α₂) (1−ε)(α₂−α₁)((1−κ)/κ)/D`. -/
theorem equation_20_56 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K) :
    HasDerivAt (fun x => log (E.sigmaK (E.kappa hv (exp x) L A₁ A₂)))
      (-(E.Ω (E.kappa hv K L A₁ A₂)) *
        ((1 - E.sigmaK (E.kappa hv K L A₁ A₂)) / E.sigmaK (E.kappa hv K L A₁ A₂)) *
        (E.α₁ / E.α₂) * ((1 - E.ε) * (E.α₂ - E.α₁) *
          ((1 - E.kappa hv K L A₁ A₂) / E.kappa hv K L A₁ A₂)) /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log K) := by
  have k0 := acemogluGuerrieri_kappa_pos hv K L A₁ A₂
  have k1 := acemogluGuerrieri_kappa_lt_one hv K L A₁ A₂
  refine (equation_20_54 hv (L := L) (A₁ := A₁) (A₂ := A₂) hK).1.congr_deriv ?_
  rw [acemogluGuerrieri_Ω_identity hv k0 k1]
  have := hv.α₁_pos
  field_simp

/-- Acemoglu, (20.57), MS p. 829, corrected: `d log σ_K/d log A₂ = −d log σ_K/d log A₁ =
−Ω (1−σ_K)/σ_K (α₁/α₂)(1−ε)((1−κ)/κ)/D` (the sign printed is `+Ω`). -/
theorem equation_20_57 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    HasDerivAt (fun x => log (E.sigmaK (E.kappa hv K L A₁ (exp x))))
      (-(E.Ω (E.kappa hv K L A₁ A₂)) *
        ((1 - E.sigmaK (E.kappa hv K L A₁ A₂)) / E.sigmaK (E.kappa hv K L A₁ A₂)) *
        (E.α₁ / E.α₂) * ((1 - E.ε) * ((1 - E.kappa hv K L A₁ A₂) / E.kappa hv K L A₁ A₂)) /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log A₂) ∧
    HasDerivAt (fun x => log (E.sigmaK (E.kappa hv K L (exp x) A₂)))
      (E.Ω (E.kappa hv K L A₁ A₂) *
        ((1 - E.sigmaK (E.kappa hv K L A₁ A₂)) / E.sigmaK (E.kappa hv K L A₁ A₂)) *
        (E.α₁ / E.α₂) * ((1 - E.ε) * ((1 - E.kappa hv K L A₁ A₂) / E.kappa hv K L A₁ A₂)) /
        E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log A₁) := by
  have k0 := acemogluGuerrieri_kappa_pos hv K L A₁ A₂
  have k1 := acemogluGuerrieri_kappa_lt_one hv K L A₁ A₂
  have := hv.α₁_pos
  obtain ⟨h2, h1, -⟩ := equation_20_55 hv (K := K) (L := L) hA₁ hA₂
  constructor
  · refine h2.congr_deriv ?_
    rw [acemogluGuerrieri_Ω_identity hv k0 k1]
    field_simp
  · refine h1.congr_deriv ?_
    rw [acemogluGuerrieri_Ω_identity hv k0 k1]
    field_simp

/-- (20.57) as printed (`d log σ_K/d log A₂ = +Ω (1−σ_K)/σ_K (α₁/α₂)(1−ε)((1−κ)/κ)/D`) is false:
in the economy of `acemogluGuerrieri_example_valid` (`ε = 1/2`) at `K = L = A₁ = A₂ = 1` the
right side is positive while the derivative is its negative. -/
theorem equation_20_57_printed_false :
    ¬ ∀ (E : AcemogluGuerrieri) (hv : E.Valid) (K L A₁ A₂ q : ℝ), 0 < K → 0 < L → 0 < A₁ →
      0 < A₂ → HasDerivAt (fun x => log (E.sigmaK (E.kappa hv K L A₁ (exp x)))) q (log A₂) →
        q = E.Ω (E.kappa hv K L A₁ A₂) *
          ((1 - E.sigmaK (E.kappa hv K L A₁ A₂)) / E.sigmaK (E.kappa hv K L A₁ A₂)) *
          (E.α₁ / E.α₂) * ((1 - E.ε) * ((1 - E.kappa hv K L A₁ A₂) / E.kappa hv K L A₁ A₂)) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) := by
  intro h
  set E0 : AcemogluGuerrieri := ⟨1 / 3, 2 / 3, 1 / 2, 1 / 2⟩
  have hv := acemogluGuerrieri_example_valid
  have hd := (equation_20_57 hv (K := 1) (L := 1) (A₁ := 1) (A₂ := 1) one_pos one_pos).1
  have heq := h E0 hv 1 1 1 1 _ one_pos one_pos one_pos one_pos hd
  set κ := E0.kappa hv 1 1 1 1
  have k0 : 0 < κ := acemogluGuerrieri_kappa_pos hv 1 1 1 1
  have k1 : κ < 1 := acemogluGuerrieri_kappa_lt_one hv 1 1 1 1
  have hΩ := acemogluGuerrieri_Ω_pos hv k0 k1
  have hs0 := acemogluGuerrieri_sigmaK_pos hv k0 k1
  have hs1 := acemogluGuerrieri_sigmaK_lt_one hv k0 k1
  have hD := acemogluGuerrieri_D_pos hv k0 k1
  have hpos : 0 < E0.Ω κ * ((1 - E0.sigmaK κ) / E0.sigmaK κ) * (E0.α₁ / E0.α₂) *
      ((1 - E0.ε) * ((1 - κ) / κ)) / E0.D κ (E0.lam κ) := by
    have h1 : 0 < (1 - E0.sigmaK κ) / E0.sigmaK κ := div_pos (by linarith) hs0
    have h2 : 0 < E0.α₁ / E0.α₂ := by norm_num [E0]
    have h3 : 0 < (1 - E0.ε) * ((1 - κ) / κ) :=
      mul_pos (by norm_num [E0]) (div_pos (by linarith) k0)
    positivity
  rw [neg_mul, neg_mul, neg_mul, neg_div] at heq
  linarith

/-- Acemoglu, Proposition 20.8, MS p. 829 (with (20.53) corrected): `d log(w/r)/d log K = 1/D > 0`
(20.52); `d log(w/r)/d log A₂ > 0` iff `(α₂ − α₁)(1 − ε) > 0` (20.53); `d log σ_K/d log K < 0` iff
`ε < 1` (20.54); `d log σ_K/d log A₂ < 0` iff `(α₂ − α₁)(1 − ε) > 0` (20.55). -/
theorem proposition_20_8 (hv : E.Valid) {K L A₁ A₂ : ℝ} (hK : 0 < K) (hL : 0 < L) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) :
    (0 < 1 / E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂)) ∧
      HasDerivAt (fun x => log (E.wageRental (exp x) L (E.kappa hv (exp x) L A₁ A₂)))
        (1 / E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) (log K)) ∧
    (0 < -((1 - E.ε) * (E.kappa hv K L A₁ A₂ - E.lam (E.kappa hv K L A₁ A₂)) /
          E.D (E.kappa hv K L A₁ A₂) (E.lam (E.kappa hv K L A₁ A₂))) ↔
        0 < (E.α₂ - E.α₁) * (1 - E.ε)) ∧
    (∀ q, HasDerivAt (fun x => log (E.sigmaK (E.kappa hv (exp x) L A₁ A₂))) q (log K) →
      (q < 0 ↔ E.ε < 1)) ∧
    (∀ q, HasDerivAt (fun x => log (E.sigmaK (E.kappa hv K L A₁ (exp x)))) q (log A₂) →
      (q < 0 ↔ 0 < (E.α₂ - E.α₁) * (1 - E.ε))) := by
  obtain ⟨h52, -, h52p⟩ := equation_20_52 hv (A₁ := A₁) (A₂ := A₂) hK hL
  obtain ⟨h54, h54s⟩ := equation_20_54 hv (L := L) (A₁ := A₁) (A₂ := A₂) hK
  obtain ⟨h55, -, h55s⟩ := equation_20_55 hv (K := K) (L := L) hA₁ hA₂
  refine ⟨⟨h52p, h52⟩, (equation_20_53 hv hK hL hA₁ hA₂).2.2, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hq.unique h54]; exact h54s
  · rw [hq.unique h55]; exact h55s

end AcemogluGuerrieriStatic

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Acemoglu–Guerrieri: growth rates along equilibrium paths (Acemoglu §20.2.2, (20.58)–(20.62))

Acemoglu, *Introduction to Modern Economic Growth*, §20.2.2, MS pp. 830–832.

* Limits of exponentially growing quantities: a function whose derivative tends to `c > 0` tends
  to `+∞` (`acemogluGuerrieri_tendsto_atTop_of_deriv`), to `−∞` if `c < 0`
  (`acemogluGuerrieri_tendsto_atBot_of_deriv`); a function that stays bounded and whose derivative
  converges has derivative limit `0` (`acemogluGuerrieri_deriv_limit_eq_zero`); so two positive
  quantities whose ratio stays bounded away from `0` and `∞` have the same asymptotic growth rate
  (`acemogluGuerrieri_growth_eq_of_ratio_bounded`).
* Proposition 20.9: (20.60) `equation_20_60`, (20.61) `equation_20_61` (log-differentiating
  (20.42)–(20.43)), `proposition_20_9`.
* (20.62): the growth rate of aggregate output is the weighted average of the sectoral rates
  (`equation_20_62`).
* Proposition 20.10: `g* = min{g₁*, g₂*}` if `ε < 1`, `max` if `ε > 1` (`proposition_20_10`),
  from the weight lemmas `acemogluGuerrieri_weighted_tendsto`.
* (20.46) asymptotically: if `Y₁/Y₂ → 0` then `κ → 1` when `ε < 1` and `κ → 0` when `ε > 1`
  (`acemogluGuerrieri_kappa_tendsto_one`, `acemogluGuerrieri_kappa_tendsto_zero`); with `κ → 1`,
  `λ → 1` and `σ_K → α₁` (`acemogluGuerrieri_lam_tendsto_one`, `acemogluGuerrieri_sigmaK_tendsto`).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set AcemogluGuerrieri

section AcemogluGuerrieriGrowth

variable {E : AcemogluGuerrieri}

/-- A function whose derivative tends to `c > 0` tends to `+∞`. -/
theorem acemogluGuerrieri_tendsto_atTop_of_deriv {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hlim : Tendsto f' atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto f atTop atTop := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (half_lt_self hc)))
  have hbound : ∀ t, T < t → f T + c / 2 * (t - T) ≤ f t := by
    intro t ht
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' ht
      (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
    have h1 := hT ξ hξ.1.le
    rw [hξe, lt_div_iff₀ (by linarith)] at h1
    linarith
  have hlin : Tendsto (fun t => f T + c / 2 * (t - T)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (f T - c / 2 * T)
      (tendsto_id.const_mul_atTop (by linarith : 0 < c / 2))).congr fun t => by simp only [id]; ring
  exact tendsto_atTop_mono' _ (eventually_atTop.2 ⟨T + 1, fun t ht => hbound t (by linarith)⟩)
    hlin

/-- A function whose derivative tends to `c < 0` tends to `−∞`. -/
theorem acemogluGuerrieri_tendsto_atBot_of_deriv {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hlim : Tendsto f' atTop (𝓝 c)) (hc : c < 0) :
    Tendsto f atTop atBot := by
  have := acemogluGuerrieri_tendsto_atTop_of_deriv (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t => (hf t).neg) hlim.neg (by linarith)
  exact Filter.tendsto_neg_atTop_iff.1 this

/-- A function that stays bounded on a tail and whose derivative converges has derivative limit
zero. -/
theorem acemogluGuerrieri_deriv_limit_eq_zero {f f' : ℝ → ℝ} {c M : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hlim : Tendsto f' atTop (𝓝 c))
    (hbdd : ∀ᶠ t in atTop, |f t| ≤ M) : c = 0 := by
  by_contra hc
  rcases lt_or_gt_of_ne hc with h | h
  · have := (acemogluGuerrieri_tendsto_atBot_of_deriv hf hlim h).eventually
      (eventually_lt_atBot (-M))
    obtain ⟨t, h1, h2⟩ := (this.and hbdd).exists
    linarith [neg_abs_le (f t)]
  · have := (acemogluGuerrieri_tendsto_atTop_of_deriv hf hlim h).eventually
      (eventually_gt_atTop M)
    obtain ⟨t, h1, h2⟩ := (this.and hbdd).exists
    linarith [le_abs_self (f t)]

/-- If `f → L` and `f′` converges then `f′ → 0`. -/
theorem acemogluGuerrieri_deriv_limit_eq_zero_of_tendsto {f f' : ℝ → ℝ} {c L : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hlim : Tendsto f' atTop (𝓝 c))
    (hL : Tendsto f atTop (𝓝 L)) : c = 0 := by
  refine acemogluGuerrieri_deriv_limit_eq_zero (M := |L| + 1) hf hlim ?_
  have := hL.eventually (Metric.ball_mem_nhds L one_pos)
  filter_upwards [this] with t ht
  rw [Real.dist_eq] at ht
  have := abs_sub_abs_le_abs_sub (f t) L
  linarith

/-- The log-derivative of a positive path `X` with `Ẋ = gX`. -/
theorem acemogluGuerrieri_hasDerivAt_log_path {X g : ℝ → ℝ} (hX : ∀ t, 0 < X t)
    (hd : ∀ t, HasDerivAt X (g t * X t) t) (t : ℝ) : HasDerivAt (fun τ => log (X τ)) (g t) t := by
  have := (hd t).log (hX t).ne'
  refine this.congr_deriv ?_
  field_simp [(hX t).ne']

/-- Two positive quantities with converging growth rates whose ratio stays in `[m, M]` with
`m > 0` on a tail grow at the same asymptotic rate. -/
theorem acemogluGuerrieri_growth_eq_of_ratio_bounded {X Y gX gY : ℝ → ℝ} {a b m M : ℝ}
    (hX : ∀ t, 0 < X t) (hY : ∀ t, 0 < Y t) (hXd : ∀ t, HasDerivAt X (gX t * X t) t)
    (hYd : ∀ t, HasDerivAt Y (gY t * Y t) t) (ha : Tendsto gX atTop (𝓝 a))
    (hb : Tendsto gY atTop (𝓝 b)) (hm : 0 < m)
    (hbdd : ∀ᶠ t in atTop, m ≤ X t / Y t ∧ X t / Y t ≤ M) : a = b := by
  have hd : ∀ t, HasDerivAt (fun τ => log (X τ) - log (Y τ)) (gX t - gY t) t := fun t =>
    (acemogluGuerrieri_hasDerivAt_log_path hX hXd t).sub
      (acemogluGuerrieri_hasDerivAt_log_path hY hYd t)
  have := acemogluGuerrieri_deriv_limit_eq_zero (M := |log m| + |log M|) hd (ha.sub hb) ?_
  · linarith
  filter_upwards [hbdd] with t ⟨h1, h2⟩
  have hpos : 0 < X t / Y t := lt_of_lt_of_le hm h1
  rw [← log_div (hX t).ne' (hY t).ne', abs_le]
  constructor
  · have := log_le_log hm h1
    linarith [neg_abs_le (log m), abs_nonneg (log M)]
  · have := log_le_log hpos h2
    linarith [le_abs_self (log M), abs_nonneg (log m)]

/-- Acemoglu, (20.60), MS p. 831: log-differentiating (20.42),
`g/ε + ((ε−1)/ε)g₁ − n₁ = g/ε + ((ε−1)/ε)g₂ − n₂`. -/
theorem equation_20_60 (hv : E.Valid) {Y Y₁ Y₂ L₁ L₂ g g₁ g₂ n₁ n₂ : ℝ → ℝ} {t : ℝ}
    (hY : ∀ τ, 0 < Y τ) (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ) (hL₁ : ∀ τ, 0 < L₁ τ)
    (hL₂ : ∀ τ, 0 < L₂ τ) (hYd : ∀ τ, HasDerivAt Y (g τ * Y τ) τ)
    (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ) (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ)
    (hL₁d : ∀ τ, HasDerivAt L₁ (n₁ τ * L₁ τ) τ) (hL₂d : ∀ τ, HasDerivAt L₂ (n₂ τ * L₂ τ) τ)
    (h42 : ∀ τ, E.γ * (1 - E.α₁) * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / L₁ τ) =
      (1 - E.γ) * (1 - E.α₂) * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / L₂ τ)) :
    g t / E.ε + (E.ε - 1) / E.ε * g₁ t - n₁ t = g t / E.ε + (E.ε - 1) / E.ε * g₂ t - n₂ t := by
  have he := hv.ε_pos
  have ha1 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have ha2 : 0 < 1 - E.α₂ := by linarith [hv.α₂_lt_one]
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have lg : ∀ {X : ℝ → ℝ} {gX : ℝ → ℝ}, (∀ τ, 0 < X τ) → (∀ τ, HasDerivAt X (gX τ * X τ) τ) →
      HasDerivAt (fun τ => log (X τ)) (gX t) t :=
    fun hX hXd => acemogluGuerrieri_hasDerivAt_log_path hX hXd t
  have e : ∀ {c : ℝ} {Ys Ls : ℝ → ℝ}, 0 < c → (∀ τ, 0 < Ys τ) → (∀ τ, 0 < Ls τ) →
      (fun τ => log (c * (Y τ / Ys τ) ^ (1 / E.ε) * (Ys τ / Ls τ))) =
        fun τ => log c + 1 / E.ε * (log (Y τ) - log (Ys τ)) + (log (Ys τ) - log (Ls τ)) := by
    intro c Ys Ls hc hYs hLs
    funext τ
    have := hY τ; have := hYs τ; have := hLs τ
    rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
      log_rpow (by positivity), log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity)]
  have d1 := (((lg hY hYd).sub (lg hY₁ hY₁d)).const_mul (1 / E.ε)).const_add
    (log (E.γ * (1 - E.α₁))) |>.add ((lg hY₁ hY₁d).sub (lg hL₁ hL₁d))
  have d2 := (((lg hY hYd).sub (lg hY₂ hY₂d)).const_mul (1 / E.ε)).const_add
    (log ((1 - E.γ) * (1 - E.α₂))) |>.add ((lg hY₂ hY₂d).sub (lg hL₂ hL₂d))
  have d1' : HasDerivAt (fun τ => log (E.γ * (1 - E.α₁) * (Y τ / Y₁ τ) ^ (1 / E.ε) *
      (Y₁ τ / L₁ τ))) (1 / E.ε * (g t - g₁ t) + (g₁ t - n₁ t)) t := by
    rw [e (by positivity) hY₁ hL₁]; exact d1
  have d2' : HasDerivAt (fun τ => log (E.γ * (1 - E.α₁) * (Y τ / Y₁ τ) ^ (1 / E.ε) *
      (Y₁ τ / L₁ τ))) (1 / E.ε * (g t - g₂ t) + (g₂ t - n₂ t)) t := by
    have hfun : (fun τ => log (E.γ * (1 - E.α₁) * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / L₁ τ))) =
        fun τ => log ((1 - E.γ) * (1 - E.α₂) * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / L₂ τ)) :=
      funext fun τ => by rw [h42 τ]
    rw [hfun, e (by positivity) hY₂ hL₂]; exact d2
  have := d1'.unique d2'
  field_simp at this ⊢
  linarith

/-- Acemoglu, (20.61), MS p. 831: log-differentiating (20.43),
`g/ε + ((ε−1)/ε)g₁ − z₁ = g/ε + ((ε−1)/ε)g₂ − z₂`. -/
theorem equation_20_61 (hv : E.Valid) {Y Y₁ Y₂ K₁ K₂ g g₁ g₂ z₁ z₂ : ℝ → ℝ} {t : ℝ}
    (hY : ∀ τ, 0 < Y τ) (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ) (hK₁ : ∀ τ, 0 < K₁ τ)
    (hK₂ : ∀ τ, 0 < K₂ τ) (hYd : ∀ τ, HasDerivAt Y (g τ * Y τ) τ)
    (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ) (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ)
    (hK₁d : ∀ τ, HasDerivAt K₁ (z₁ τ * K₁ τ) τ) (hK₂d : ∀ τ, HasDerivAt K₂ (z₂ τ * K₂ τ) τ)
    (h43 : ∀ τ, E.γ * E.α₁ * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / K₁ τ) =
      (1 - E.γ) * E.α₂ * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / K₂ τ)) :
    g t / E.ε + (E.ε - 1) / E.ε * g₁ t - z₁ t = g t / E.ε + (E.ε - 1) / E.ε * g₂ t - z₂ t := by
  have he := hv.ε_pos
  have ha1 := hv.α₁_pos
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have lg : ∀ {X : ℝ → ℝ} {gX : ℝ → ℝ}, (∀ τ, 0 < X τ) → (∀ τ, HasDerivAt X (gX τ * X τ) τ) →
      HasDerivAt (fun τ => log (X τ)) (gX t) t :=
    fun hX hXd => acemogluGuerrieri_hasDerivAt_log_path hX hXd t
  have e : ∀ {c : ℝ} {Ys Ks : ℝ → ℝ}, 0 < c → (∀ τ, 0 < Ys τ) → (∀ τ, 0 < Ks τ) →
      (fun τ => log (c * (Y τ / Ys τ) ^ (1 / E.ε) * (Ys τ / Ks τ))) =
        fun τ => log c + 1 / E.ε * (log (Y τ) - log (Ys τ)) + (log (Ys τ) - log (Ks τ)) := by
    intro c Ys Ks hc hYs hKs
    funext τ
    have := hY τ; have := hYs τ; have := hKs τ
    rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
      log_rpow (by positivity), log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity)]
  have d1 := (((lg hY hYd).sub (lg hY₁ hY₁d)).const_mul (1 / E.ε)).const_add
    (log (E.γ * E.α₁)) |>.add ((lg hY₁ hY₁d).sub (lg hK₁ hK₁d))
  have d2 := (((lg hY hYd).sub (lg hY₂ hY₂d)).const_mul (1 / E.ε)).const_add
    (log ((1 - E.γ) * E.α₂)) |>.add ((lg hY₂ hY₂d).sub (lg hK₂ hK₂d))
  have d1' : HasDerivAt (fun τ => log (E.γ * E.α₁ * (Y τ / Y₁ τ) ^ (1 / E.ε) *
      (Y₁ τ / K₁ τ))) (1 / E.ε * (g t - g₁ t) + (g₁ t - z₁ t)) t := by
    rw [e (by positivity) hY₁ hK₁]; exact d1
  have d2' : HasDerivAt (fun τ => log (E.γ * E.α₁ * (Y τ / Y₁ τ) ^ (1 / E.ε) *
      (Y₁ τ / K₁ τ))) (1 / E.ε * (g t - g₂ t) + (g₂ t - z₂ t)) t := by
    have hfun : (fun τ => log (E.γ * E.α₁ * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / K₁ τ))) =
        fun τ => log ((1 - E.γ) * E.α₂ * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / K₂ τ)) :=
      funext fun τ => by rw [h43 τ]
    rw [hfun, e (by positivity) hY₂ hK₂]; exact d2
  have := d1'.unique d2'
  field_simp at this ⊢
  linarith

/-- Acemoglu, Proposition 20.9, MS p. 831: along an equilibrium path,
`n₁ − n₂ = z₁ − z₂ = (ε − 1)(g₁ − g₂)/ε`; hence if `ε < 1`, `n₁ > n₂ ⇔ z₁ > z₂ ⇔ g₁ < g₂` (and
likewise for `=`), and if `ε > 1`, `n₁ > n₂ ⇔ z₁ > z₂ ⇔ g₁ > g₂`. -/
theorem proposition_20_9 (hv : E.Valid) {Y Y₁ Y₂ L₁ L₂ K₁ K₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ → ℝ}
    {t : ℝ} (hY : ∀ τ, 0 < Y τ) (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ)
    (hL₁ : ∀ τ, 0 < L₁ τ) (hL₂ : ∀ τ, 0 < L₂ τ) (hK₁ : ∀ τ, 0 < K₁ τ) (hK₂ : ∀ τ, 0 < K₂ τ)
    (hYd : ∀ τ, HasDerivAt Y (g τ * Y τ) τ) (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ)
    (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ) (hL₁d : ∀ τ, HasDerivAt L₁ (n₁ τ * L₁ τ) τ)
    (hL₂d : ∀ τ, HasDerivAt L₂ (n₂ τ * L₂ τ) τ) (hK₁d : ∀ τ, HasDerivAt K₁ (z₁ τ * K₁ τ) τ)
    (hK₂d : ∀ τ, HasDerivAt K₂ (z₂ τ * K₂ τ) τ)
    (h42 : ∀ τ, E.γ * (1 - E.α₁) * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / L₁ τ) =
      (1 - E.γ) * (1 - E.α₂) * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / L₂ τ))
    (h43 : ∀ τ, E.γ * E.α₁ * (Y τ / Y₁ τ) ^ (1 / E.ε) * (Y₁ τ / K₁ τ) =
      (1 - E.γ) * E.α₂ * (Y τ / Y₂ τ) ^ (1 / E.ε) * (Y₂ τ / K₂ τ)) :
    n₁ t - n₂ t = (E.ε - 1) * (g₁ t - g₂ t) / E.ε ∧
      z₁ t - z₂ t = (E.ε - 1) * (g₁ t - g₂ t) / E.ε ∧
      (E.ε < 1 → ((n₂ t < n₁ t ↔ z₂ t < z₁ t) ∧ (z₂ t < z₁ t ↔ g₁ t < g₂ t)) ∧
        ((n₁ t = n₂ t ↔ z₁ t = z₂ t) ∧ (z₁ t = z₂ t ↔ g₁ t = g₂ t))) ∧
      (1 < E.ε → ((n₂ t < n₁ t ↔ z₂ t < z₁ t) ∧ (z₂ t < z₁ t ↔ g₂ t < g₁ t)) ∧
        ((n₁ t = n₂ t ↔ z₁ t = z₂ t) ∧ (z₁ t = z₂ t ↔ g₁ t = g₂ t))) := by
  have he := hv.ε_pos
  have h60 := equation_20_60 (t := t) hv hY hY₁ hY₂ hL₁ hL₂ hYd hY₁d hY₂d hL₁d hL₂d h42
  have h61 := equation_20_61 (t := t) hv hY hY₁ hY₂ hK₁ hK₂ hYd hY₁d hY₂d hK₁d hK₂d h43
  have e1 : n₁ t - n₂ t = (E.ε - 1) * (g₁ t - g₂ t) / E.ε := by
    field_simp at h60 ⊢; linarith
  have e2 : z₁ t - z₂ t = (E.ε - 1) * (g₁ t - g₂ t) / E.ε := by
    field_simp at h61 ⊢; linarith
  have hnz : n₁ t - n₂ t = z₁ t - z₂ t := by rw [e1, e2]
  refine ⟨e1, e2, fun hlt => ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun hgt => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · constructor <;> intro h <;> linarith
  · rw [← sub_pos, e2, div_pos_iff_of_pos_right he]
    constructor
    · intro h; by_contra hc; have hc := not_lt.mp hc; nlinarith
    · intro h; nlinarith
  · constructor <;> intro h <;> linarith
  · rw [← sub_eq_zero, e2, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro ((h | h) | h) <;> [linarith; exact h; linarith]
    · intro h; exact Or.inl (Or.inr h)
  · constructor <;> intro h <;> linarith
  · rw [← sub_pos, e2, div_pos_iff_of_pos_right he]
    constructor
    · intro h; by_contra hc; have hc := not_lt.mp hc; nlinarith
    · intro h; nlinarith
  · constructor <;> intro h <;> linarith
  · rw [← sub_eq_zero, e2, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro ((h | h) | h) <;> [linarith; exact h; linarith]
    · intro h; exact Or.inl (Or.inr h)

/-- The weight `w = γY₁^{(ε−1)/ε}/(γY₁^{(ε−1)/ε} + (1−γ)Y₂^{(ε−1)/ε})` of sector 1 in (20.62). -/
noncomputable def AcemogluGuerrieri.weight (E : AcemogluGuerrieri) (y₁ y₂ : ℝ) : ℝ :=
  E.γ * y₁ ^ ((E.ε - 1) / E.ε) /
    (E.γ * y₁ ^ ((E.ε - 1) / E.ε) + (1 - E.γ) * y₂ ^ ((E.ε - 1) / E.ε))

/-- Acemoglu, (20.62), MS p. 832: `Ẏ/Y = w g₁ + (1 − w) g₂` with the weight
`w = γY₁^{(ε−1)/ε}/(γY₁^{(ε−1)/ε} + (1−γ)Y₂^{(ε−1)/ε})` (`ε ≠ 1`). -/
theorem equation_20_62 (hv : E.Valid) (hε : E.ε ≠ 1) {Y₁ Y₂ g₁ g₂ : ℝ → ℝ}
    (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ) (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ)
    (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ) (t : ℝ) :
    HasDerivAt (fun τ => E.cesOutput (Y₁ τ) (Y₂ τ))
      ((E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t) *
        E.cesOutput (Y₁ t) (Y₂ t)) t := by
  have he := hv.ε_pos
  have he1 : E.ε - 1 ≠ 0 := sub_ne_zero.2 hε
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  set r := (E.ε - 1) / E.ε with hr
  have p1 := hY₁ t; have p2 := hY₂ t
  have hS := acemogluGuerrieri_S_pos hv p1 p2
  have d1 := ((hY₁d t).rpow_const (p := r) (Or.inl p1.ne')).const_mul E.γ
  have d2 := ((hY₂d t).rpow_const (p := r) (Or.inl p2.ne')).const_mul (1 - E.γ)
  have dS := (d1.add d2).rpow_const (p := E.ε / (E.ε - 1)) (Or.inl hS.ne')
  unfold cesOutput
  refine dS.congr_deriv ?_
  unfold weight
  rw [← hr]
  set a := Y₁ t ^ r
  set b := Y₂ t ^ r
  have ha : Y₁ t ^ (r - 1) = a / Y₁ t := rpow_sub_one p1.ne' r
  have hb : Y₂ t ^ (r - 1) = b / Y₂ t := rpow_sub_one p2.ne' r
  have hSp : (E.γ * a + (1 - E.γ) * b) ^ (E.ε / (E.ε - 1) - 1) =
      (E.γ * a + (1 - E.γ) * b) ^ (E.ε / (E.ε - 1)) / (E.γ * a + (1 - E.γ) * b) :=
    rpow_sub_one hS.ne' _
  rw [ha, hb]
  simp only [Pi.add_apply]
  rw [hSp]
  have hrp : r * (E.ε / (E.ε - 1)) = 1 := by rw [hr]; field_simp
  set P := (E.γ * a + (1 - E.γ) * b) ^ (E.ε / (E.ε - 1))
  calc _ = (E.γ * g₁ t * a + (1 - E.γ) * g₂ t * b) * (r * (E.ε / (E.ε - 1))) * P /
        (E.γ * a + (1 - E.γ) * b) := by field_simp
    _ = _ := by rw [hrp]; field_simp; ring

/-- The sector-1 weight tends to `1` when `r(g₂* − g₁*) < 0` and to `0` when
`r(g₂* − g₁*) > 0`, `r = (ε−1)/ε`. -/
theorem acemogluGuerrieri_weight_tendsto (hv : E.Valid) {Y₁ Y₂ g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ) (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ)
    (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ) (ha : Tendsto g₁ atTop (𝓝 a))
    (hb : Tendsto g₂ atTop (𝓝 b)) :
    ((E.ε - 1) / E.ε * (b - a) < 0 →
        Tendsto (fun t => E.weight (Y₁ t) (Y₂ t)) atTop (𝓝 1)) ∧
      (0 < (E.ε - 1) / E.ε * (b - a) →
        Tendsto (fun t => E.weight (Y₁ t) (Y₂ t)) atTop (𝓝 0)) := by
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  set r := (E.ε - 1) / E.ε
  set ρ : ℝ → ℝ := fun t => (1 - E.γ) * Y₂ t ^ r / (E.γ * Y₁ t ^ r) with hρ
  have hρpos : ∀ t, 0 < ρ t := fun t => by
    have := hY₁ t; have := hY₂ t; simp only [hρ]; positivity
  have hw : ∀ t, E.weight (Y₁ t) (Y₂ t) = (1 + ρ t)⁻¹ := fun t => by
    have := hY₁ t; have := hY₂ t
    unfold weight; simp only [hρ]
    rw [show (E.ε - 1) / E.ε = r from rfl]
    field_simp
  have hlog : ∀ t, HasDerivAt (fun τ => log (ρ τ)) (r * (g₂ t - g₁ t)) t := by
    intro t
    have e : (fun τ => log (ρ τ)) = fun τ => log ((1 - E.γ) / E.γ) + r * (log (Y₂ τ) - log (Y₁ τ))
        := by
      funext τ
      have := hY₁ τ; have := hY₂ τ
      simp only [hρ]
      rw [log_div (by positivity) (by positivity), log_mul hγ1.ne' (by positivity),
        log_mul hγ.ne' (by positivity), log_rpow (by positivity), log_rpow (by positivity),
        log_div hγ1.ne' hγ.ne']
      ring
    rw [e]
    exact (((acemogluGuerrieri_hasDerivAt_log_path hY₂ hY₂d t).sub
      (acemogluGuerrieri_hasDerivAt_log_path hY₁ hY₁d t)).const_mul r).const_add _
  have hlim : Tendsto (fun t => r * (g₂ t - g₁ t)) atTop (𝓝 (r * (b - a))) :=
    (hb.sub ha).const_mul r
  constructor
  · intro hneg
    have h1 := acemogluGuerrieri_tendsto_atBot_of_deriv hlog hlim hneg
    have h2 : Tendsto ρ atTop (𝓝 0) := by
      have := tendsto_exp_atBot.comp h1
      refine this.congr fun t => ?_
      simp only [Function.comp_apply, exp_log (hρpos t)]
    have h3 : Tendsto (fun t => (1 + ρ t)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
      ((h2.const_add 1).inv₀ (by norm_num))
    rw [add_zero, inv_one] at h3
    exact h3.congr fun t => (hw t).symm
  · intro hpos
    have h1 := acemogluGuerrieri_tendsto_atTop_of_deriv hlog hlim hpos
    have h2 : Tendsto ρ atTop atTop := by
      have := tendsto_exp_atTop.comp h1
      refine this.congr fun t => ?_
      simp only [Function.comp_apply, exp_log (hρpos t)]
    have h3 := (tendsto_atTop_add_const_left atTop 1 h2).inv_tendsto_atTop
    exact h3.congr fun t => (hw t).symm

/-- A weighted average `w g₁ + (1 − w) g₂` with `w ∈ [0,1]` converges to the common limit when
`g₁* = g₂*`. -/
theorem acemogluGuerrieri_weighted_tendsto_eq {w g₁ g₂ : ℝ → ℝ} {a : ℝ}
    (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1) (h1 : Tendsto g₁ atTop (𝓝 a)) (h2 : Tendsto g₂ atTop (𝓝 a)) :
    Tendsto (fun t => w t * g₁ t + (1 - w t) * g₂ t) atTop (𝓝 a) := by
  have hz : Tendsto (fun t => |g₁ t - a| + |g₂ t - a|) atTop (𝓝 0) := by
    have := ((h1.sub_const a).abs).add ((h2.sub_const a).abs)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hz
  obtain ⟨w0, w1⟩ := hw t
  rw [Real.norm_eq_abs]
  have e : w t * g₁ t + (1 - w t) * g₂ t - a = w t * (g₁ t - a) + (1 - w t) * (g₂ t - a) := by
    ring
  rw [e]
  calc |w t * (g₁ t - a) + (1 - w t) * (g₂ t - a)|
      ≤ |w t * (g₁ t - a)| + |(1 - w t) * (g₂ t - a)| := abs_add_le _ _
    _ = w t * |g₁ t - a| + (1 - w t) * |g₂ t - a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg (by linarith : 0 ≤ 1 - w t)]
    _ ≤ |g₁ t - a| + |g₂ t - a| := by
      nlinarith [abs_nonneg (g₁ t - a), abs_nonneg (g₂ t - a)]

theorem acemogluGuerrieri_weight_mem (hv : E.Valid) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h2 : 0 < y₂) :
    0 ≤ E.weight y₁ y₂ ∧ E.weight y₁ y₂ ≤ 1 := by
  have hγ := hv.γ_pos; have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have hS := acemogluGuerrieri_S_pos hv h1 h2
  unfold weight
  constructor
  · positivity
  · rw [div_le_one hS]
    have : 0 < (1 - E.γ) * y₂ ^ ((E.ε - 1) / E.ε) := by positivity
    linarith

/-- Acemoglu, Proposition 20.10, MS p. 831: if the sectoral growth rates converge to `g₁*`,
`g₂*`, the growth rate of aggregate output converges to `min{g₁*, g₂*}` when `ε < 1` and to
`max{g₁*, g₂*}` when `ε > 1`. -/
theorem proposition_20_10 (hv : E.Valid) {Y₁ Y₂ g₁ g₂ g : ℝ → ℝ} {a b : ℝ}
    (hY₁ : ∀ τ, 0 < Y₁ τ) (hY₂ : ∀ τ, 0 < Y₂ τ) (hY₁d : ∀ τ, HasDerivAt Y₁ (g₁ τ * Y₁ τ) τ)
    (hY₂d : ∀ τ, HasDerivAt Y₂ (g₂ τ * Y₂ τ) τ) (ha : Tendsto g₁ atTop (𝓝 a))
    (hb : Tendsto g₂ atTop (𝓝 b))
    (hY : ∀ τ, HasDerivAt (fun s => E.cesOutput (Y₁ s) (Y₂ s))
      (g τ * E.cesOutput (Y₁ τ) (Y₂ τ)) τ) :
    (E.ε < 1 → Tendsto g atTop (𝓝 (min a b))) ∧ (1 < E.ε → Tendsto g atTop (𝓝 (max a b))) := by
  have he := hv.ε_pos
  have hg : E.ε ≠ 1 → ∀ t,
      g t = E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t := by
    intro hne t
    have h1 := (hY t).unique (equation_20_62 hv hne hY₁ hY₂ hY₁d hY₂d t)
    have hpos := acemogluGuerrieri_cesOutput_pos hv (hY₁ t) (hY₂ t)
    exact mul_right_cancel₀ hpos.ne' h1
  obtain ⟨hw1, hw0⟩ := acemogluGuerrieri_weight_tendsto hv hY₁ hY₂ hY₁d hY₂d ha hb
  have hmem := fun t => acemogluGuerrieri_weight_mem hv (hY₁ t) (hY₂ t)
  have lim1 : Tendsto (fun t => E.weight (Y₁ t) (Y₂ t)) atTop (𝓝 1) →
      Tendsto (fun t => E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t)
        atTop (𝓝 a) := fun h => by
    have := (h.mul ha).add (((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul hb)
    simpa using this
  have lim0 : Tendsto (fun t => E.weight (Y₁ t) (Y₂ t)) atTop (𝓝 0) →
      Tendsto (fun t => E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t)
        atTop (𝓝 b) := fun h => by
    have := (h.mul ha).add (((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul hb)
    simpa using this
  constructor
  · intro hlt
    have hr : (E.ε - 1) / E.ε < 0 := div_neg_of_neg_of_pos (by linarith) he
    have hg' := hg (by linarith)
    rw [show g = fun t => E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t
      from funext hg']
    rcases lt_trichotomy a b with h | h | h
    · rw [min_eq_left h.le]; exact lim1 (hw1 (mul_neg_of_neg_of_pos hr (by linarith)))
    · subst h; rw [min_self]
      exact acemogluGuerrieri_weighted_tendsto_eq hmem ha hb
    · rw [min_eq_right h.le]; exact lim0 (hw0 (mul_pos_of_neg_of_neg hr (by linarith)))
  · intro hgt
    have hr : 0 < (E.ε - 1) / E.ε := div_pos (by linarith) he
    have hg' := hg (by linarith)
    rw [show g = fun t => E.weight (Y₁ t) (Y₂ t) * g₁ t + (1 - E.weight (Y₁ t) (Y₂ t)) * g₂ t
      from funext hg']
    rcases lt_trichotomy a b with h | h | h
    · rw [max_eq_right h.le]; exact lim0 (hw0 (mul_pos hr (by linarith)))
    · subst h; rw [max_self]
      exact acemogluGuerrieri_weighted_tendsto_eq hmem ha hb
    · rw [max_eq_left h.le]; exact lim1 (hw1 (mul_neg_of_pos_of_neg hr (by linarith)))

/-- `β = (1 − ε)/ε > 0` iff `ε < 1`. -/
theorem acemogluGuerrieri_β_pos_iff (hv : E.Valid) : 0 < E.β ↔ E.ε < 1 := by
  unfold β; rw [div_pos_iff_of_pos_right hv.ε_pos, sub_pos]

theorem acemogluGuerrieri_β_neg_iff (hv : E.Valid) : E.β < 0 ↔ 1 < E.ε := by
  unfold β; rw [div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · linarith [hv.ε_pos]
    · linarith
  · intro h; exact Or.inr ⟨by linarith, hv.ε_pos⟩

/-- (20.46) asymptotically: if `log(Y₁/Y₂) → −∞`, then `κ → 1` when `ε < 1` (`β > 0`) and
`κ → 0` when `ε > 1` (`β < 0`). (The proof of Proposition 20.11 says "`ε > 1`" where `κ* = 1`
needs `ε < 1`.) -/
theorem acemogluGuerrieri_kappa_tendsto (hv : E.Valid) {κ X : ℝ → ℝ} (hX : ∀ t, 0 < X t)
    (hκ : ∀ t, κ t = (1 + E.B * X t ^ E.β)⁻¹)
    (hlog : Tendsto (fun t => log (X t)) atTop atBot) :
    (0 < E.β → Tendsto κ atTop (𝓝 1)) ∧ (E.β < 0 → Tendsto κ atTop (𝓝 0)) := by
  have hB := acemogluGuerrieri_B_pos hv
  have hrp : ∀ t, X t ^ E.β = exp (E.β * log (X t)) := fun t => by
    rw [rpow_def_of_pos (hX t), mul_comm]
  constructor
  · intro hβ
    have h1 : Tendsto (fun t => X t ^ E.β) atTop (𝓝 0) := by
      have := tendsto_exp_atBot.comp (hlog.const_mul_atBot hβ)
      exact this.congr fun t => (hrp t).symm
    have h2 := ((h1.const_mul E.B).const_add 1).inv₀ (by norm_num)
    rw [mul_zero, add_zero, inv_one] at h2
    exact h2.congr fun t => (hκ t).symm
  · intro hβ
    have h1 : Tendsto (fun t => X t ^ E.β) atTop atTop := by
      have := tendsto_exp_atTop.comp (hlog.const_mul_atBot_of_neg hβ)
      exact this.congr fun t => (hrp t).symm
    have h2 := (tendsto_atTop_add_const_left atTop 1 (h1.const_mul_atTop hB)).inv_tendsto_atTop
    exact h2.congr fun t => (hκ t).symm

/-- With `κ → 1`, `λ → 1` ((20.47)): `λ* = κ* = 1` (MS p. 833). -/
theorem acemogluGuerrieri_lam_tendsto_one {κ : ℝ → ℝ} (hκ : Tendsto κ atTop (𝓝 1)) :
    Tendsto (fun t => E.lam (κ t)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t => (1 - κ t) / κ t) atTop (𝓝 ((1 - 1) / 1)) :=
    (tendsto_const_nhds.sub hκ).div hκ one_ne_zero
  have h2 := ((h1.const_mul E.c).const_add 1).inv₀ (by norm_num)
  simpa [lam] using h2

/-- With `κ → 0`, `λ → 0` ((20.47)). -/
theorem acemogluGuerrieri_lam_tendsto_zero (hv : E.Valid) {κ : ℝ → ℝ} (hκ0 : ∀ t, 0 < κ t)
    (hκ : Tendsto κ atTop (𝓝 0)) : Tendsto (fun t => E.lam (κ t)) atTop (𝓝 0) := by
  have hc := acemogluGuerrieri_c_pos hv
  have e : ∀ t, E.lam (κ t) = κ t / (κ t + E.c * (1 - κ t)) := fun t => by
    have := hκ0 t
    unfold lam; field_simp
  have hd : Tendsto (fun t => κ t + E.c * (1 - κ t)) atTop (𝓝 (0 + E.c * (1 - 0))) :=
    hκ.add ((tendsto_const_nhds.sub hκ).const_mul E.c)
  have h := hκ.div hd (by simp [hc.ne'])
  simp only [zero_add, sub_zero, mul_one, zero_div] at h
  exact h.congr fun t => (e t).symm

/-- `α₁ < σ_K(κ) < α₂` for `κ ∈ (0,1)`. -/
theorem acemogluGuerrieri_sigmaK_bounds (hv : E.Valid) {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    E.α₁ < E.sigmaK κ ∧ E.sigmaK κ < E.α₂ := by
  have ha := hv.α₁_lt_α₂; have ha1 := hv.α₁_pos
  have hk : 0 < 1 - κ := by linarith
  have hM : 0 < E.α₁ * (1 - κ) + E.α₂ * κ := by nlinarith
  have hlt : E.α₁ * (1 - κ) + E.α₂ * κ < E.α₂ := by nlinarith [mul_lt_mul_of_pos_right ha hk]
  have hgt : E.α₁ < E.α₁ * (1 - κ) + E.α₂ * κ := by nlinarith [mul_lt_mul_of_pos_right ha h0]
  have ha2 : 0 < E.α₂ := by linarith
  unfold sigmaK
  constructor
  · rw [lt_div_iff₀ hM]; nlinarith [mul_lt_mul_of_pos_left hlt ha1]
  · rw [div_lt_iff₀ hM]; nlinarith [mul_lt_mul_of_pos_left hgt ha2]

/-- With `κ → 1`, `σ_K → α₁`: the asymptotic capital share is that of the dominant sector,
`σ_K* = α₁` (MS p. 835). -/
theorem acemogluGuerrieri_sigmaK_tendsto (hv : E.Valid) {κ : ℝ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 1)) : Tendsto (fun t => E.sigmaK (κ t)) atTop (𝓝 E.α₁) := by
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_pos, hv.α₁_lt_α₂]
  have hd : Tendsto (fun t => E.α₁ * (1 - κ t) + E.α₂ * κ t) atTop
      (𝓝 (E.α₁ * (1 - 1) + E.α₂ * 1)) :=
    ((tendsto_const_nhds.sub hκ).const_mul E.α₁).add (hκ.const_mul E.α₂)
  have h := (tendsto_const_nhds (x := E.α₁ * E.α₂)).div hd (by simp [ha2.ne'])
  have e : E.α₁ * E.α₂ / (E.α₁ * (1 - 1) + E.α₂ * 1) = E.α₁ := by
    rw [sub_self, mul_zero, zero_add, mul_one, mul_div_assoc, div_self ha2.ne', mul_one]
  rw [e] at h
  exact h.congr fun t => rfl

/-- With `κ → 0`, `σ_K → α₂`: when sector 2 dominates, `σ_K* = α₂` (MS p. 835). -/
theorem acemogluGuerrieri_sigmaK_tendsto_zero (hv : E.Valid) {κ : ℝ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 0)) : Tendsto (fun t => E.sigmaK (κ t)) atTop (𝓝 E.α₂) := by
  have ha1 := hv.α₁_pos
  have hd : Tendsto (fun t => E.α₁ * (1 - κ t) + E.α₂ * κ t) atTop
      (𝓝 (E.α₁ * (1 - 0) + E.α₂ * 0)) :=
    ((tendsto_const_nhds.sub hκ).const_mul E.α₁).add (hκ.const_mul E.α₂)
  have h := (tendsto_const_nhds (x := E.α₁ * E.α₂)).div hd (by simp [ha1.ne'])
  have e : E.α₁ * E.α₂ / (E.α₁ * (1 - 0) + E.α₂ * 0) = E.α₂ := by
    rw [sub_zero, mul_zero, add_zero, mul_one, mul_comm, mul_div_assoc, div_self ha1.ne',
      mul_one]
  rw [e] at h
  exact h.congr fun t => rfl

end AcemogluGuerrieriGrowth

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Acemoglu–Guerrieri: the constant growth path (Acemoglu §20.2.2, Proposition 20.11)

Acemoglu, *Introduction to Modern Economic Growth*, §20.2.2, MS pp. 832–835, and Exercises
20.14–20.15 (MS p. 846).

* The asymptotic system of a constant growth path in which sector `d` is dominant (`g* = g_d*`,
  `n_d* = n`, `z_d* = g*`) has the unique solution (20.65)–(20.68)
  (`acemogluGuerrieri_dominant_rates`): `g* = n + a_d/(1−α_d)`,
  `z_o* = n − (1−ε)a_o + (1+(1−ε)(1−α_o))a_d/(1−α_d)`,
  `g_o* = n + εa_o + (1−ε(1−α_o))a_d/(1−α_d)`, `n_o* = n − (1−ε)(1−α_o)(a_o/(1−α_o) − a_d/(1−α_d))`.
* Condition (20.64) (`equation_20_64`) and its consequence `(1−ε)(a₂/(1−α₂) − a₁/(1−α₁)) > 0`.
* (20.65)–(20.68) with sector 1 dominant: `equation_20_65`, `equation_20_66`, `equation_20_68`;
  (20.67) corrected (`equation_20_67`: `g₂* − g* = ε(1−α₂)(a₂/(1−α₂) − a₁/(1−α₁))`, so
  `g₂* > g*` in case (i) of (20.64) but `g₂* < g*` in case (ii)); as printed false
  (`equation_20_67_printed_false`).
* The proof's configuration (1) (sector 2 dominant): the corrected (20.70)
  (`equation_20_70`; printed with `a₁/(1−α₁)` in place of `a₂/(1−α₂)`,
  `equation_20_70_printed_false`), and its inconsistency with Proposition 20.10 under (20.64)
  (`acemogluGuerrieri_sector2_dominance_impossible`).
* The transversality condition: (20.69) sufficient (`equation_20_69`); at equality it can fail
  (`equation_20_69_equality_fails`); TVC forces `z* ≤ r*`
  (`acemogluGuerrieri_tvc_rate_le`); the condition for the CGP is
  `(1−θ)a₁/(1−α₁) < ρ − n`, implied by (20.63) with strict inequality when `θ ≤ 1` or `ρ ≥ n`
  (`equation_20_63`); the printed `r* = θg* + ρ` is wrong when `n ≠ 0`
  (`acemogluGuerrieri_r_star_printed_false`).
* Proposition 20.11 for equilibrium paths (`proposition_20_11`): along any equilibrium path whose
  growth rates converge, under (20.37), (20.64), with `ε ≠ 1`, sector 1 is dominant, `κ → 1`,
  `λ → 1`, `σ_K → α₁`, the limits are (20.65)–(20.68), `ċ/c → a₁/(1−α₁)` and
  `r → r* = ρ + θa₁/(1−α₁)` (Exercise 20.15, `exercise_20_15`). Existence of such a path is not
  proved (Exercise 20.16; programme decision 6).
* Exercise 20.14: (1) the case `ε > 1` (`exercise_20_14_1`); (2) under the converse of (20.64)
  sector 2 is dominant (`exercise_20_14_2`).
* The balanced configuration is excluded by (20.64) (`acemogluGuerrieri_balanced_impossible`);
  "both sectors always grow faster than `n`" (MS p. 835) fails asymptotically in case (ii)
  (`acemogluGuerrieri_sector2_growth_below_n`).
* Path-level tools: `acemogluGuerrieri_cd_growth` (log-differentiating (20.36)),
  `acemogluGuerrieri_sum_growth`, `acemogluGuerrieri_rate_eq_of_ratio_tendsto`,
  `acemogluGuerrieri_kappa_tendsto'`; the book's argument for `g_C* = g*` ("capital would grow
  more than exponentially") is replaced by `C/K → r*/α₁ − g* > 0`, which uses the TVC.
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set AcemogluGuerrieri

section AcemogluGuerrieriCGP

/-- The asymptotic system when sector `d` (with `a_d, α_d`) is dominant and `o` is the other
sector: (20.36) log-differentiated, (20.60), (20.61), `g* = g_d*`, `n_d* = n`, `z_d* = g*`. Its
unique solution is (20.65)–(20.68) (with `d = 1`, `o = 2`) or the formulas of configuration (1)
of the proof (with `d = 2`, `o = 1`). -/
theorem acemogluGuerrieri_dominant_rates {ε n a_d a_o α_d α_o g g_d g_o n_d n_o z_d z_o : ℝ}
    (hε : 0 < ε) (hαd : α_d < 1) (hαo : α_o < 1)
    (hd : g_d = a_d + α_d * z_d + (1 - α_d) * n_d)
    (ho : g_o = a_o + α_o * z_o + (1 - α_o) * n_o)
    (h60 : g / ε + (ε - 1) / ε * g_d - n_d = g / ε + (ε - 1) / ε * g_o - n_o)
    (h61 : g / ε + (ε - 1) / ε * g_d - z_d = g / ε + (ε - 1) / ε * g_o - z_o)
    (hdom : g = g_d) (hn : n_d = n) (hz : z_d = g) :
    g = n + a_d / (1 - α_d) ∧
      z_o = n - (1 - ε) * a_o + (1 + (1 - ε) * (1 - α_o)) * (a_d / (1 - α_d)) ∧
      g_o = n + ε * a_o + (1 - ε * (1 - α_o)) * (a_d / (1 - α_d)) ∧
      n_o = n - (1 - ε) * (1 - α_o) * (a_o / (1 - α_o) - a_d / (1 - α_d)) := by
  have hd1 : (1 - α_d) ≠ 0 := by linarith
  have ho1 : (1 - α_o) ≠ 0 := by linarith
  subst hn
  rw [hz, ← hdom] at hd
  rw [hz, ← hdom] at h61
  have e1 : (1 - α_d) * (g - n_d) = a_d := by linear_combination hd
  have hG : g = n_d + a_d / (1 - α_d) := by
    field_simp; linear_combination e1
  have e2 : ε * z_o = g + (ε - 1) * g_o := by
    field_simp at h61; linear_combination h61
  have e3 : n_o = z_o - g + n_d := by
    have := h60; rw [← hdom] at this; linarith
  have e4 : g_o = ε * a_o + g - ε * (1 - α_o) * (g - n_d) := by
    linear_combination ε * ho + ε * (1 - α_o) * e3 + e2
  have hgo : g_o = n_d + ε * a_o + (1 - ε * (1 - α_o)) * (a_d / (1 - α_d)) := by
    rw [e4, hG]; ring
  have hzo : z_o = n_d - (1 - ε) * a_o + (1 + (1 - ε) * (1 - α_o)) * (a_d / (1 - α_d)) := by
    have : z_o = (g + (ε - 1) * g_o) / ε := by field_simp; linear_combination e2
    rw [this, hgo, hG]; field_simp; ring
  refine ⟨hG, hzo, hgo, ?_⟩
  rw [e3, hzo, hG]; field_simp; ring

/-- The asymptotic relations of a constant growth path: (20.36) log-differentiated in the
limit for both sectors and the limits of (20.60)–(20.61). -/
structure AcemogluGuerrieriAsymptotic (ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ) : Prop where
  h36₁ : g₁ = a₁ + α₁ * z₁ + (1 - α₁) * n₁
  h36₂ : g₂ = a₂ + α₂ * z₂ + (1 - α₂) * n₂
  h60 : g / ε + (ε - 1) / ε * g₁ - n₁ = g / ε + (ε - 1) / ε * g₂ - n₂
  h61 : g / ε + (ε - 1) / ε * g₁ - z₁ = g / ε + (ε - 1) / ε * g₂ - z₂

/-- Acemoglu, (20.64), MS p. 832: either `a₁/(1−α₁) < a₂/(1−α₂)` and `ε < 1`, or
`a₁/(1−α₁) > a₂/(1−α₂)` and `ε > 1`. -/
def equation_20_64 (ε a₁ a₂ α₁ α₂ : ℝ) : Prop :=
  (a₁ / (1 - α₁) < a₂ / (1 - α₂) ∧ ε < 1) ∨ (a₂ / (1 - α₂) < a₁ / (1 - α₁) ∧ 1 < ε)

/-- Under (20.64), `(1 − ε)(a₂/(1−α₂) − a₁/(1−α₁)) > 0`. -/
theorem acemogluGuerrieri_64_pos {ε a₁ a₂ α₁ α₂ : ℝ} (h : equation_20_64 ε a₁ a₂ α₁ α₂) :
    0 < (1 - ε) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem acemogluGuerrieri_64_ne_one {ε a₁ a₂ α₁ α₂ : ℝ} (h : equation_20_64 ε a₁ a₂ α₁ α₂) :
    ε ≠ 1 := by
  rintro rfl
  have := acemogluGuerrieri_64_pos h
  simp at this

/-- Acemoglu, Proposition 20.11, (20.65)–(20.68), MS p. 833, with sector 1 dominant (`g* = g₁*`,
`n₁* = n`, `z₁* = g*`): `g* = g₁* = z₁* = n + a₁/(1−α₁)` (20.65); `z₂*` as in (20.66) and
`z₂* < g*`; `g₂*` as in (20.67), with `g₂* − g* = ε(1−α₂)(a₂/(1−α₂) − a₁/(1−α₁))` (so
`g₂* > g*` in case (i) of (20.64) and `g₂* < g*` in case (ii)); `n₂*` as in (20.68) and
`n₂* < n₁* = n`. The dominance is consistent with Proposition 20.10: `g* = min{g₁*, g₂*}` if
`ε < 1`, `max` if `ε > 1`. -/
theorem acemogluGuerrieri_sector1_cgp {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε)
    (hα₁ : α₁ < 1) (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    (g = n + a₁ / (1 - α₁) ∧ g₁ = g ∧ z₁ = g) ∧
      (z₂ = n - (1 - ε) * a₂ + (1 + (1 - ε) * (1 - α₂)) * (a₁ / (1 - α₁)) ∧ z₂ < g) ∧
      (g₂ = n + ε * a₂ + (1 - ε * (1 - α₂)) * (a₁ / (1 - α₁)) ∧
        g₂ - g = ε * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) ∧
        (a₁ / (1 - α₁) < a₂ / (1 - α₂) ∧ ε < 1 → g < g₂) ∧
        (a₂ / (1 - α₂) < a₁ / (1 - α₁) ∧ 1 < ε → g₂ < g)) ∧
      (n₁ = n ∧ n₂ = n - (1 - ε) * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) ∧ n₂ < n₁) ∧
      (ε < 1 → g = min g₁ g₂) ∧ (1 < ε → g = max g₁ g₂) := by
  obtain ⟨e65, e66, e67, e68⟩ := acemogluGuerrieri_dominant_rates hε hα₁ hα₂ hs.h36₁ hs.h36₂
    hs.h60 hs.h61 hdom hn hz
  have hpos := acemogluGuerrieri_64_pos h64
  have ho : 0 < 1 - α₂ := by linarith
  have hd : g₂ - g = ε * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) := by
    rw [e67, e65]; field_simp; ring
  have hzn : z₂ - g = -((1 - α₂) * ((1 - ε) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)))) := by
    rw [e66, e65]; field_simp; ring
  refine ⟨⟨e65, hdom.symm, hz⟩, ⟨e66, ?_⟩, ⟨e67, hd, fun ⟨h1, _⟩ => ?_, fun ⟨h1, _⟩ => ?_⟩,
    ⟨hn, e68, ?_⟩, fun hlt => ?_, fun hgt => ?_⟩
  · have : 0 < (1 - α₂) * ((1 - ε) * (a₂ / (1 - α₂) - a₁ / (1 - α₁))) := mul_pos ho hpos
    linarith
  · have : 0 < ε * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) :=
      mul_pos (mul_pos hε ho) (by linarith)
    linarith
  · have : ε * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hε ho) (by linarith)
    linarith
  · rw [hn, e68]
    have : 0 < (1 - α₂) * ((1 - ε) * (a₂ / (1 - α₂) - a₁ / (1 - α₁))) := mul_pos ho hpos
    nlinarith
  · have : a₁ / (1 - α₁) < a₂ / (1 - α₂) := by
      rcases h64 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    have : 0 < g₂ - g := by rw [hd]; exact mul_pos (mul_pos hε ho) (by linarith)
    rw [← hdom, min_eq_left (by linarith)]
  · have : a₂ / (1 - α₂) < a₁ / (1 - α₁) := by
      rcases h64 with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    have : g₂ - g < 0 := by rw [hd]; exact mul_neg_of_pos_of_neg (mul_pos hε ho) (by linarith)
    rw [← hdom, max_eq_left (by linarith)]

/-- Acemoglu, (20.65), MS p. 833: `g* = g_C* = g₁* = z₁* = n + a₁/(1−α₁)`. -/
theorem equation_20_65 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    g = n + a₁ / (1 - α₁) ∧ g₁ = g ∧ z₁ = g :=
  (acemogluGuerrieri_sector1_cgp hε hα₁ hα₂ h64 hs hdom hn hz).1

/-- Acemoglu, (20.66), MS p. 833: `z₂* = n − (1−ε)a₂ + (1+(1−ε)(1−α₂))a₁/(1−α₁) < g*`. -/
theorem equation_20_66 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    z₂ = n - (1 - ε) * a₂ + (1 + (1 - ε) * (1 - α₂)) * (a₁ / (1 - α₁)) ∧ z₂ < g :=
  (acemogluGuerrieri_sector1_cgp hε hα₁ hα₂ h64 hs hdom hn hz).2.1

/-- Acemoglu, (20.67), MS p. 833, corrected: `g₂* = n + εa₂ + (1−ε(1−α₂))a₁/(1−α₁)` with
`g₂* − g* = ε(1−α₂)(a₂/(1−α₂) − a₁/(1−α₁))`: `g₂* > g*` in case (i) of (20.64), `g₂* < g*` in
case (ii). -/
theorem equation_20_67 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    g₂ = n + ε * a₂ + (1 - ε * (1 - α₂)) * (a₁ / (1 - α₁)) ∧
      g₂ - g = ε * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) ∧
      (a₁ / (1 - α₁) < a₂ / (1 - α₂) ∧ ε < 1 → g < g₂) ∧
      (a₂ / (1 - α₂) < a₁ / (1 - α₁) ∧ 1 < ε → g₂ < g) :=
  (acemogluGuerrieri_sector1_cgp hε hα₁ hα₂ h64 hs hdom hn hz).2.2.1

/-- Acemoglu, (20.68), MS p. 833: `n₁* = n`,
`n₂* = n − (1−ε)(1−α₂)(a₂/(1−α₂) − a₁/(1−α₁)) < n₁*`. -/
theorem equation_20_68 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    n₁ = n ∧ n₂ = n - (1 - ε) * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) ∧ n₂ < n₁ :=
  (acemogluGuerrieri_sector1_cgp hε hα₁ hα₂ h64 hs hdom hn hz).2.2.2.1

/-- A concrete solution in case (ii) of (20.64): `ε = 2`, `α₁ = 1/3`, `α₂ = 2/3`, `a₁ = 1`,
`a₂ = 1/4`, `n = 1/100`; `g* = 151/100`, `g₂* = 101/100`, `z₂* = 126/100`, `n₂* = −24/100`. -/
theorem acemogluGuerrieri_case_ii_instance :
    AcemogluGuerrieriAsymptotic 2 1 (1 / 4) (1 / 3) (2 / 3) (151 / 100) (151 / 100) (101 / 100)
      (1 / 100) (-24 / 100) (151 / 100) (126 / 100) ∧ equation_20_64 2 1 (1 / 4) (1 / 3) (2 / 3) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩⟩

/-- (20.67) as printed ("`g₂* > g*`" under (20.37), (20.63), (20.64)) is false: in case (ii)
(`ε = 2`, `α₁ = 1/3`, `α₂ = 2/3`, `a₁ = 1`, `a₂ = 1/4`, `n = 1/100`, `θ = ρ = 1`) the CGP has
`g₂* = 101/100 < g* = 151/100`. -/
theorem equation_20_67_printed_false :
    ¬ ∀ ε n a₁ a₂ α₁ α₂ θ ρ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ, 0 < ε → 0 < α₁ → α₁ < α₂ → α₂ < 1 →
      (1 - θ) * max (a₁ / (1 - α₁)) (a₂ / (1 - α₂)) ≤ ρ - n → equation_20_64 ε a₁ a₂ α₁ α₂ →
      AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ → g = g₁ → n₁ = n →
      z₁ = g → g < g₂ := by
  intro h
  have := h 2 (1 / 100) 1 (1 / 4) (1 / 3) (2 / 3) 1 1 (151 / 100) (151 / 100) (101 / 100)
    (1 / 100) (-24 / 100) (151 / 100) (126 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) acemogluGuerrieri_case_ii_instance.2
    acemogluGuerrieri_case_ii_instance.1 rfl rfl rfl
  norm_num at this

/-- Acemoglu, (20.70), MS p. 834, corrected: in configuration (1) of the proof (sector 2
dominant: `g* = g₂*`, `n₂* = n`, `z₂* = g*`) the unique solution is `g* = n + a₂/(1−α₂)`,
`z₁* = n − (1−ε)a₁ + (1+(1−ε)(1−α₁))a₂/(1−α₂)`, `g₁* = n + εa₁ + (1−ε(1−α₁))a₂/(1−α₂)` (printed
with `a₁/(1−α₁)` in the last terms) and `n₁* = n − (1−ε)(1−α₁)(a₁/(1−α₁) − a₂/(1−α₂))`; moreover
`g₁* − g₂* = ε(1−α₁)(a₁/(1−α₁) − a₂/(1−α₂))`. -/
theorem equation_20_70 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₂) (hn : n₂ = n) (hz : z₂ = g) :
    g = n + a₂ / (1 - α₂) ∧
      z₁ = n - (1 - ε) * a₁ + (1 + (1 - ε) * (1 - α₁)) * (a₂ / (1 - α₂)) ∧
      g₁ = n + ε * a₁ + (1 - ε * (1 - α₁)) * (a₂ / (1 - α₂)) ∧
      n₁ = n - (1 - ε) * (1 - α₁) * (a₁ / (1 - α₁) - a₂ / (1 - α₂)) ∧
      g₁ - g₂ = ε * (1 - α₁) * (a₁ / (1 - α₁) - a₂ / (1 - α₂)) := by
  obtain ⟨e1, e2, e3, e4⟩ := acemogluGuerrieri_dominant_rates hε hα₂ hα₁ hs.h36₂ hs.h36₁
    hs.h60.symm hs.h61.symm hdom hn hz
  refine ⟨e1, e2, e3, e4, ?_⟩
  rw [e3, ← hdom, e1]
  have : (1 - α₁) ≠ 0 := by linarith
  field_simp; ring

/-- (20.70) as printed (`g₁* = n + εa₁ + (1−ε(1−α₁))a₁/(1−α₁)`) is false: with `ε = 1/2`,
`α₁ = 1/3`, `α₂ = 2/3`, `a₁ = a₂ = 1`, `n = 0` the sector-2-dominant solution has `g₁* = 5/2`,
while the printed formula gives `3/2`. -/
theorem equation_20_70_printed_false :
    ¬ ∀ ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ, 0 < ε → α₁ < 1 → α₂ < 1 →
      AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ → g = g₂ → n₂ = n →
      z₂ = g → g₁ = n + ε * a₁ + (1 - ε * (1 - α₁)) * (a₁ / (1 - α₁)) := by
  intro h
  have := h (1 / 2) 0 1 1 (1 / 3) (2 / 3) 3 (5 / 2) 3 (1 / 2) 0 (7 / 2) 3 (by norm_num)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ rfl rfl rfl
  norm_num at this

/-- Configuration (1) of the proof is impossible: under (20.64), a CGP in which sector 2 is
dominant violates Proposition 20.10 (`g* = min{g₁*, g₂*}` for `ε < 1`, `max` for `ε > 1`). -/
theorem acemogluGuerrieri_sector2_dominance_impossible
    {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1) (hα₂ : α₂ < 1)
    (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₂) (hn : n₂ = n) (hz : z₂ = g)
    (h10 : (ε < 1 → g = min g₁ g₂) ∧ (1 < ε → g = max g₁ g₂)) : False := by
  have hd := (equation_20_70 hε hα₁ hα₂ hs hdom hn hz).2.2.2.2
  have ho : 0 < 1 - α₁ := by linarith
  rcases h64 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hneg : g₁ - g₂ < 0 := by
      rw [hd]; exact mul_neg_of_pos_of_neg (mul_pos hε ho) (by linarith)
    have := h10.1 h2
    rw [hdom] at this
    have := min_le_left g₁ g₂
    linarith
  · have hpos : 0 < g₁ - g₂ := by
      rw [hd]; exact mul_pos (mul_pos hε ho) (by linarith)
    have := h10.2 h2
    rw [hdom] at this
    have := le_max_left g₁ g₂
    linarith

/-- The balanced configuration `g₁* = g₂*` with `n₁* = n₂* = n` and `z₁* = z₂* = g*` requires
`a₁/(1−α₁) = a₂/(1−α₂)`, which (20.64) excludes. -/
theorem acemogluGuerrieri_balanced_impossible {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ}
    (hα₁ : α₁ < 1) (hα₂ : α₂ < 1) (h64 : equation_20_64 ε a₁ a₂ α₁ α₂)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (h1 : g₁ = g) (h2 : g₂ = g) (hn₁ : n₁ = n) (hn₂ : n₂ = n) (hz₁ : z₁ = g) (hz₂ : z₂ = g) :
    False := by
  have e1 := hs.h36₁; have e2 := hs.h36₂
  rw [h1, hz₁, hn₁] at e1; rw [h2, hz₂, hn₂] at e2
  have k1 : a₁ / (1 - α₁) = g - n := by
    rw [div_eq_iff (by linarith)]; linarith
  have k2 : a₂ / (1 - α₂) = g - n := by
    rw [div_eq_iff (by linarith)]; linarith
  have := acemogluGuerrieri_64_pos h64
  rw [k1, k2, sub_self, mul_zero] at this
  exact lt_irrefl _ this

/-- `t ↦ log K(t) − ∫₀ᵗ r` has derivative `z − r` (`K̇ = zK`, `r` continuous). -/
theorem acemogluGuerrieri_hasDerivAt_log_discount {K z r : ℝ → ℝ} (hK : ∀ t, 0 < K t)
    (hKd : ∀ t, HasDerivAt K (z t * K t) t) (hr : Continuous r) (t : ℝ) :
    HasDerivAt (fun τ => log (K τ) - ∫ s in (0 : ℝ)..τ, r s) (z t - r t) t :=
  (acemogluGuerrieri_hasDerivAt_log_path hK hKd t).sub
    (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
      (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt)

/-- Acemoglu, (20.69), MS p. 833: if `K̇/K → z*` and `r → r*` with `z* < r*`, the transversality
condition (20.59) `K(t) exp(−∫₀ᵗ r) → 0` holds. -/
theorem equation_20_69 {K z r : ℝ → ℝ} {zs rs : ℝ} (hK : ∀ t, 0 < K t)
    (hKd : ∀ t, HasDerivAt K (z t * K t) t) (hr : Continuous r) (hz : Tendsto z atTop (𝓝 zs))
    (hrl : Tendsto r atTop (𝓝 rs)) (hlt : zs < rs) :
    Tendsto (fun t => K t * exp (-∫ s in (0 : ℝ)..t, r s)) atTop (𝓝 0) := by
  have h := acemogluGuerrieri_tendsto_atBot_of_deriv
    (acemogluGuerrieri_hasDerivAt_log_discount hK hKd hr) (hz.sub hrl) (by linarith)
  refine (tendsto_exp_atBot.comp h).congr fun t => ?_
  simp only [Function.comp_apply, sub_eq_add_neg, exp_add, exp_log (hK t)]

/-- The transversality condition forces `z* ≤ r*`. -/
theorem acemogluGuerrieri_tvc_rate_le {K z r : ℝ → ℝ} {zs rs : ℝ} (hK : ∀ t, 0 < K t)
    (hKd : ∀ t, HasDerivAt K (z t * K t) t) (hr : Continuous r) (hz : Tendsto z atTop (𝓝 zs))
    (hrl : Tendsto r atTop (𝓝 rs))
    (htvc : Tendsto (fun t => K t * exp (-∫ s in (0 : ℝ)..t, r s)) atTop (𝓝 0)) : zs ≤ rs := by
  by_contra hc
  have hc := not_le.mp hc
  have h := acemogluGuerrieri_tendsto_atTop_of_deriv
    (acemogluGuerrieri_hasDerivAt_log_discount hK hKd hr) (hz.sub hrl) (by linarith)
  have h2 : Tendsto (fun t => K t * exp (-∫ s in (0 : ℝ)..t, r s)) atTop atTop := by
    refine (tendsto_exp_atTop.comp h).congr fun t => ?_
    simp only [Function.comp_apply, sub_eq_add_neg, exp_add, exp_log (hK t)]
  exact not_tendsto_nhds_of_tendsto_atTop h2 0 htvc

/-- (20.69) cannot be weakened to `≤`: with `r ≡ r*` and `K(t) = e^{r*t}` the growth rate of `K`
equals `r*` and `K(t) exp(−∫₀ᵗ r) = 1` does not tend to `0` (so with equality in (20.63) the
TVC fails). -/
theorem equation_20_69_equality_fails (rs : ℝ) :
    (∀ t, HasDerivAt (fun τ => exp (rs * τ)) (rs * exp (rs * t)) t) ∧
      ¬ Tendsto (fun t => exp (rs * t) * exp (-∫ _ in (0 : ℝ)..t, rs)) atTop (𝓝 0) := by
  refine ⟨fun t => ?_, ?_⟩
  · have := ((hasDerivAt_id t).const_mul rs).exp
    simpa [mul_comm] using this
  · have e : (fun t => exp (rs * t) * exp (-∫ _ in (0 : ℝ)..t, rs)) = fun _ => 1 := by
      funext t
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← exp_add]
      ring_nf; exact exp_zero
    rw [e]
    intro h
    have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this

/-- Acemoglu, (20.63), MS p. 832: `ρ − n ≥ (1 − θ) max{a₁/(1−α₁), a₂/(1−α₂)}`. -/
def equation_20_63 (ρ n θ a₁ a₂ α₁ α₂ : ℝ) : Prop :=
  (1 - θ) * max (a₁ / (1 - α₁)) (a₂ / (1 - α₂)) ≤ ρ - n

/-- What the CGP of Proposition 20.11 needs for (20.69) is `(1−θ)a₁/(1−α₁) < ρ − n`
(`z* = n + a₁/(1−α₁) < r* = ρ + θa₁/(1−α₁)`). It follows from (20.63) with strict inequality
when `θ ≤ 1` or `ρ ≥ n` (with `a₁ > 0`, `α₁ < 1`); as printed (`≥`) it is not enough
(`equation_20_69_equality_fails`). -/
theorem equation_20_63_strict {ρ n θ a₁ a₂ α₁ α₂ : ℝ} (ha₁ : 0 < a₁) (hα₁ : α₁ < 1)
    (h63 : (1 - θ) * max (a₁ / (1 - α₁)) (a₂ / (1 - α₂)) < ρ - n) (hθ : θ ≤ 1 ∨ n ≤ ρ) :
    (1 - θ) * (a₁ / (1 - α₁)) < ρ - n ∧
      n + a₁ / (1 - α₁) < ρ + θ * (a₁ / (1 - α₁)) := by
  have hG : 0 < a₁ / (1 - α₁) := div_pos ha₁ (by linarith)
  have key : (1 - θ) * (a₁ / (1 - α₁)) < ρ - n := by
    rcases hθ with hθ | hρ
    · have := mul_le_mul_of_nonneg_left (le_max_left (a₁ / (1 - α₁)) (a₂ / (1 - α₂)))
        (by linarith : 0 ≤ 1 - θ)
      linarith
    · rcases le_or_gt θ 1 with hθ | hθ
      · have := mul_le_mul_of_nonneg_left (le_max_left (a₁ / (1 - α₁)) (a₂ / (1 - α₂)))
          (by linarith : 0 ≤ 1 - θ)
        linarith
      · have : (1 - θ) * (a₁ / (1 - α₁)) < 0 := mul_neg_of_neg_of_pos (by linarith) hG
        linarith
  exact ⟨key, by linarith⟩

/-- Without `θ ≤ 1` or `ρ ≥ n`, (20.63) (even strict) does not give the TVC: `θ = 2`,
`a₁/(1−α₁) = 1`, `a₂/(1−α₂) = 3`, `ρ − n = −2`. -/
theorem equation_20_63_insufficient :
    (1 - 2) * max ((1 / 2 : ℝ) / (1 - 1 / 2)) ((3 / 2) / (1 - 1 / 2)) < (0 : ℝ) - 2 ∧
      ¬ ((1 - 2) * ((1 / 2 : ℝ) / (1 - 1 / 2)) < (0 : ℝ) - 2) := by
  norm_num

/-- The asymptotic interest rate from the Euler equation (20.58): if `ċ/c = (r − ρ)/θ` and
`ċ/c → g_c*` then `r → ρ + θ g_c*`. -/
theorem acemogluGuerrieri_r_tendsto {r gc : ℝ → ℝ} {ρ θ gcs : ℝ} (hθ : 0 < θ)
    (heuler : ∀ t, gc t = (r t - ρ) / θ) (hgc : Tendsto gc atTop (𝓝 gcs)) :
    Tendsto r atTop (𝓝 (ρ + θ * gcs)) := by
  have e : r = fun t => ρ + θ * gc t := funext fun t => by rw [heuler t]; field_simp; ring
  rw [e]
  exact (hgc.const_mul θ).const_add ρ

/-- The proof of Proposition 20.11 writes `r* = θg* + ρ`; with `g*` the growth rate of total
output and per-capita consumption growing at `g* − n`, the Euler equation gives
`r* = θ(g* − n) + ρ`, which differs from `θg* + ρ` whenever `θn ≠ 0`. -/
theorem acemogluGuerrieri_r_star_printed_false {ρ θ n gs : ℝ} (hθ : θ ≠ 0) (hn : n ≠ 0) :
    θ * (gs - n) + ρ ≠ θ * gs + ρ := by
  intro h
  have : θ * n = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hθ h
  · exact hn h

variable {E : AcemogluGuerrieri}

/-- Log-differentiating `Y = A K^α L^{1−α}` along paths: `g = a + αz + (1−α)n`. -/
theorem acemogluGuerrieri_cd_growth {A K L Y z n g : ℝ → ℝ} {a α : ℝ} (hA : ∀ t, 0 < A t)
    (hK : ∀ t, 0 < K t) (hL : ∀ t, 0 < L t) (hY : ∀ t, Y t = A t * K t ^ α * L t ^ (1 - α))
    (dA : ∀ t, HasDerivAt A (a * A t) t) (dK : ∀ t, HasDerivAt K (z t * K t) t)
    (dL : ∀ t, HasDerivAt L (n t * L t) t) (dY : ∀ t, HasDerivAt Y (g t * Y t) t) (t : ℝ) :
    g t = a + α * z t + (1 - α) * n t := by
  have pY : ∀ t, 0 < Y t := fun t => by
    rw [hY t]; have := hA t; have := hK t; have := hL t; positivity
  have e : (fun τ => log (Y τ)) = fun τ => log (A τ) + α * log (K τ) + (1 - α) * log (L τ) := by
    funext τ
    have := hA τ; have := hK τ; have := hL τ
    rw [hY τ, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow (hK τ), log_rpow (hL τ)]
  have h1 := acemogluGuerrieri_hasDerivAt_log_path pY dY t
  rw [e] at h1
  have h2 := ((acemogluGuerrieri_hasDerivAt_log_path (g := fun _ => a) hA dA t).add
    ((acemogluGuerrieri_hasDerivAt_log_path hK dK t).const_mul α)).add
    ((acemogluGuerrieri_hasDerivAt_log_path hL dL t).const_mul (1 - α))
  exact h1.unique h2

/-- Growth of a sum: `X = X₁ + X₂` gives `xX = x₁X₁ + x₂X₂`. -/
theorem acemogluGuerrieri_sum_growth {X X₁ X₂ x x₁ x₂ : ℝ → ℝ} (hs : ∀ t, X₁ t + X₂ t = X t)
    (dX : ∀ t, HasDerivAt X (x t * X t) t) (d1 : ∀ t, HasDerivAt X₁ (x₁ t * X₁ t) t)
    (d2 : ∀ t, HasDerivAt X₂ (x₂ t * X₂ t) t) (t : ℝ) :
    x t * X t = x₁ t * X₁ t + x₂ t * X₂ t := by
  have h := (d1 t).add (d2 t)
  have e : X₁ + X₂ = X := funext hs
  rw [e] at h
  exact (dX t).unique h

/-- Two positive quantities whose ratio converges to `c > 0` have the same asymptotic growth
rate. -/
theorem acemogluGuerrieri_rate_eq_of_ratio_tendsto {X Y gX gY : ℝ → ℝ} {a b c : ℝ}
    (hX : ∀ t, 0 < X t) (hY : ∀ t, 0 < Y t) (hXd : ∀ t, HasDerivAt X (gX t * X t) t)
    (hYd : ∀ t, HasDerivAt Y (gY t * Y t) t) (ha : Tendsto gX atTop (𝓝 a))
    (hb : Tendsto gY atTop (𝓝 b)) (hc : 0 < c) (hr : Tendsto (fun t => X t / Y t) atTop (𝓝 c)) :
    a = b := by
  refine acemogluGuerrieri_growth_eq_of_ratio_bounded (m := c / 2) (M := 2 * c) hX hY hXd hYd ha
    hb (by linarith) ?_
  filter_upwards [hr.eventually (Ioo_mem_nhds (by linarith : c / 2 < c)
    (by linarith : c < 2 * c))] with t ht
  exact ⟨ht.1.le, ht.2.le⟩

/-- (20.46) asymptotically, in the form used for Proposition 20.11: if `β log(Y₁/Y₂) → −∞` then
`κ → 1`; if it tends to `+∞` then `κ → 0`. -/
theorem acemogluGuerrieri_kappa_tendsto' (hv : E.Valid) {κ X : ℝ → ℝ} (hX : ∀ t, 0 < X t)
    (hκ : ∀ t, κ t = (1 + E.B * X t ^ E.β)⁻¹) :
    (Tendsto (fun t => E.β * log (X t)) atTop atBot → Tendsto κ atTop (𝓝 1)) ∧
      (Tendsto (fun t => E.β * log (X t)) atTop atTop → Tendsto κ atTop (𝓝 0)) := by
  have hB := acemogluGuerrieri_B_pos hv
  have hrp : ∀ t, X t ^ E.β = exp (E.β * log (X t)) := fun t => by
    rw [rpow_def_of_pos (hX t), mul_comm]
  constructor
  · intro h
    have h1 : Tendsto (fun t => X t ^ E.β) atTop (𝓝 0) :=
      (tendsto_exp_atBot.comp h).congr fun t => (hrp t).symm
    have h2 := ((h1.const_mul E.B).const_add 1).inv₀ (by norm_num)
    rw [mul_zero, add_zero, inv_one] at h2
    exact h2.congr fun t => (hκ t).symm
  · intro h
    have h1 : Tendsto (fun t => X t ^ E.β) atTop atTop :=
      (tendsto_exp_atTop.comp h).congr fun t => (hrp t).symm
    have h2 := (tendsto_atTop_add_const_left atTop 1 (h1.const_mul_atTop hB)).inv_tendsto_atTop
    exact h2.congr fun t => (hκ t).symm

/-- Two convergent functions that agree everywhere have the same limit. -/
theorem acemogluGuerrieri_lim_eq {f h : ℝ → ℝ} {a b : ℝ} (hfh : ∀ t, f t = h t)
    (hf : Tendsto f atTop (𝓝 a)) (hh : Tendsto h atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique (hf.congr hfh) hh

/-- Acemoglu, Proposition 20.11, MS p. 833, for equilibrium paths. Consider an equilibrium path
of the Acemoglu–Guerrieri economy (sectoral technologies (20.36), market clearing (20.39)–(20.40),
the allocation conditions (20.42)–(20.43) with `Y` from (20.34), the interest rate (20.45), the
resource constraint (20.35) with equality, the Euler equation (20.58) and the transversality
condition (20.59)) along which the growth rates `n_s, z_s, K̇/K, ċ/c` converge and the limiting
interest rate `ρ + θ g_c*` is positive. Under (20.37) and (20.64): sector 1 is asymptotically
dominant, `κ → 1`, `λ → 1`, the capital share tends to `σ_K* = α₁`, the limits are
(20.65)–(20.68), per-capita consumption grows at `a₁/(1−α₁)` (so `g_C* = g*`), and
`r → ρ + θa₁/(1−α₁)` (Exercise 20.15). The book's uniqueness argument (configurations (1)–(2)) is
the case analysis of the proof; existence of such a path is Exercise 20.16 (not proved here,
programme decision 6). -/
theorem proposition_20_11 (hv : E.Valid) {n a₁ a₂ ρ θ : ℝ}
    {L K K₁ K₂ L₁ L₂ Y₁ Y₂ A₁ A₂ c r n₁ n₂ z₁ z₂ g₁ g₂ z g gc : ℝ → ℝ}
    {n₁s n₂s z₁s z₂s zs gcs : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ)
    (pL : ∀ t, 0 < L t) (pK₁ : ∀ t, 0 < K₁ t) (pK₂ : ∀ t, 0 < K₂ t) (pL₁ : ∀ t, 0 < L₁ t)
    (pL₂ : ∀ t, 0 < L₂ t) (pA₁ : ∀ t, 0 < A₁ t) (pA₂ : ∀ t, 0 < A₂ t) (pc : ∀ t, 0 < c t)
    (dL : ∀ t, HasDerivAt L (n * L t) t) (dA₁ : ∀ t, HasDerivAt A₁ (a₁ * A₁ t) t)
    (dA₂ : ∀ t, HasDerivAt A₂ (a₂ * A₂ t) t) (dK : ∀ t, HasDerivAt K (z t * K t) t)
    (dK₁ : ∀ t, HasDerivAt K₁ (z₁ t * K₁ t) t) (dK₂ : ∀ t, HasDerivAt K₂ (z₂ t * K₂ t) t)
    (dL₁ : ∀ t, HasDerivAt L₁ (n₁ t * L₁ t) t) (dL₂ : ∀ t, HasDerivAt L₂ (n₂ t * L₂ t) t)
    (dY₁ : ∀ t, HasDerivAt Y₁ (g₁ t * Y₁ t) t) (dY₂ : ∀ t, HasDerivAt Y₂ (g₂ t * Y₂ t) t)
    (dY : ∀ t, HasDerivAt (fun τ => E.cesOutput (Y₁ τ) (Y₂ τ))
      (g t * E.cesOutput (Y₁ t) (Y₂ t)) t)
    (dc : ∀ t, HasDerivAt c (gc t * c t) t)
    (e36₁ : ∀ t, Y₁ t = A₁ t * K₁ t ^ E.α₁ * L₁ t ^ (1 - E.α₁))
    (e36₂ : ∀ t, Y₂ t = A₂ t * K₂ t ^ E.α₂ * L₂ t ^ (1 - E.α₂))
    (e39 : ∀ t, L₁ t + L₂ t = L t) (e40 : ∀ t, K₁ t + K₂ t = K t)
    (e42 : ∀ t, E.γ * (1 - E.α₁) * (E.cesOutput (Y₁ t) (Y₂ t) / Y₁ t) ^ (1 / E.ε) *
        (Y₁ t / L₁ t) =
      (1 - E.γ) * (1 - E.α₂) * (E.cesOutput (Y₁ t) (Y₂ t) / Y₂ t) ^ (1 / E.ε) * (Y₂ t / L₂ t))
    (e43 : ∀ t, E.γ * E.α₁ * (E.cesOutput (Y₁ t) (Y₂ t) / Y₁ t) ^ (1 / E.ε) * (Y₁ t / K₁ t) =
      (1 - E.γ) * E.α₂ * (E.cesOutput (Y₁ t) (Y₂ t) / Y₂ t) ^ (1 / E.ε) * (Y₂ t / K₂ t))
    (e45 : ∀ t, r t = E.γ * E.α₁ * (E.cesOutput (Y₁ t) (Y₂ t) / Y₁ t) ^ (1 / E.ε) *
      (Y₁ t / K₁ t))
    (e35 : ∀ t, z t * K t = E.cesOutput (Y₁ t) (Y₂ t) - L t * c t)
    (e58 : ∀ t, gc t = (r t - ρ) / θ) (hr : Continuous r)
    (e59 : Tendsto (fun t => K t * exp (-∫ s in (0 : ℝ)..t, r s)) atTop (𝓝 0))
    (ln₁ : Tendsto n₁ atTop (𝓝 n₁s)) (ln₂ : Tendsto n₂ atTop (𝓝 n₂s))
    (lz₁ : Tendsto z₁ atTop (𝓝 z₁s)) (lz₂ : Tendsto z₂ atTop (𝓝 z₂s))
    (lz : Tendsto z atTop (𝓝 zs)) (lgc : Tendsto gc atTop (𝓝 gcs))
    (hrs : 0 < ρ + θ * gcs) :
    Tendsto (fun t => K₁ t / K t) atTop (𝓝 1) ∧ Tendsto (fun t => L₁ t / L t) atTop (𝓝 1) ∧
      Tendsto g atTop (𝓝 (n + a₁ / (1 - E.α₁))) ∧ Tendsto g₁ atTop (𝓝 (n + a₁ / (1 - E.α₁))) ∧
      z₁s = n + a₁ / (1 - E.α₁) ∧ zs = n + a₁ / (1 - E.α₁) ∧ n₁s = n ∧
      z₂s = n - (1 - E.ε) * a₂ + (1 + (1 - E.ε) * (1 - E.α₂)) * (a₁ / (1 - E.α₁)) ∧
      Tendsto g₂ atTop (𝓝 (n + E.ε * a₂ + (1 - E.ε * (1 - E.α₂)) * (a₁ / (1 - E.α₁)))) ∧
      n₂s = n - (1 - E.ε) * (1 - E.α₂) * (a₂ / (1 - E.α₂) - a₁ / (1 - E.α₁)) ∧
      Tendsto (fun t => r t * K t / E.cesOutput (Y₁ t) (Y₂ t)) atTop (𝓝 E.α₁) ∧
      gcs = a₁ / (1 - E.α₁) ∧ Tendsto r atTop (𝓝 (ρ + θ * (a₁ / (1 - E.α₁)))) := by
  -- basic facts
  have he := hv.ε_pos
  have hε1 := acemogluGuerrieri_64_ne_one h64
  have hα₁ := hv.α₁_pos
  have hα₁1 : E.α₁ < 1 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have hα₂1 := hv.α₂_lt_one
  have pY₁ : ∀ t, 0 < Y₁ t := fun t => by
    rw [e36₁ t]; have := pA₁ t; have := pK₁ t; have := pL₁ t; positivity
  have pY₂ : ∀ t, 0 < Y₂ t := fun t => by
    rw [e36₂ t]; have := pA₂ t; have := pK₂ t; have := pL₂ t; positivity
  have pY : ∀ t, 0 < E.cesOutput (Y₁ t) (Y₂ t) := fun t =>
    acemogluGuerrieri_cesOutput_pos hv (pY₁ t) (pY₂ t)
  have pK : ∀ t, 0 < K t := fun t => by rw [← e40 t]; linarith [pK₁ t, pK₂ t]
  -- sectoral growth rates
  have hg₁ := acemogluGuerrieri_cd_growth pA₁ pK₁ pL₁ e36₁ dA₁ dK₁ dL₁ dY₁
  have hg₂ := acemogluGuerrieri_cd_growth pA₂ pK₂ pL₂ e36₂ dA₂ dK₂ dL₂ dY₂
  set g₁s := a₁ + E.α₁ * z₁s + (1 - E.α₁) * n₁s with hg₁s
  set g₂s := a₂ + E.α₂ * z₂s + (1 - E.α₂) * n₂s with hg₂s
  have lg₁ : Tendsto g₁ atTop (𝓝 g₁s) :=
    (((lz₁.const_mul E.α₁).const_add a₁).add (ln₁.const_mul (1 - E.α₁))).congr
      fun t => (hg₁ t).symm
  have lg₂ : Tendsto g₂ atTop (𝓝 g₂s) :=
    (((lz₂.const_mul E.α₂).const_add a₂).add (ln₂.const_mul (1 - E.α₂))).congr
      fun t => (hg₂ t).symm
  -- Proposition 20.10
  have h10 := proposition_20_10 hv pY₁ pY₂ dY₁ dY₂ lg₁ lg₂ dY
  obtain ⟨gs, lg, hrule⟩ : ∃ gs, Tendsto g atTop (𝓝 gs) ∧
      ((E.ε < 1 → gs = min g₁s g₂s) ∧ (1 < E.ε → gs = max g₁s g₂s)) := by
    rcases lt_or_gt_of_ne hε1 with h | h
    · exact ⟨_, h10.1 h, fun _ => rfl, fun h' => absurd h' (by linarith)⟩
    · exact ⟨_, h10.2 h, fun h' => absurd h' (by linarith), fun _ => rfl⟩
  -- (20.60), (20.61) in the limit
  have pYf : ∀ τ, 0 < (fun s => E.cesOutput (Y₁ s) (Y₂ s)) τ := pY
  have h60 : gs / E.ε + (E.ε - 1) / E.ε * g₁s - n₁s = gs / E.ε + (E.ε - 1) / E.ε * g₂s - n₂s :=
    acemogluGuerrieri_lim_eq (fun t => equation_20_60 hv pYf pY₁ pY₂ pL₁ pL₂ dY dY₁ dY₂ dL₁ dL₂
      e42) (((lg.div_const _).add (lg₁.const_mul _)).sub ln₁)
      (((lg.div_const _).add (lg₂.const_mul _)).sub ln₂)
  have h61 : gs / E.ε + (E.ε - 1) / E.ε * g₁s - z₁s = gs / E.ε + (E.ε - 1) / E.ε * g₂s - z₂s :=
    acemogluGuerrieri_lim_eq (fun t => equation_20_61 hv pYf pY₁ pY₂ pK₁ pK₂ dY dY₁ dY₂ dK₁ dK₂
      e43) (((lg.div_const _).add (lg₁.const_mul _)).sub lz₁)
      (((lg.div_const _).add (lg₂.const_mul _)).sub lz₂)
  have hs : AcemogluGuerrieriAsymptotic E.ε a₁ a₂ E.α₁ E.α₂ gs g₁s g₂s n₁s n₂s z₁s z₂s :=
    ⟨rfl, rfl, h60, h61⟩
  -- the static equilibrium at each date
  have hst : ∀ t, L₁ t / L t = E.lam (K₁ t / K t) ∧ E.StaticEqm (K t) (L t) (A₁ t) (A₂ t)
      (K₁ t / K t) := fun t => by
    have := equation_20_46_47 hv (Y := E.cesOutput (Y₁ t) (Y₂ t)) (pY t) (pA₁ t) (pA₂ t) (pK₁ t)
      (pK₂ t) (pL₁ t) (pL₂ t) (by rw [← e36₁ t, ← e36₂ t]; exact e42 t)
      (by rw [← e36₁ t, ← e36₂ t]; exact e43 t)
    rwa [e39 t, e40 t] at this
  set κ : ℝ → ℝ := fun t => K₁ t / K t with hκdef
  have κ0 : ∀ t, 0 < κ t := fun t => div_pos (pK₁ t) (pK t)
  have κ1 : ∀ t, κ t < 1 := fun t => by
    simp only [hκdef]; rw [div_lt_one (pK t), ← e40 t]; linarith [pK₂ t]
  have hκK : ∀ t, κ t * K t = K₁ t := fun t => by simp only [hκdef]; field_simp [(pK t).ne']
  have hκK2 : ∀ t, (1 - κ t) * K t = K₂ t := fun t => by
    simp only [hκdef]; field_simp [(pK t).ne']; linarith [e40 t]
  have hlamL : ∀ t, E.lam (κ t) * L t = L₁ t := fun t => by
    rw [← (hst t).1]; field_simp [(pL t).ne']
  have hlamL2 : ∀ t, (1 - E.lam (κ t)) * L t = L₂ t := fun t => by
    rw [← (hst t).1]; field_simp [(pL t).ne']; linarith [e39 t]
  have hY₁eq : ∀ t, E.Y₁ (A₁ t) (K t) (L t) (κ t) (E.lam (κ t)) = Y₁ t := fun t => by
    unfold AcemogluGuerrieri.Y₁; rw [hκK, hlamL, e36₁ t]
  have hY₂eq : ∀ t, E.Y₂ (A₂ t) (K t) (L t) (κ t) (E.lam (κ t)) = Y₂ t := fun t => by
    unfold AcemogluGuerrieri.Y₂; rw [hκK2, hlamL2, e36₂ t]
  have hκform : ∀ t, κ t = (1 + E.B * (Y₁ t / Y₂ t) ^ E.β)⁻¹ := fun t => by
    have := (hst t).2.2.2
    rwa [hY₁eq, hY₂eq] at this
  have hσ : ∀ t, r t * K t / E.cesOutput (Y₁ t) (Y₂ t) = E.sigmaK (κ t) := fun t => by
    have h51 := equation_20_51 hv hε1 (pK t) (pL t) (pA₁ t) (pA₂ t) (hst t).2
    rw [hY₁eq, hY₂eq] at h51
    rw [← h51.2, ← h51.1, e45 t, hκK]
  -- the interest rate and `z* = g*`
  set rs := ρ + θ * gcs with hrsdef
  have lr : Tendsto r atTop (𝓝 rs) := acemogluGuerrieri_r_tendsto hθ e58 lgc
  have hgz : gs = zs := by
    have hev := lr.eventually (Ioo_mem_nhds (by linarith : rs / 2 < rs) (by linarith : rs < 2 * rs))
    refine acemogluGuerrieri_growth_eq_of_ratio_bounded (m := rs / 2 / E.α₂)
      (M := 2 * rs / E.α₁) pY pK dY dK lg lz
      (div_pos (by linarith) (by linarith [hv.α₁_lt_α₂])) ?_
    filter_upwards [hev] with t ht
    obtain ⟨b1, b2⟩ := acemogluGuerrieri_sigmaK_bounds hv (κ0 t) (κ1 t)
    have hYK : E.cesOutput (Y₁ t) (Y₂ t) / K t = r t / E.sigmaK (κ t) := by
      rw [← hσ t]; field_simp [(pK t).ne', (pY t).ne']
      have : 0 < r t := by linarith [ht.1]
      field_simp
    have hs0 : 0 < E.sigmaK (κ t) := by linarith
    rw [hYK]
    constructor
    · rw [div_le_div_iff₀ (by linarith [hv.α₁_lt_α₂]) hs0]
      nlinarith [ht.1]
    · rw [div_le_div_iff₀ hs0 hα₁]
      nlinarith [ht.2]
  -- growth of `β log(Y₁/Y₂)` and of the sector shares
  have hlogX : ∀ t, HasDerivAt (fun τ => E.β * log (Y₁ τ / Y₂ τ)) (E.β * (g₁ t - g₂ t)) t :=
    fun t => by
      have e : (fun τ => E.β * log (Y₁ τ / Y₂ τ)) =
          fun τ => E.β * (log (Y₁ τ) - log (Y₂ τ)) := by
        funext τ; rw [log_div (pY₁ τ).ne' (pY₂ τ).ne']
      rw [e]
      exact ((acemogluGuerrieri_hasDerivAt_log_path pY₁ dY₁ t).sub
        (acemogluGuerrieri_hasDerivAt_log_path pY₂ dY₂ t)).const_mul E.β
  have llogX : Tendsto (fun t => E.β * (g₁ t - g₂ t)) atTop (𝓝 (E.β * (g₁s - g₂s))) :=
    (lg₁.sub lg₂).const_mul E.β
  have pX : ∀ t, 0 < Y₁ t / Y₂ t := fun t => div_pos (pY₁ t) (pY₂ t)
  obtain ⟨hκ1, hκ0⟩ := acemogluGuerrieri_kappa_tendsto' hv pX hκform
  have dLc : ∀ t, HasDerivAt (fun τ => L τ * c τ) ((n + gc t) * (L t * c t)) t := fun t => by
    have := (dL t).mul (dc t)
    exact this.congr_deriv (by ring)
  have pLc : ∀ t, 0 < L t * c t := fun t => mul_pos (pL t) (pc t)
  have lconst : Tendsto (fun _ : ℝ => n) atTop (𝓝 n) := tendsto_const_nhds
  have hβ0 : E.β ≠ 0 := by
    unfold AcemogluGuerrieri.β; exact div_ne_zero (sub_ne_zero.2 (Ne.symm hε1)) he.ne'
  rcases lt_trichotomy (E.β * (g₁s - g₂s)) 0 with hneg | hzero | hpos
  · -- sector 1 dominant
    have lκ := hκ1 (acemogluGuerrieri_tendsto_atBot_of_deriv hlogX llogX hneg)
    have llam : Tendsto (fun t => L₁ t / L t) atTop (𝓝 1) :=
      (acemogluGuerrieri_lam_tendsto_one lκ).congr fun t => ((hst t).1).symm
    have hn₁ : n₁s = n := acemogluGuerrieri_rate_eq_of_ratio_tendsto pL₁ pL dL₁ dL ln₁ lconst
      one_pos llam
    have hz₁ : z₁s = zs := acemogluGuerrieri_rate_eq_of_ratio_tendsto pK₁ pK dK₁ dK lz₁ lz
      one_pos lκ
    have hdom : gs = g₁s := by
      rcases lt_or_gt_of_ne hε1 with h | h
      · have hb : 0 < E.β := (acemogluGuerrieri_β_pos_iff hv).2 h
        have : g₁s < g₂s := by
          by_contra hc; have hc := not_lt.mp hc; nlinarith
        rw [hrule.1 h, min_eq_left this.le]
      · have hb : E.β < 0 := (acemogluGuerrieri_β_neg_iff hv).2 h
        have : g₂s < g₁s := by
          by_contra hc; have hc := not_lt.mp hc; nlinarith
        rw [hrule.2 h, max_eq_left this.le]
    obtain ⟨⟨e65, -, -⟩, ⟨e66, -⟩, ⟨e67, -⟩, ⟨-, e68, -⟩, -⟩ :=
      acemogluGuerrieri_sector1_cgp he hα₁1 hα₂1 h64 hs hdom hn₁ (by rw [hz₁, hgz])
    -- consumption and the interest rate
    have lσ : Tendsto (fun t => r t * K t / E.cesOutput (Y₁ t) (Y₂ t)) atTop (𝓝 E.α₁) :=
      (acemogluGuerrieri_sigmaK_tendsto hv lκ).congr fun t => (hσ t).symm
    have hzr : zs ≤ rs := acemogluGuerrieri_tvc_rate_le pK dK hr lz lr e59
    have lYK : Tendsto (fun t => E.cesOutput (Y₁ t) (Y₂ t) / K t) atTop (𝓝 (rs / E.α₁)) := by
      have := lr.div lσ hα₁.ne'
      refine this.congr' ?_
      filter_upwards [lr.eventually (lt_mem_nhds hrs)] with t ht
      have : 0 < r t := ht
      simp only [Pi.div_apply]
      field_simp [(pK t).ne', (pY t).ne']
    have lcK : Tendsto (fun t => L t * c t / K t) atTop (𝓝 (rs / E.α₁ - zs)) := by
      refine (lYK.sub lz).congr fun t => ?_
      have := e35 t
      field_simp [(pK t).ne']
      linarith
    have hcpos : 0 < rs / E.α₁ - zs := by
      have : rs < rs / E.α₁ := by rw [lt_div_iff₀ hα₁]; nlinarith
      linarith
    have hgc : n + gcs = zs := acemogluGuerrieri_rate_eq_of_ratio_tendsto pLc pK dLc dK
      (lgc.const_add n) lz hcpos lcK
    have hgcs : gcs = a₁ / (1 - E.α₁) := by linarith
    refine ⟨lκ, llam, ?_, ?_, ?_, ?_, hn₁, ?_, ?_, ?_, lσ, hgcs, ?_⟩
    · rw [← e65]; exact lg
    · rw [← e65, hdom]; exact lg₁
    · rw [hz₁, ← hgz, e65]
    · rw [← hgz, e65]
    · exact e66
    · rw [← e67]; exact lg₂
    · exact e68
    · rw [← hgcs]; exact lr
  · -- balanced case: impossible
    exfalso
    have hgg : g₁s = g₂s := by
      rcases mul_eq_zero.1 hzero with h | h
      · exact absurd h hβ0
      · linarith
    have hgs : gs = g₁s := by
      rcases lt_or_gt_of_ne hε1 with h | h
      · rw [hrule.1 h, hgg, min_self]
      · rw [hrule.2 h, hgg, max_self]
    have hnn : n₁s = n₂s := by rw [hgg] at h60; linarith
    have hzz : z₁s = z₂s := by rw [hgg] at h61; linarith
    have hnw : ∀ t, n = L₁ t / L t * n₁ t + (1 - L₁ t / L t) * n₂ t := fun t => by
      have := acemogluGuerrieri_sum_growth e39 dL dL₁ dL₂ t
      have h2 : L₂ t = L t - L₁ t := by linarith [e39 t]
      rw [h2] at this
      field_simp [(pL t).ne']
      linarith
    have hzw : ∀ t, z t = κ t * z₁ t + (1 - κ t) * z₂ t := fun t => by
      have := acemogluGuerrieri_sum_growth e40 dK dK₁ dK₂ t
      have h2 : K₂ t = K t - K₁ t := by linarith [e40 t]
      rw [h2] at this
      simp only [hκdef]
      field_simp [(pK t).ne']
      linarith
    have hn : n = n₁s := acemogluGuerrieri_lim_eq hnw lconst
      (acemogluGuerrieri_weighted_tendsto_eq (fun t => ⟨(div_pos (pL₁ t) (pL t)).le,
        by rw [div_le_one (pL t), ← e39 t]; linarith [pL₂ t]⟩) ln₁ (hnn ▸ ln₂))
    have hz : zs = z₁s := acemogluGuerrieri_lim_eq hzw lz
      (acemogluGuerrieri_weighted_tendsto_eq (fun t => ⟨(κ0 t).le, (κ1 t).le⟩) lz₁ (hzz ▸ lz₂))
    exact acemogluGuerrieri_balanced_impossible hα₁1 hα₂1 h64 hs hgs.symm (hgg ▸ hgs.symm)
      hn.symm (hnn ▸ hn.symm) (by rw [← hz, ← hgz]) (by rw [← hzz, ← hz, ← hgz])
  · -- sector 2 dominant: impossible
    exfalso
    have lκ := hκ0 (acemogluGuerrieri_tendsto_atTop_of_deriv hlogX llogX hpos)
    have llam : Tendsto (fun t => L₂ t / L t) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub (acemogluGuerrieri_lam_tendsto_zero hv κ0 lκ)
      rw [sub_zero] at this
      refine this.congr fun t => ?_
      rw [← (hst t).1]
      field_simp [(pL t).ne']
      linarith [e39 t]
    have lκ2 : Tendsto (fun t => K₂ t / K t) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub lκ
      rw [sub_zero] at this
      refine this.congr fun t => ?_
      simp only [hκdef]
      field_simp [(pK t).ne']
      linarith [e40 t]
    have hn₂ : n₂s = n := acemogluGuerrieri_rate_eq_of_ratio_tendsto pL₂ pL dL₂ dL ln₂ lconst
      one_pos llam
    have hz₂ : z₂s = zs := acemogluGuerrieri_rate_eq_of_ratio_tendsto pK₂ pK dK₂ dK lz₂ lz
      one_pos lκ2
    have hdom : gs = g₂s := by
      rcases lt_or_gt_of_ne hε1 with h | h
      · have hb : 0 < E.β := (acemogluGuerrieri_β_pos_iff hv).2 h
        have : g₂s < g₁s := by
          by_contra hc; have hc := not_lt.mp hc; nlinarith
        rw [hrule.1 h, min_eq_right this.le]
      · have hb : E.β < 0 := (acemogluGuerrieri_β_neg_iff hv).2 h
        have : g₁s < g₂s := by
          by_contra hc; have hc := not_lt.mp hc; nlinarith
        rw [hrule.2 h, max_eq_right this.le]
    exact acemogluGuerrieri_sector2_dominance_impossible he hα₁1 hα₂1 h64 hs hdom hn₂
      (by rw [hz₂, hgz]) hrule

/-- Acemoglu, Exercise 20.14(1), MS p. 846: the case `ε > 1` with `g₁* ≥ g₂*`: if
`a₂/(1−α₂) < a₁/(1−α₁)` and sector 1 is dominant, the rates are (20.65)–(20.68),
`g₂* < g*` and `g* = max{g₁*, g₂*}`. -/
theorem exercise_20_14_1 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 1 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (ha : a₂ / (1 - α₂) < a₁ / (1 - α₁))
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂)
    (hdom : g = g₁) (hn : n₁ = n) (hz : z₁ = g) :
    g = n + a₁ / (1 - α₁) ∧
      z₂ = n - (1 - ε) * a₂ + (1 + (1 - ε) * (1 - α₂)) * (a₁ / (1 - α₁)) ∧
      g₂ = n + ε * a₂ + (1 - ε * (1 - α₂)) * (a₁ / (1 - α₁)) ∧
      n₂ = n - (1 - ε) * (1 - α₂) * (a₂ / (1 - α₂) - a₁ / (1 - α₁)) ∧ g₂ < g ∧
      g = max g₁ g₂ := by
  have h := acemogluGuerrieri_sector1_cgp (by linarith) hα₁ hα₂ (Or.inr ⟨ha, hε⟩) hs hdom hn hz
  exact ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1.2.1, h.2.2.1.2.2.2 ⟨ha, hε⟩, h.2.2.2.2.2 hε⟩

/-- Acemoglu, Exercise 20.14(2), MS p. 846: under the converse of (20.64)
(`a₂/(1−α₂) < a₁/(1−α₁)` and `ε < 1`, or `a₁/(1−α₁) < a₂/(1−α₂)` and `ε > 1`) sector 2 is the
dominant sector: a sector-2-dominant CGP has `g* = n + a₂/(1−α₂)`,
`z₁* = n − (1−ε)a₁ + (1+(1−ε)(1−α₁))a₂/(1−α₂) < g*`,
`g₁* = n + εa₁ + (1−ε(1−α₁))a₂/(1−α₂)`, `n₁* = n − (1−ε)(1−α₁)(a₁/(1−α₁) − a₂/(1−α₂)) < n`, and
the dominance agrees with Proposition 20.10; a sector-1-dominant CGP is impossible. (The capital
share then tends to `α₂`: `acemogluGuerrieri_sigmaK_tendsto_zero`.) -/
theorem exercise_20_14_2 {ε n a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂ : ℝ} (hε : 0 < ε) (hα₁ : α₁ < 1)
    (hα₂ : α₂ < 1) (hconv : equation_20_64 ε a₂ a₁ α₂ α₁)
    (hs : AcemogluGuerrieriAsymptotic ε a₁ a₂ α₁ α₂ g g₁ g₂ n₁ n₂ z₁ z₂) :
    ((g = g₂ → n₂ = n → z₂ = g →
      g = n + a₂ / (1 - α₂) ∧
        (z₁ = n - (1 - ε) * a₁ + (1 + (1 - ε) * (1 - α₁)) * (a₂ / (1 - α₂)) ∧ z₁ < g) ∧
        g₁ = n + ε * a₁ + (1 - ε * (1 - α₁)) * (a₂ / (1 - α₂)) ∧
        (n₁ = n - (1 - ε) * (1 - α₁) * (a₁ / (1 - α₁) - a₂ / (1 - α₂)) ∧ n₁ < n₂) ∧
        (ε < 1 → g = min g₂ g₁) ∧ (1 < ε → g = max g₂ g₁))) ∧
      (g = g₁ → n₁ = n → z₁ = g → ((ε < 1 → g = min g₁ g₂) ∧ (1 < ε → g = max g₁ g₂)) →
        False) := by
  have hs' : AcemogluGuerrieriAsymptotic ε a₂ a₁ α₂ α₁ g g₂ g₁ n₂ n₁ z₂ z₁ :=
    ⟨hs.h36₂, hs.h36₁, hs.h60.symm, hs.h61.symm⟩
  refine ⟨fun hdom hn hz => ?_, fun hdom hn hz h10 => ?_⟩
  · have h := acemogluGuerrieri_sector1_cgp hε hα₂ hα₁ hconv hs' hdom hn hz
    exact ⟨h.1.1, h.2.1, h.2.2.1.1, h.2.2.2.1.2, h.2.2.2.2⟩
  · exact acemogluGuerrieri_sector2_dominance_impossible hε hα₂ hα₁ hconv hs' hdom hn hz
      ⟨fun h => by rw [h10.1 h, min_comm], fun h => by rw [h10.2 h, max_comm]⟩

/-- Acemoglu, Exercise 20.15, MS p. 846: in the CGP of Proposition 20.11 per-capita consumption
grows at `a₁/(1−α₁)`, so by the Euler equation (20.58) the interest rate converges to the constant
`r* = ρ + θa₁/(1−α₁)`; it exceeds the growth rate of capital `g* = n + a₁/(1−α₁)` exactly when
`(1−θ)a₁/(1−α₁) < ρ − n`. (The full path-level derivation is the last two conclusions of
`proposition_20_11`.) -/
theorem exercise_20_15 {r gc : ℝ → ℝ} {ρ θ n a₁ α₁ : ℝ} (hθ : 0 < θ)
    (heuler : ∀ t, gc t = (r t - ρ) / θ) (hgc : Tendsto gc atTop (𝓝 (a₁ / (1 - α₁)))) :
    Tendsto r atTop (𝓝 (ρ + θ * (a₁ / (1 - α₁)))) ∧
      (n + a₁ / (1 - α₁) < ρ + θ * (a₁ / (1 - α₁)) ↔ (1 - θ) * (a₁ / (1 - α₁)) < ρ - n) := by
  refine ⟨acemogluGuerrieri_r_tendsto hθ heuler hgc, ?_⟩
  constructor <;> intro h <;> linarith

/-- MS p. 835 says that "at all times both sectors grow at rates greater than the rate of
population growth". Asymptotically this fails in case (ii) of (20.64): with `ε = 4`, `α₁ = 2/5`,
`α₂ = 1/2`, `a₁ = 3/5`, `a₂ = 1/10`, `n = 1/100` the sector-1-dominant CGP has
`g₂* = −59/100 < n` (sector 2 shrinks in absolute terms). -/
theorem acemogluGuerrieri_sector2_growth_below_n :
    AcemogluGuerrieriAsymptotic 4 (3 / 5) (1 / 10) (2 / 5) (1 / 2) (101 / 100) (101 / 100)
      (-59 / 100) (1 / 100) (-119 / 100) (101 / 100) (-19 / 100) ∧
    equation_20_64 4 (3 / 5) (1 / 10) (2 / 5) (1 / 2) ∧ (-59 / 100 : ℝ) < 1 / 100 :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩,
    by norm_num⟩

end AcemogluGuerrieriCGP

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Acemoglu–Guerrieri: transitional dynamics near the CGP (Acemoglu, Exercise 20.16)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.16, MS pp. 846–847: the system
(20.80)–(20.81) in `ϕ = c/A₁^{1/(1−α₁)}`, `χ = K/(LA₁^{1/(1−α₁)})` and `κ`.

* (20.81) `AcemogluGuerrieri.eta`; the right sides of (20.80): `AcemogluGuerrieri.phiDot`,
  `AcemogluGuerrieri.chiDot` (with `χ̇/χ = AcemogluGuerrieri.chiGrowth`) and
  `AcemogluGuerrieri.kappaDot`.
* (20.80), third equation, derived from the static equilibrium (`exercise_20_16_1_kappa`): along
  any paths of `K, L, A₁, A₂` with `L̇/L = n`, `Ȧ_s/A_s = a_s`, the equilibrium share
  `κ = AcemogluGuerrieri.kappa` satisfies
  `κ̇/κ = (1−κ)[(α₂−α₁)χ̇/χ + a₂ − (1−α₂)a₁/(1−α₁)]/[(1−ε)⁻¹ + (α₂−α₁)(κ−λ)]`.
* (4) The CGP is the rest point `(ϕ*, χ*, 1)` (`exercise_20_16_4`): `ϕ̇ = χ̇ = κ̇ = 0` there, with
  `χ*^{−(1−α₁)} = (ρ + θa₁/(1−α₁))/(α₁γ^{ε/(ε−1)})` and `ϕ* > 0` when
  `(1−θ)a₁/(1−α₁) < ρ − n`.
* (5) The partial derivatives of (20.80) at the rest point (`exercise_20_16_5_partials`): the
  `κ`-row is `(0, 0, μ)` with `μ = −(1−ε)(a₂ − (1−α₂)a₁/(1−α₁)) < 0` under (20.64); the
  `(ϕ, χ)` block is `[[0, J₁₂], [−1, J₂₂]]` with `J₁₂ < 0 < J₂₂`. The Jacobian therefore has
  characteristic polynomial `(X − μ)(X − l₁)(X − l₂)` with `μ, l₁ < 0 < l₂`: two negative and one
  positive eigenvalues (`exercise_20_16_5_eigen`, `exercise_20_16_5`).
* Local stability of the nonlinear system from the eigenvalue signs needs the stable manifold
  theorem for flows (programme decision 6) and is not proved; for the linearised system every
  initial `(χ, κ)` has a `ϕ` from which the solution converges (`exercise_20_16_5_linear`).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set AcemogluGuerrieri Polynomial

section AcemogluGuerrieriStability

namespace AcemogluGuerrieri

variable (E : AcemogluGuerrieri)

/-- (20.81): `η(κ) = γ^{ε/(ε−1)}[1 + (α₁/α₂)(1−κ)/κ]^{ε/(ε−1)}` (equal to `Y/Y₁` in the static
equilibrium). -/
noncomputable def eta (κ : ℝ) : ℝ :=
  E.γ ^ (E.ε / (E.ε - 1)) * (1 + E.α₁ / E.α₂ * ((1 - κ) / κ)) ^ (E.ε / (E.ε - 1))

/-- (20.80), first equation:
`ϕ̇ = ϕ[(α₁γη^{1/ε}λ^{1−α₁}κ^{−(1−α₁)}χ^{−(1−α₁)} − ρ)/θ − a₁/(1−α₁)]`. -/
noncomputable def phiDot (ρ θ a₁ ϕ χ κ : ℝ) : ℝ :=
  ϕ * ((E.α₁ * E.γ * E.eta κ ^ (1 / E.ε) * E.lam κ ^ (1 - E.α₁) * κ ^ (-(1 - E.α₁)) *
    χ ^ (-(1 - E.α₁)) - ρ) / θ - a₁ / (1 - E.α₁))

/-- (20.80), second equation, growth rate:
`χ̇/χ = λ^{1−α₁}κ^{α₁}χ^{−(1−α₁)}η − ϕ/χ − n − a₁/(1−α₁)`. -/
noncomputable def chiGrowth (n a₁ ϕ χ κ : ℝ) : ℝ :=
  E.lam κ ^ (1 - E.α₁) * κ ^ E.α₁ * χ ^ (-(1 - E.α₁)) * E.eta κ - ϕ / χ - n - a₁ / (1 - E.α₁)

/-- (20.80), second equation: `χ̇ = χ · (χ̇/χ)`. -/
noncomputable def chiDot (n a₁ ϕ χ κ : ℝ) : ℝ := χ * E.chiGrowth n a₁ ϕ χ κ

/-- (20.80), third equation: `κ̇ = κ(1−κ)[(α₂−α₁)χ̇/χ + a₂ − (1−α₂)a₁/(1−α₁)]/
[(1−ε)⁻¹ + (α₂−α₁)(κ−λ)]`. -/
noncomputable def kappaDot (n a₁ a₂ ϕ χ κ : ℝ) : ℝ :=
  κ * ((1 - κ) * ((E.α₂ - E.α₁) * E.chiGrowth n a₁ ϕ χ κ + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁)) /
    ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (κ - E.lam κ))

/-- The rest-point value `χ*`: `χ*^{−(1−α₁)} = (ρ + θa₁/(1−α₁))/(α₁γ^{ε/(ε−1)})`. -/
noncomputable def chiStar (ρ θ a₁ : ℝ) : ℝ :=
  ((ρ + θ * (a₁ / (1 - E.α₁))) / (E.α₁ * E.eta 1)) ^ (-(1 / (1 - E.α₁)))

/-- The rest-point value `ϕ* = χ*((ρ + θa₁/(1−α₁))/α₁ − n − a₁/(1−α₁))`. -/
noncomputable def phiStar (n ρ θ a₁ : ℝ) : ℝ :=
  E.chiStar ρ θ a₁ * ((ρ + θ * (a₁ / (1 - E.α₁))) / E.α₁ - n - a₁ / (1 - E.α₁))

end AcemogluGuerrieri

variable {E : AcemogluGuerrieri}

theorem acemogluGuerrieri_lam_one : E.lam 1 = 1 := by simp [AcemogluGuerrieri.lam]

theorem acemogluGuerrieri_eta_one : E.eta 1 = E.γ ^ (E.ε / (E.ε - 1)) := by
  simp [AcemogluGuerrieri.eta]

theorem acemogluGuerrieri_eta_one_pos (hv : E.Valid) : 0 < E.eta 1 := by
  rw [acemogluGuerrieri_eta_one]; exact rpow_pos_of_pos hv.γ_pos _

/-- `γ η(1)^{1/ε} = η(1)`. -/
theorem acemogluGuerrieri_gamma_eta (hv : E.Valid) (hε : E.ε ≠ 1) :
    E.γ * E.eta 1 ^ (1 / E.ε) = E.eta 1 := by
  have hγ := hv.γ_pos; have he := hv.ε_pos
  have he1 : E.ε - 1 ≠ 0 := sub_ne_zero.2 hε
  rw [acemogluGuerrieri_eta_one, ← rpow_mul hγ.le]
  rw [show E.γ * E.γ ^ (E.ε / (E.ε - 1) * (1 / E.ε)) = E.γ ^ (1 + E.ε / (E.ε - 1) * (1 / E.ε))
    by rw [rpow_add hγ, rpow_one]]
  congr 1
  field_simp
  ring

theorem acemogluGuerrieri_chiStar_pos (hv : E.Valid) {ρ θ a₁ : ℝ}
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) : 0 < E.chiStar ρ θ a₁ := by
  unfold chiStar
  have := acemogluGuerrieri_eta_one_pos hv
  have := hv.α₁_pos
  positivity

/-- `χ*^{−(1−α₁)} = (ρ + θa₁/(1−α₁))/(α₁η(1))`. -/
theorem acemogluGuerrieri_chiStar_rpow (hv : E.Valid) {ρ θ a₁ : ℝ}
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    E.chiStar ρ θ a₁ ^ (-(1 - E.α₁)) = (ρ + θ * (a₁ / (1 - E.α₁))) / (E.α₁ * E.eta 1) := by
  have := acemogluGuerrieri_eta_one_pos hv
  have := hv.α₁_pos
  have h1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  unfold chiStar
  rw [← rpow_mul (by positivity)]
  rw [show -(1 / (1 - E.α₁)) * -(1 - E.α₁) = 1 by field_simp, rpow_one]

/-- Acemoglu, Exercise 20.16(4), MS p. 847: the CGP of Proposition 20.11 corresponds to the rest
point `(ϕ*, χ*, κ = 1)` of (20.80): there `ϕ̇ = 0`, `χ̇ = 0` and `κ̇ = 0` (`κ̇ = 0` at `κ = 1`
for every `ϕ, χ`); `χ* > 0`, and `ϕ* > 0` when `(1−θ)a₁/(1−α₁) < ρ − n`. -/
theorem exercise_20_16_4 (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ a₂ : ℝ} (hθ : 0 < θ)
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    E.phiDot ρ θ a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) 1 = 0 ∧
      E.chiGrowth n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) 1 = 0 ∧
      E.chiDot n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) 1 = 0 ∧
      (∀ ϕ χ, E.kappaDot n a₁ a₂ ϕ χ 1 = 0) ∧ 0 < E.chiStar ρ θ a₁ ∧
      ((1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n → 0 < E.phiStar n ρ θ a₁) := by
  have hχ := acemogluGuerrieri_chiStar_pos hv hP
  have hχr := acemogluGuerrieri_chiStar_rpow hv hP
  have hη := acemogluGuerrieri_eta_one_pos hv
  have hge := acemogluGuerrieri_gamma_eta hv hε
  have ha := hv.α₁_pos
  have hg : E.chiGrowth n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) 1 = 0 := by
    unfold AcemogluGuerrieri.chiGrowth AcemogluGuerrieri.phiStar
    rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow, hχr]
    field_simp
    ring
  refine ⟨?_, hg, by unfold AcemogluGuerrieri.chiDot; rw [hg, mul_zero], fun ϕ χ => ?_, hχ,
    fun h => ?_⟩
  · unfold AcemogluGuerrieri.phiDot
    rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow, hχr,
      show E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) * 1 * 1 = E.α₁ * (E.γ * E.eta 1 ^ (1 / E.ε)) by ring,
      hge]
    field_simp
    ring
  · unfold AcemogluGuerrieri.kappaDot; simp
  · unfold AcemogluGuerrieri.phiStar
    apply mul_pos hχ
    have : ρ + θ * (a₁ / (1 - E.α₁)) < (ρ + θ * (a₁ / (1 - E.α₁))) / E.α₁ := by
      rw [lt_div_iff₀ ha]
      nlinarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
    linarith

/-- A function `κ(1−κ)φ(κ)` with `φ` continuous at `1` has derivative `−φ(1)` at `κ = 1`. -/
theorem acemogluGuerrieri_hasDerivAt_vanish {φ : ℝ → ℝ} (hφ : ContinuousAt φ 1) :
    HasDerivAt (fun κ => κ * (1 - κ) * φ κ) (-φ 1) 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h : Tendsto (fun κ => -(κ * φ κ)) (𝓝[≠] (1 : ℝ)) (𝓝 (-(1 * φ 1))) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuousAt_id.mul hφ).neg)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ1 : κ - 1 ≠ 0 := sub_ne_zero.2 hκ
  rw [slope_def_field]
  field_simp
  ring

/-- Acemoglu, Exercise 20.16(5), MS p. 847: the partial derivatives of (20.80) at the rest point
`(ϕ*, χ*, 1)`. The `ϕ̇` row is `(0, J₁₂, ·)` with `J₁₂ = −ϕ*(1−α₁)(ρ+θa₁/(1−α₁))/(θχ*)`; the `χ̇`
row is `(−1, J₂₂, ·)` with `J₂₂ = ρ + θa₁/(1−α₁) − n − a₁/(1−α₁)`; the `κ̇` row is `(0, 0, μ)` with
`μ = −(1−ε)(a₂ − (1−α₂)a₁/(1−α₁))`. -/
theorem exercise_20_16_5_partials (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ a₂ : ℝ} (hθ : 0 < θ)
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    HasDerivAt (fun ϕ => E.phiDot ρ θ a₁ ϕ (E.chiStar ρ θ a₁) 1) 0 (E.phiStar n ρ θ a₁) ∧
      HasDerivAt (fun χ => E.phiDot ρ θ a₁ (E.phiStar n ρ θ a₁) χ 1)
        (-(E.phiStar n ρ θ a₁ * (1 - E.α₁) * (ρ + θ * (a₁ / (1 - E.α₁))) /
          (θ * E.chiStar ρ θ a₁))) (E.chiStar ρ θ a₁) ∧
      HasDerivAt (fun ϕ => E.chiDot n a₁ ϕ (E.chiStar ρ θ a₁) 1) (-1) (E.phiStar n ρ θ a₁) ∧
      HasDerivAt (fun χ => E.chiDot n a₁ (E.phiStar n ρ θ a₁) χ 1)
        (ρ + θ * (a₁ / (1 - E.α₁)) - n - a₁ / (1 - E.α₁)) (E.chiStar ρ θ a₁) ∧
      HasDerivAt (fun ϕ => E.kappaDot n a₁ a₂ ϕ (E.chiStar ρ θ a₁) 1) 0 (E.phiStar n ρ θ a₁) ∧
      HasDerivAt (fun χ => E.kappaDot n a₁ a₂ (E.phiStar n ρ θ a₁) χ 1) 0 (E.chiStar ρ θ a₁) ∧
      HasDerivAt (fun κ => E.kappaDot n a₁ a₂ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ)
        (-((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁))))) 1 := by
  have hχ := acemogluGuerrieri_chiStar_pos hv hP
  have hχr := acemogluGuerrieri_chiStar_rpow hv hP
  have hη := acemogluGuerrieri_eta_one_pos hv
  have hge := acemogluGuerrieri_gamma_eta hv hε
  have ha := hv.α₁_pos
  have ha1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  obtain ⟨h4φ, h4g, -, h4κ, -, -⟩ := exercise_20_16_4 (n := n) (a₂ := a₂) hv hε hθ hP
  set χs := E.chiStar ρ θ a₁
  set ϕs := E.phiStar n ρ θ a₁
  -- `χ^{−(1−α₁)}` near `χ*`
  have dr : HasDerivAt (fun χ : ℝ => χ ^ (-(1 - E.α₁)))
      (-(1 - E.α₁) * ((ρ + θ * (a₁ / (1 - E.α₁))) / (E.α₁ * E.eta 1)) / χs) χs := by
    have := hasDerivAt_rpow_const (p := -(1 - E.α₁)) (Or.inl hχ.ne')
    refine this.congr_deriv ?_
    rw [rpow_sub_one hχ.ne', hχr]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ϕ̇` is `ϕ` times a bracket that vanishes at the rest point
    have hb : ((E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) * E.lam 1 ^ (1 - E.α₁) * 1 ^ (-(1 - E.α₁)) *
        χs ^ (-(1 - E.α₁)) - ρ) / θ - a₁ / (1 - E.α₁)) = 0 := by
      rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow, hχr,
        show E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) * 1 * 1 = E.α₁ * (E.γ * E.eta 1 ^ (1 / E.ε)) by
          ring, hge]
      field_simp
      ring
    have := (hasDerivAt_id ϕs).mul_const ((E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) *
      E.lam 1 ^ (1 - E.α₁) * 1 ^ (-(1 - E.α₁)) * χs ^ (-(1 - E.α₁)) - ρ) / θ - a₁ / (1 - E.α₁))
    exact this.congr_deriv (by rw [hb]; ring)
  · have h := ((((dr.const_mul (E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) * E.lam 1 ^ (1 - E.α₁) *
      1 ^ (-(1 - E.α₁)))).sub_const ρ).div_const θ).sub_const (a₁ / (1 - E.α₁))).const_mul ϕs
    refine h.congr_deriv ?_
    rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow,
      show E.α₁ * E.γ * E.eta 1 ^ (1 / E.ε) * 1 * 1 = E.α₁ * (E.γ * E.eta 1 ^ (1 / E.ε)) by ring,
      hge]
    field_simp
  · have h := (((((hasDerivAt_id ϕs).div_const χs).const_sub (E.lam 1 ^ (1 - E.α₁) *
      (1 : ℝ) ^ E.α₁ * χs ^ (-(1 - E.α₁)) * E.eta 1)).sub_const n).sub_const
      (a₁ / (1 - E.α₁))).const_mul χs
    refine h.congr_deriv ?_
    field_simp
  · have hinv : HasDerivAt (fun χ => ϕs / χ) (-(ϕs / χs ^ 2)) χs := by
      have := (hasDerivAt_const χs ϕs).div (hasDerivAt_id χs) hχ.ne'
      refine this.congr_deriv ?_
      simp only [id]; field_simp; ring
    have hin := ((((dr.const_mul (E.lam 1 ^ (1 - E.α₁) * (1 : ℝ) ^ E.α₁)).mul_const
      (E.eta 1)).sub hinv).sub_const n).sub_const (a₁ / (1 - E.α₁))
    have h := (hasDerivAt_id χs).mul hin
    refine h.congr_deriv ?_
    have hg := h4g
    unfold AcemogluGuerrieri.chiGrowth at hg
    simp only [id, Pi.sub_apply]
    rw [hg]
    simp only [ϕs, AcemogluGuerrieri.phiStar]
    rw [acemogluGuerrieri_lam_one, one_rpow, one_rpow]
    field_simp
    ring
  · exact (hasDerivAt_const ϕs (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun ϕ => h4κ ϕ χs)
  · exact (hasDerivAt_const χs (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun χ => h4κ ϕs χ)
  · have he1 : (1 - E.ε)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 (Ne.symm hε))
    set φ : ℝ → ℝ := fun κ => ((E.α₂ - E.α₁) * E.chiGrowth n a₁ ϕs χs κ + a₂ -
      (1 - E.α₂) / (1 - E.α₁) * a₁) / ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (κ - E.lam κ)) with hφ
    have hc : ContinuousAt φ 1 := by
      have hc0 := acemogluGuerrieri_c_pos hv
      have hα2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
      simp only [hφ, AcemogluGuerrieri.chiGrowth, AcemogluGuerrieri.eta, AcemogluGuerrieri.lam]
      apply ContinuousAt.div
      · fun_prop (disch := first | norm_num | positivity | exact hχ.ne')
      · fun_prop (disch := norm_num)
      · norm_num; exact sub_ne_zero.2 (Ne.symm hε)
    have h := acemogluGuerrieri_hasDerivAt_vanish hc
    have e : (fun κ => E.kappaDot n a₁ a₂ ϕs χs κ) = fun κ => κ * (1 - κ) * φ κ := by
      funext κ; simp only [hφ, AcemogluGuerrieri.kappaDot]; ring
    rw [e]
    refine h.congr_deriv ?_
    simp only [hφ]
    simp only [h4g, acemogluGuerrieri_lam_one, sub_self, mul_zero, add_zero, zero_add]
    have : 1 - E.ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
    field_simp

/-- Acemoglu, Exercise 20.16(5), MS p. 847, the linear algebra: a Jacobian of the form
`[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` with `J₁₂ < 0` and `μ < 0` has characteristic
polynomial `(X − μ)(X − l₁)(X − l₂)` with `l₁ < 0 < l₂`: two negative eigenvalues and one positive
eigenvalue, whatever `J₁₃, J₂₃`. -/
theorem exercise_20_16_5_eigen {J₁₂ J₂₂ J₁₃ J₂₃ μ : ℝ} (h12 : J₁₂ < 0) (hμ : μ < 0) :
    ∃ l₁ l₂ : ℝ, l₁ < 0 ∧ 0 < l₂ ∧ l₁ + l₂ = J₂₂ ∧ l₁ * l₂ = J₁₂ ∧ μ < 0 ∧
      (!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
        (X - C μ) * (X - C l₁) * (X - C l₂) := by
  have hdisc : 0 ≤ J₂₂ ^ 2 - 4 * J₁₂ := by nlinarith [sq_nonneg J₂₂]
  set sq := Real.sqrt (J₂₂ ^ 2 - 4 * J₁₂)
  have hs : sq ^ 2 = J₂₂ ^ 2 - 4 * J₁₂ := Real.sq_sqrt hdisc
  have hsτ : |J₂₂| < sq := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨(J₂₂ - sq) / 2, (J₂₂ + sq) / 2, by linarith [le_abs_self J₂₂],
    by linarith [neg_abs_le J₂₂], by ring, by nlinarith, hμ, ?_⟩
  have hcp : (!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      (X - C μ) * (X ^ 2 - C J₂₂ * X + C J₁₂) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp
    ring
  rw [hcp]
  have ht : C J₂₂ = C ((J₂₂ - sq) / 2) + C ((J₂₂ + sq) / 2) := by
    rw [← map_add]; congr 1; ring
  have hd : C J₁₂ = C ((J₂₂ - sq) / 2) * C ((J₂₂ + sq) / 2) := by
    rw [← map_mul]; congr 1; nlinarith
  rw [ht, hd]
  ring

/-- Acemoglu, Exercise 20.16(5), MS p. 847: under (20.37), (20.64) and the transversality
condition `(1−θ)a₁/(1−α₁) < ρ − n`, the linearisation of (20.80) at the CGP rest point has
Jacobian `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` (the partial derivatives of
`exercise_20_16_5_partials`, and `J₁₃`, `J₂₃` the `κ`-derivatives of `ϕ̇`, `χ̇`, which exist), with
`J₁₂ < 0`, `μ < 0`; hence two negative and one positive eigenvalues. -/
theorem exercise_20_16_5 (hv : E.Valid) {n ρ θ a₁ a₂ : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁)))
    (htvc : (1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n) :
    ∃ J₁₃ J₂₃ l₁ l₂ : ℝ,
      HasDerivAt (fun κ => E.phiDot ρ θ a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) J₁₃ 1 ∧
      HasDerivAt (fun κ => E.chiDot n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) J₂₃ 1 ∧
      l₁ < 0 ∧ 0 < l₂ ∧ -((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁)))) < 0 ∧
      (!![0, -(E.phiStar n ρ θ a₁ * (1 - E.α₁) * (ρ + θ * (a₁ / (1 - E.α₁))) /
            (θ * E.chiStar ρ θ a₁)), J₁₃;
          -1, ρ + θ * (a₁ / (1 - E.α₁)) - n - a₁ / (1 - E.α₁), J₂₃;
          0, 0, -((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁))))] :
          Matrix (Fin 3) (Fin 3) ℝ).charpoly =
        (X - C (-((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁)))))) * (X - C l₁) *
          (X - C l₂) := by
  have hε := acemogluGuerrieri_64_ne_one h64
  have hχ := acemogluGuerrieri_chiStar_pos hv hP
  have hη := acemogluGuerrieri_eta_one_pos hv
  have hc0 := acemogluGuerrieri_c_pos hv
  have hγ := hv.γ_pos
  have hα2 : 0 < E.α₂ := by linarith [hv.α₁_pos, hv.α₁_lt_α₂]
  have hα21 : 0 < 1 - E.α₂ := by linarith [hv.α₂_lt_one]
  have hα11 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  obtain ⟨-, -, -, -, -, hϕ⟩ := exercise_20_16_4 (n := n) (a₂ := a₂) hv hε hθ hP
  have hϕs := hϕ htvc
  have dη : DifferentiableAt ℝ (fun κ => E.eta κ) 1 := by
    unfold AcemogluGuerrieri.eta; fun_prop (disch := norm_num)
  have dη' : DifferentiableAt ℝ (fun κ => E.eta κ ^ (1 / E.ε)) 1 :=
    dη.rpow_const (Or.inl hη.ne')
  have dl : DifferentiableAt ℝ (fun κ => E.lam κ) 1 := by
    unfold AcemogluGuerrieri.lam; fun_prop (disch := norm_num)
  have dl' : DifferentiableAt ℝ (fun κ => E.lam κ ^ (1 - E.α₁)) 1 :=
    dl.rpow_const (Or.inl (by rw [acemogluGuerrieri_lam_one]; norm_num))
  have d1 : DifferentiableAt ℝ
      (fun κ => E.phiDot ρ θ a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) 1 := by
    simp only [AcemogluGuerrieri.phiDot]
    fun_prop (disch := norm_num)
  have d2 : DifferentiableAt ℝ
      (fun κ => E.chiDot n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) 1 := by
    simp only [AcemogluGuerrieri.chiDot, AcemogluGuerrieri.chiGrowth]
    fun_prop (disch := first | norm_num | exact hχ.ne')
  have h12 : -(E.phiStar n ρ θ a₁ * (1 - E.α₁) * (ρ + θ * (a₁ / (1 - E.α₁))) /
      (θ * E.chiStar ρ θ a₁)) < 0 := by
    rw [neg_lt_zero]; positivity
  have hμ : -((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁)))) < 0 := by
    have := acemogluGuerrieri_64_pos h64
    have e : (1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁))) =
        (1 - E.α₂) * ((1 - E.ε) * (a₂ / (1 - E.α₂) - a₁ / (1 - E.α₁))) := by
      field_simp
    rw [e, neg_lt_zero]
    exact mul_pos hα21 this
  obtain ⟨l₁, l₂, hl₁, hl₂, -, -, -, hcp⟩ := exercise_20_16_5_eigen (J₁₃ := deriv
    (fun κ => E.phiDot ρ θ a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) 1)
    (J₂₃ := deriv (fun κ => E.chiDot n a₁ (E.phiStar n ρ θ a₁) (E.chiStar ρ θ a₁) κ) 1)
    (J₂₂ := ρ + θ * (a₁ / (1 - E.α₁)) - n - a₁ / (1 - E.α₁)) h12 hμ
  exact ⟨_, _, l₁, l₂, d1.hasDerivAt, d2.hasDerivAt, hl₁, hl₂, hμ, hcp⟩

/-- Acemoglu, Exercise 20.16(1), MS p. 846, the third equation of (20.80), derived from the static
equilibrium (via `acemogluGuerrieri_log_kappa_deriv`): along paths with `K̇ = zK`, `L̇ = nL`,
`Ȧ_s = a_sA_s`, the equilibrium share `κ(t) = AcemogluGuerrieri.kappa` satisfies
`κ̇/κ = (1−κ)[(α₂−α₁)χ̇/χ + a₂ − (1−α₂)a₁/(1−α₁)]/[(1−ε)⁻¹ + (α₂−α₁)(κ−λ)]` with
`χ̇/χ = z − n − a₁/(1−α₁)`. -/
theorem exercise_20_16_1_kappa (hv : E.Valid) (hε : E.ε ≠ 1) {K L A₁ A₂ z : ℝ → ℝ}
    {n a₁ a₂ : ℝ} (pK : ∀ t, 0 < K t) (pL : ∀ t, 0 < L t) (pA₁ : ∀ t, 0 < A₁ t)
    (pA₂ : ∀ t, 0 < A₂ t) (dK : ∀ t, HasDerivAt K (z t * K t) t)
    (dL : ∀ t, HasDerivAt L (n * L t) t) (dA₁ : ∀ t, HasDerivAt A₁ (a₁ * A₁ t) t)
    (dA₂ : ∀ t, HasDerivAt A₂ (a₂ * A₂ t) t) (t : ℝ) :
    HasDerivAt (fun τ => log (E.kappa hv (K τ) (L τ) (A₁ τ) (A₂ τ)))
      ((1 - E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) *
          ((E.α₂ - E.α₁) * (z t - n - a₁ / (1 - E.α₁)) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁) /
        ((1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (E.kappa hv (K t) (L t) (A₁ t) (A₂ t) -
          E.lam (E.kappa hv (K t) (L t) (A₁ t) (A₂ t))))) t := by
  have hT : HasDerivAt (fun τ => E.target (K τ) (L τ) (A₁ τ) (A₂ τ))
      (-E.β * (a₁ - a₂ + (E.α₁ - E.α₂) * (z t - n))) t := by
    have h := (((((acemogluGuerrieri_hasDerivAt_log_path (g := fun _ => a₁) pA₁ dA₁ t).sub
      (acemogluGuerrieri_hasDerivAt_log_path (g := fun _ => a₂) pA₂ dA₂ t)).add
      (((acemogluGuerrieri_hasDerivAt_log_path pK dK t).sub
      (acemogluGuerrieri_hasDerivAt_log_path (g := fun _ => n) pL dL t)).const_mul
        (E.α₁ - E.α₂))).const_mul E.β).const_sub (-log E.B))
    exact h.congr_deriv (by ring)
  have h := (acemogluGuerrieri_log_kappa_deriv hv hT rfl).1
  refine h.congr_deriv ?_
  have hb := acemogluGuerrieri_β_mul_ε hv
  have k0 := acemogluGuerrieri_kappa_pos hv (K t) (L t) (A₁ t) (A₂ t)
  have k1 := acemogluGuerrieri_kappa_lt_one hv (K t) (L t) (A₁ t) (A₂ t)
  have hD := acemogluGuerrieri_D_pos hv k0 k1
  have h1e : 1 - E.ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
  have ha1 : 1 - E.α₁ ≠ 0 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have hDe : E.D (E.kappa hv (K t) (L t) (A₁ t) (A₂ t))
      (E.lam (E.kappa hv (K t) (L t) (A₁ t) (A₂ t))) = (1 - E.ε) * ((1 - E.ε)⁻¹ +
        (E.α₂ - E.α₁) * (E.kappa hv (K t) (L t) (A₁ t) (A₂ t) -
          E.lam (E.kappa hv (K t) (L t) (A₁ t) (A₂ t)))) := by
    unfold AcemogluGuerrieri.D; field_simp
  have hin : (E.α₂ - E.α₁) * (z t - n - a₁ / (1 - E.α₁)) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁ =
      (E.α₂ - E.α₁) * (z t - n) + a₂ - a₁ := by
    field_simp; ring
  have key : (1 - E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) *
      (-E.β * (a₁ - a₂ + (E.α₁ - E.α₂) * (z t - n))) * E.ε =
      (1 - E.ε) * ((1 - E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) *
        ((E.α₂ - E.α₁) * (z t - n - a₁ / (1 - E.α₁)) + a₂ - (1 - E.α₂) / (1 - E.α₁) * a₁)) := by
    rw [hin]
    linear_combination (-(1 - E.kappa hv (K t) (L t) (A₁ t) (A₂ t)) *
      (a₁ - a₂ + (E.α₁ - E.α₂) * (z t - n))) * hb
  rw [hDe, key, mul_div_mul_left _ _ h1e]

theorem acemogluGuerrieri_exp_tendsto_zero {l : ℝ} (hl : l < 0) :
    Tendsto (fun t => exp (l * t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hl)

/-- Exercise 20.16(5), the saddle-path property for the linearised system (the proved instance of
the deferred local-stability claim, programme decision 6): for the linear system
`ϕ̇ = J₁₂χ + J₁₃κ`, `χ̇ = −ϕ + J₂₂χ + J₂₃κ`, `κ̇ = μκ` (deviations from the rest point) with the
stable root `l₁ < 0` of `X² − J₂₂X + J₁₂`, `μ < 0` and `μ ≠ l₁, l₂`, every pair of initial
values `(χ₀, κ₀)` of the state variables has an initial `ϕ₀` from which the solution converges to
the rest point. -/
theorem exercise_20_16_5_linear {J₁₂ J₂₂ J₁₃ J₂₃ μ l₁ : ℝ} (hl : l₁ ^ 2 - J₂₂ * l₁ + J₁₂ = 0)
    (hl₁ : l₁ < 0) (hμ : μ < 0) (hne : μ ^ 2 - J₂₂ * μ + J₁₂ ≠ 0) (χ₀ κ₀ : ℝ) :
    ∃ u v w : ℝ → ℝ, v 0 = χ₀ ∧ w 0 = κ₀ ∧
      (∀ t, HasDerivAt u (J₁₂ * v t + J₁₃ * w t) t) ∧
      (∀ t, HasDerivAt v (-u t + J₂₂ * v t + J₂₃ * w t) t) ∧
      (∀ t, HasDerivAt w (μ * w t) t) ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0) := by
  set w₂ := (μ * J₂₃ - J₁₃) / (μ ^ 2 - J₂₂ * μ + J₁₂) with hw₂
  set w₁ := (J₂₂ - μ) * w₂ + J₂₃ with hw₁
  set c₂ := κ₀
  set c₁ := χ₀ - κ₀ * w₂
  have hw : w₂ * (μ ^ 2 - J₂₂ * μ + J₁₂) = μ * J₂₃ - J₁₃ := div_mul_cancel₀ _ hne
  have hrow : μ * w₁ = J₁₂ * w₂ + J₁₃ := by
    rw [hw₁]; linear_combination -hw
  have el : ∀ (l : ℝ) (t : ℝ), HasDerivAt (fun s => exp (l * s)) (l * exp (l * t)) t := by
    intro l t
    have := ((hasDerivAt_id t).const_mul l).exp
    exact this.congr_deriv (by simp only [id, mul_one]; ring)
  refine ⟨fun t => c₁ * (J₂₂ - l₁) * exp (l₁ * t) + c₂ * w₁ * exp (μ * t),
    fun t => c₁ * exp (l₁ * t) + c₂ * w₂ * exp (μ * t), fun t => c₂ * exp (μ * t),
    by simp [c₁, c₂], by simp [c₂], fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_, ?_⟩
  · have := ((el l₁ t).const_mul (c₁ * (J₂₂ - l₁))).add ((el μ t).const_mul (c₂ * w₁))
    refine this.congr_deriv ?_
    have h1 : l₁ * (J₂₂ - l₁) = J₁₂ := by linarith [hl]
    linear_combination c₁ * exp (l₁ * t) * h1 + c₂ * exp (μ * t) * hrow
  · have := ((el l₁ t).const_mul c₁).add ((el μ t).const_mul (c₂ * w₂))
    refine this.congr_deriv ?_
    rw [hw₁]; ring
  · have := (el μ t).const_mul c₂
    exact this.congr_deriv (by ring)
  · have := ((acemogluGuerrieri_exp_tendsto_zero hl₁).const_mul (c₁ * (J₂₂ - l₁))).add
      ((acemogluGuerrieri_exp_tendsto_zero hμ).const_mul (c₂ * w₁))
    simpa using this
  · have := ((acemogluGuerrieri_exp_tendsto_zero hl₁).const_mul c₁).add
      ((acemogluGuerrieri_exp_tendsto_zero hμ).const_mul (c₂ * w₂))
    simpa using this
  · simpa using (acemogluGuerrieri_exp_tendsto_zero hμ).const_mul c₂

end AcemogluGuerrieriStability

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The local stable manifold with confinement and a small Lipschitz constant

Acemoglu, *Introduction to Modern Economic Growth*, Theorem 7.19, MS p. 295, in the form needed
for applications to systems that are only defined (or only `C¹`) near the rest point, such as the
detrended Acemoglu–Guerrieri system (20.80) of Exercise 20.16.

`StableManifoldConclusion` (Ch 7, `AcemogluOptimalControl.LinearSaddle`) says that the solution
from a point of the manifold converges, but not that it stays near `x*`. For a field `G` that agrees
with the system of interest only on a ball around `x*`, that is not enough: the solution could
leave the ball before converging, and then it is not a solution of the original system. The proof
of `theorem_7_19_conclusion` gives more, and this module re-runs it (from the Ch 7 lemmas
`exponential_dichotomy`, `lp_core_diff`, `lp_J_dist`, …) to record it:

* `stableManifoldLocal_lp`: the Lyapunov–Perron theorem (`lyapunovPerron_stable`) with the
  Lipschitz constant `(Kℓ/α)(2K)‖P_s‖` of the graph map `h` stated.
* `stableManifoldLocal`: for `C¹` `G` with `G(x*) = 0` and hyperbolic `A = DG(x*)`, for every
  confinement radius `r₀ > 0` and every Lipschitz bound `c₀ > 0` there are `δ > 0` and `h` with
  values in the unstable subspace of `A`, `h 0 = 0`, `‖h v − h w‖ ≤ c₀‖v − w‖`, such that from
  every `x* + e + h(e)` (`e` in the stable subspace, `‖e + h e‖ < δ`) the unique solution converges
  to `x*` **and stays in the closed ball of radius `r₀` around `x*`**.
* `stableManifoldLocal_finrank`: the stable subspace has dimension `stableEigenCount A`.
-/

namespace Acemoglu.StructuralChange

open Filter Topology Set NormedSpace Matrix Module
open Acemoglu.DifferentialEquations Acemoglu.OptimalControl
open scoped NNReal BoundedContinuousFunction

section StableManifoldLocal

variable {n : ℕ}

/-- The Lyapunov–Perron theorem (`lyapunovPerron_stable`, Ch 7) with the Lipschitz constant of
the graph map recorded: `‖h v − h v'‖ ≤ (Kℓ/α)(2K)‖P_s‖ ‖v − v'‖`. The proof is that of
`lyapunovPerron_stable`. -/
theorem stableManifoldLocal_lp (L Ps Pu : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hsum : ∀ v, Ps v + Pu v = v) (hPs2 : ∀ v, Ps (Ps v) = Ps v)
    (hPu2 : ∀ v, Pu (Pu v) = Pu v)
    (hcomm : ∀ (t : ℝ) v, Pu (exp (t • L) v) = exp (t • L) (Pu v))
    (hs : ∀ τ, 0 ≤ τ → ∀ v, ‖exp (τ • L) (Ps v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    (hu : ∀ τ, 0 ≤ τ → ∀ v, ‖exp ((-τ) • L) (Pu v)‖ ≤ K * Real.exp (-α * τ) * ‖v‖)
    {Nt : (Fin n → ℝ) → Fin n → ℝ} {ℓ : ℝ≥0} (hN : LipschitzWith ℓ Nt) (hN0 : Nt 0 = 0)
    (hℓ : 3 * K * ℓ / α ≤ 1 / 2) :
    ∃ h : (Fin n → ℝ) → Fin n → ℝ, h 0 = 0 ∧ (∀ v, Pu (h v) = h v) ∧
      (∀ v v', ‖h v - h v'‖ ≤ K * ℓ / α * (2 * K) * ‖Ps‖ * ‖v - v'‖) ∧
      ∀ e, Ps e = e → ∃ u : ℝ → Fin n → ℝ, u 0 = e + h e ∧
        (∀ t, 0 ≤ t → HasDerivAt u (L (u t) + Nt (u t)) t) ∧ Tendsto u atTop (𝓝 0) ∧
        ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * K * ‖e‖ := by
  have hNc : Continuous Nt := hN.continuous
  have hcoreC : ∀ e w, Continuous (lpCore L Pu Nt α e w) := fun e w =>
    continuous_iff_continuousAt.2 fun t => (lp_core_hasDerivAt L Pu hNc e w t).continuousAt
  have hmax : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  have hΦex : ∀ (e : Fin n → ℝ) (w : ℝ →ᵇ (Fin n → ℝ)), ∃ Φ : ℝ →ᵇ (Fin n → ℝ), ∀ t,
      Φ t = Real.exp (α / 2 * max t 0) • lpCore L Pu Nt α (Ps e) w (max t 0) := by
    intro e w
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
      (((by fun_prop : Continuous fun t : ℝ => Real.exp (α / 2 * t)).comp hmax).smul
        ((hcoreC _ w).comp hmax)) (K * ‖Ps e‖ + 3 * K * ℓ * ‖w‖ / α) (fun t => ?_),
      fun t => rfl⟩
    have h := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := 0)
      (by rw [sub_zero, hPs2]) w 0 (le_max_right t 0)
    rw [lp_core_zero L Pu hN0, smul_zero, sub_zero, sub_zero, dist_zero_right] at h
    exact h
  choose Φ hΦ using hΦex
  have hcon : ∀ e, ContractingWith (1 / 2) (Φ e) := by
    intro e
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w v => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    rw [hΦ, hΦ, dist_eq_norm]
    have h := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := Ps e)
      (by rw [sub_self, map_zero]) w v (le_max_right t 0)
    rw [sub_self, norm_zero, mul_zero, zero_add] at h
    refine h.trans ?_
    have e1 : 3 * K * ℓ * dist w v / α = (3 * K * ℓ / α) * dist w v := by ring
    rw [e1]
    push_cast
    exact mul_le_mul_of_nonneg_right hℓ dist_nonneg
  have hfix : ∀ e, ∃ w, Function.IsFixedPt (Φ e) w := fun e =>
    ⟨_, (hcon e).fixedPoint_isFixedPt⟩
  choose W hW using hfix
  have hWd : ∀ e e', dist (W e) (W e') ≤ 2 * K * ‖Ps e - Ps e'‖ := by
    intro e e'
    have h := (hcon e).dist_fixedPoint_fixedPoint_of_dist_le' (Φ e') (hW e) (hW e')
      (C := K * ‖Ps e - Ps e'‖) (fun z => by
        rw [BoundedContinuousFunction.dist_le (by positivity)]
        intro t
        rw [hΦ, hΦ, dist_eq_norm]
        have := lp_core_diff L Ps Pu hK hα hsum hs hu hN hN0 (e := Ps e) (e' := Ps e')
          (by rw [map_sub, hPs2, hPs2]) z z (le_max_right t 0)
        rwa [dist_self, mul_zero, zero_div, add_zero] at this)
    refine h.trans (le_of_eq ?_)
    norm_num
    ring
  have hΦ0 : Function.IsFixedPt (Φ 0) 0 := by
    change Φ 0 0 = 0
    ext t
    rw [hΦ, map_zero, lp_core_zero L Pu hN0, smul_zero]
    rfl
  have hW0 : W 0 = 0 := (hcon 0).fixedPoint_unique' (hW 0) hΦ0
  set h : (Fin n → ℝ) → Fin n → ℝ := fun v => -lpJ L Pu Nt α (W v) with hhdef
  have hlip : ∀ v v', dist (h v) (h v') ≤ (K * ℓ / α * (2 * K) * ‖Ps‖) * dist v v' := by
    intro v v'
    have h1 : dist (h v) (h v') = ‖lpJ L Pu Nt α (W v) - lpJ L Pu Nt α (W v')‖ := by
      rw [dist_eq_norm, hhdef]
      simp only
      rw [neg_sub_neg, norm_sub_rev]
    have h2 := lp_J_dist L Pu hK hα hu hN hN0 (W v) (W v')
    have h3 := hWd v v'
    have h4 : ‖Ps v - Ps v'‖ ≤ ‖Ps‖ * dist v v' := by
      rw [← map_sub, dist_eq_norm]
      exact Ps.le_opNorm _
    rw [h1]
    refine h2.trans ?_
    have hKl : 0 ≤ K * ℓ / α := by positivity
    calc K * ℓ * dist (W v) (W v') / α = (K * ℓ / α) * dist (W v) (W v') := by ring
      _ ≤ (K * ℓ / α) * (2 * K * ‖Ps v - Ps v'‖) := mul_le_mul_of_nonneg_left h3 hKl
      _ ≤ (K * ℓ / α) * (2 * K * (‖Ps‖ * dist v v')) := by gcongr
      _ = _ := by ring
  refine ⟨h, by simp [hhdef, hW0, lp_J_zero L Pu hN0], fun v => by
    rw [hhdef]
    simp only [map_neg]
    rw [lp_J_Pu L Pu hK hα hPu2 hcomm hu hN hN0], fun v v' => by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hlip v v', fun e he => ?_⟩
  set u := lpCore L Pu Nt α e (W e) with hudef
  have hfixt : ∀ t, 0 ≤ t → W e t = Real.exp (α / 2 * t) • u t := by
    intro t ht
    have h1 := congrArg (fun f : ℝ →ᵇ (Fin n → ℝ) => f t) (hW e)
    rw [← h1, hΦ, max_eq_left ht, he]
  have hinv : ∀ t, 0 ≤ t → u t = Real.exp (-(α / 2) * t) • W e t := by
    intro t ht
    rw [hfixt t ht, smul_smul, ← Real.exp_add]
    have : -(α / 2) * t + α / 2 * t = 0 := by ring
    rw [this, Real.exp_zero, one_smul]
  have hGu : ∀ s, 0 ≤ s → lpG Nt α (W e) s = Nt (u s) := by
    intro s hs
    rw [lpG, hinv s hs]
  have hWe : ‖W e‖ ≤ 2 * K * ‖e‖ := by
    have := hWd e 0
    rwa [hW0, dist_zero_right, map_zero, sub_zero, he] at this
  have hbd : ∀ t, 0 ≤ t → ‖u t‖ ≤ Real.exp (-(α / 2) * t) * ‖W e‖ := by
    intro t ht
    rw [hinv t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm _ t)
      (Real.exp_pos _).le
  refine ⟨u, ?_, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · simp only [hudef, lpCore, zero_smul, NormedSpace.exp_zero, intervalIntegral.integral_same,
      add_zero, hhdef]
    rw [sub_eq_add_neg]
    rfl
  · have := lp_core_hasDerivAt L Pu hNc (α := α) e (W e) t
    rwa [hGu t ht] at this
  · refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => hbd t ht) ?_
    have h1 : Tendsto (fun t : ℝ => -(α / 2) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const ‖W e‖
  · refine (hbd t ht).trans ?_
    have he1 : Real.exp (-(α / 2) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc Real.exp (-(α / 2) * t) * ‖W e‖ ≤ 1 * ‖W e‖ :=
          mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
      _ ≤ 2 * K * ‖e‖ := by rw [one_mul]; exact hWe

/-- Acemoglu, Theorem 7.19, MS p. 295 (local stable manifold theorem for hyperbolic `C¹` flows),
with confinement and a prescribed Lipschitz bound. For `C¹` `G` on `ℝⁿ` with `G(x*) = 0` and
hyperbolic `A = DG(x*)`, and for every `r₀ > 0`, `c₀ > 0`, there are `δ > 0` and a map `h` into
the unstable subspace of `A` with `h 0 = 0` and Lipschitz constant `c₀`, such that from every
`x* + e + h(e)` with `e` in the stable subspace and `‖e + h(e)‖ < δ` the system `ẋ = G(x)` has a
solution on `[0, ∞)` that converges to `x*`, stays within `r₀` of `x*`, and is the only solution
from that point. -/
theorem stableManifoldLocal (G : (Fin n → ℝ) → Fin n → ℝ)
    (DG : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (xs : Fin n → ℝ)
    (hG : ∀ x, HasFDerivAt G (DG x) x) (hDGc : Continuous DG) (hxs : G xs = 0)
    (hA : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
    {r₀ c₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) :
    ∃ (δ : ℝ) (h : (Fin n → ℝ) → Fin n → ℝ), 0 < δ ∧ h 0 = 0 ∧
      (∀ v, h v ∈ saddleStableSpace
        (-LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))) ∧
      (∀ v w, ‖h v - h w‖ ≤ c₀ * ‖v - w‖) ∧
      ∀ e ∈ saddleStableSpace (LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))),
        ‖e + h e‖ < δ → ∃ x : ℝ → Fin n → ℝ, x 0 = xs + e + h e ∧
          (∀ t, 0 ≤ t → HasDerivAt x (G (x t)) t) ∧ Tendsto x atTop (𝓝 xs) ∧
          (∀ t, 0 ≤ t → ‖x t - xs‖ ≤ r₀) ∧
          ∀ y : ℝ → Fin n → ℝ, y 0 = xs + e + h e →
            (∀ t, 0 ≤ t → HasDerivAt y (G (y t)) t) → ∀ t, 0 ≤ t → y t = x t := by
  set A := LinearMap.toMatrix' (DG xs : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) with hAdef
  set L := matrixCLM A
  have hL : L = DG xs := by
    ext1 v
    change A *ᵥ v = DG xs v
    rw [hAdef, LinearMap.toMatrix'_mulVec]
    rfl
  obtain ⟨Ps, Pu, K, α, hK, hα, hsum, hPsE, hPuF, hPsId, hPuId, hcomm, hs, hu⟩ :=
    exponential_dichotomy A hA
  have hPs2 : ∀ v, Ps (Ps v) = Ps v := fun v => hPsId _ (hPsE v)
  have hPu2 : ∀ v, Pu (Pu v) = Pu v := fun v => hPuId _ (hPuF v)
  have hPsPu : ∀ v, Ps (Pu v) = 0 := fun v => by
    have := hsum (Pu v)
    rw [hPu2] at this
    simpa using this
  -- the small Lipschitz constant
  set P := ‖Ps‖
  have hP : 0 ≤ P := norm_nonneg _
  set ℓr : ℝ := α * c₀ / (6 * K * (1 + c₀) * (1 + K * P))
  have hKP : 0 ≤ K * P := mul_nonneg hK.le hP
  have hℓr : 0 < ℓr := by positivity
  set ℓ : ℝ≥0 := Real.toNNReal ℓr
  have hℓc : (ℓ : ℝ) = ℓr := Real.coe_toNNReal _ hℓr.le
  have hℓ : 3 * K * ℓ / α ≤ 1 / 2 := by
    rw [hℓc]
    have e1 : 3 * K * ℓr / α = c₀ / (2 * ((1 + c₀) * (1 + K * P))) := by
      simp only [ℓr]
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc₀.le hKP]
  have hℓlip : K * ℓ / α * (2 * K) * ‖Ps‖ ≤ c₀ := by
    rw [hℓc]
    have e1 : K * ℓr / α * (2 * K) * P = c₀ * (K * P) / (3 * ((1 + c₀) * (1 + K * P))) := by
      simp only [ℓr]
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc₀.le hKP, mul_nonneg (mul_nonneg hc₀.le hc₀.le) hKP]
  -- the nonlinearity and its small Lipschitz constant on a ball
  set N : (Fin n → ℝ) → Fin n → ℝ := fun u => G (xs + u) - L u
  have hNd : ∀ u, HasFDerivAt N (DG (xs + u) - L) u := by
    intro u
    have h1 := (hG (xs + u)).comp u ((hasFDerivAt_id u).const_add xs)
    exact (h1.sub L.hasFDerivAt).congr_fderiv (by simp)
  obtain ⟨δ0, hδ0, hδ0b⟩ := Metric.continuousAt_iff.1 (hDGc.continuousAt (x := xs)) ℓr hℓr
  set r := min (δ0 / 2) r₀
  have hr : 0 < r := lt_min (by positivity) hr₀
  have hNlip : ∀ a ∈ Metric.closedBall (0 : Fin n → ℝ) r, ∀ b ∈ Metric.closedBall 0 r,
      ‖N b - N a‖ ≤ ℓr * ‖b - a‖ := by
    intro a ha b hb
    refine (convex_closedBall (0 : Fin n → ℝ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hNd z).hasFDerivWithinAt) (fun z hz => ?_) ha hb
    have hz' : dist (xs + z) xs < δ0 := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have := mem_closedBall_zero_iff.1 hz
      have hrd : r ≤ δ0 / 2 := min_le_left _ _
      linarith
    rw [hL, ← dist_eq_norm]
    exact (hδ0b hz').le
  obtain ⟨ρ, hρ, hρmem, hρid⟩ := existUniq_retract_pi (0 : Fin n → ℝ) r hr.le
  set Nt : (Fin n → ℝ) → Fin n → ℝ := fun u => N (ρ u)
  have hNt : LipschitzWith ℓ Nt := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, hℓc]
    have h1 := hNlip (ρ b) (hρmem b) (ρ a) (hρmem a)
    have h2 := hρ.dist_le_mul a b
    rw [NNReal.coe_one, one_mul, dist_eq_norm] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hℓr.le)
  have hNt0 : Nt 0 = 0 := by
    simp only [Nt, N]
    rw [hρid 0 (Metric.mem_closedBall_self hr.le), add_zero, hxs, map_zero, sub_zero]
  obtain ⟨h, h0, hPuh, hhlip, hsol⟩ := stableManifoldLocal_lp L Ps Pu hK hα hsum hPs2 hPu2
    hcomm hs hu hNt hNt0 hℓ
  -- the neighbourhood
  set δ := r / (2 * K * (‖Ps‖ + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, h, hδ, h0, fun e => hPuh e ▸ hPuF (h e), fun v w =>
    (hhlip v w).trans (mul_le_mul_of_nonneg_right hℓlip (norm_nonneg _)), fun e heE hB => ?_⟩
  have he : Ps e = e := hPsId e heE
  have hsmall : 2 * K * ‖e‖ ≤ r := by
    have h1 : Ps (e + h e) = e := by rw [map_add, he, ← hPuh e, hPsPu, add_zero]
    have h3 : ‖e‖ ≤ ‖Ps‖ * δ := by
      calc ‖e‖ = ‖Ps (e + h e)‖ := by rw [h1]
        _ ≤ ‖Ps‖ * ‖e + h e‖ := Ps.le_opNorm _
        _ ≤ ‖Ps‖ * δ := mul_le_mul_of_nonneg_left hB.le (norm_nonneg _)
    have h4 : 2 * K * (‖Ps‖ * δ) ≤ r := by
      have hPn := norm_nonneg Ps
      have : 2 * K * ((‖Ps‖ + 1) * δ) = r := by
        simp only [δ]
        field_simp
      nlinarith
    nlinarith
  obtain ⟨u, hu0, hud, hulim, hub⟩ := hsol e he
  have hGu : ∀ t, 0 ≤ t → L (u t) + Nt (u t) = G (xs + u t) := by
    intro t ht
    have hmem : u t ∈ Metric.closedBall (0 : Fin n → ℝ) r :=
      mem_closedBall_zero_iff.2 ((hub t ht).trans hsmall)
    simp only [Nt, N]
    rw [hρid _ hmem]
    abel
  have hx : ∀ t, 0 ≤ t → HasDerivAt (fun t => xs + u t) (G (xs + u t)) t := fun t ht => by
    rw [← hGu t ht]
    exact (hud t ht).const_add xs
  refine ⟨fun t => xs + u t, by beta_reduce; rw [hu0, add_assoc], hx, ?_, fun t ht => ?_, ?_⟩
  · simpa using hulim.const_add xs
  · rw [add_sub_cancel_left]
    exact ((hub t ht).trans hsmall).trans (min_le_right _ _)
  · intro y hy0 hy t ht
    refine stableManifold_unique_of_C1 hG hDGc hx hy ?_ ht
    rw [hy0, hu0, add_assoc]

/-- The stable subspace in `stableManifoldLocal` has dimension `stableEigenCount A`. -/
theorem stableManifoldLocal_finrank (A : Matrix (Fin n) (Fin n) ℝ) :
    finrank ℝ (saddleStableSpace A) = stableEigenCount A := by
  rw [saddle_finrank_real, saddle_finrank_complex]

/-- In `stableManifoldLocal` the stable and unstable subspaces are disjoint. -/
theorem stableManifoldLocal_disjoint (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : DifferentialEquations.IsHyperbolic A) :
    Disjoint (saddleStableSpace A) (saddleStableSpace (-A)) :=
  (dichotomy_isCompl A hA).disjoint

end StableManifoldLocal

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Acemoglu–Guerrieri: nonlinear saddle-path stability of the CGP (Exercise 20.16(5))

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.16(5), MS p. 847: the detrended
system (20.80) in `(ϕ, χ, κ)` is locally saddle-path stable at the rest point `(ϕ*, χ*, 1)` of
the CGP (Exercise 20.16(4)). The linearisation has two negative eigenvalues and one positive one
(`exercise_20_16_5`); here the nonlinear statement is proved from the stable manifold theorem for
flows (Theorem 7.19, in the confined form `stableManifoldLocal`).

* `AcemogluGuerrieri.field`: the right side of (20.80) as a map `ℝ³ → ℝ³`;
  `AcemogluGuerrieri.restPoint`: `(ϕ*, χ*, 1)`.
* `acemogluGuerrieri_field_contDiffAt`: the field is `C¹` near the rest point (it involves
  `χ^{−(1−α₁)}`, `κ^{−(1−α₁)}` and `η(κ)`, so it is only `C¹` where `χ, κ > 0`).
* `acemogluGuerrieri_jacobian`: the Jacobian at the rest point is
  `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` (entries from `exercise_20_16_5_partials`).
* `acemogluGuerrieri_saddle3_hyperbolic`, `acemogluGuerrieri_saddle3_stableEigenCount`: such a
  matrix with `J₁₂ < 0`, `μ < 0` is hyperbolic with two stable eigenvalues;
  `acemogluGuerrieri_saddle3_jump_not_mem`: the `ϕ` direction `(1, 0, 0)` is not in its stable
  subspace, so the stable subspace is a graph over the `(χ, κ)` coordinates.
* `acemogluGuerrieri_cutoff`: a smooth bounded function equal to the identity near `0`, used to
  extend the field from a ball around the rest point to a `C¹` field on all of `ℝ³` (the extension
  is only used inside the ball, where it equals (20.80)).
* `exercise_20_16_5_nonlinear`: under (20.37), (20.64), `θ > 0` and the transversality condition
  `(1−θ)a₁/(1−α₁) < ρ − n`, there are a 2-dimensional subspace `S`, a Lipschitz graph map `h`
  and radii such that (i) from every point `x* + e + h(e)` (`e ∈ S`, small) the system (20.80)
  itself has a solution converging to the rest point, staying in a small ball where `ϕ, χ, κ > 0`,
  and unique among solutions staying in that ball; (ii) for every pair of predetermined values
  `(χ₀, κ₀)` near `(χ*, 1)` there is exactly one jump value `ϕ₀` with `(ϕ₀, χ₀, κ₀)` on this local
  stable manifold. Its hypotheses hold for a concrete economy
  (`exercise_20_16_5_nonlinear_hypotheses`).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set Polynomial Module
open AcemogluGuerrieri Acemoglu.OptimalControl Acemoglu.DifferentialEquations

section AcemogluGuerrieriSaddlePath

namespace AcemogluGuerrieri

variable (E : AcemogluGuerrieri)

/-- (20.80) as a vector field on `ℝ³`, coordinates `(ϕ, χ, κ)`. -/
noncomputable def field (n ρ θ a₁ a₂ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![E.phiDot ρ θ a₁ (v 0) (v 1) (v 2), E.chiDot n a₁ (v 0) (v 1) (v 2),
    E.kappaDot n a₁ a₂ (v 0) (v 1) (v 2)]

/-- The rest point `(ϕ*, χ*, 1)` of (20.80) (Exercise 20.16(4)). -/
noncomputable def restPoint (n ρ θ a₁ : ℝ) : Fin 3 → ℝ :=
  ![E.phiStar n ρ θ a₁, E.chiStar ρ θ a₁, 1]

end AcemogluGuerrieri

variable {E : AcemogluGuerrieri}

/-- The rest point is an equilibrium of `AcemogluGuerrieri.field` (Exercise 20.16(4)). -/
theorem acemogluGuerrieri_field_restPoint (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ a₂ : ℝ}
    (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    E.field n ρ θ a₁ a₂ (E.restPoint n ρ θ a₁) = 0 := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := exercise_20_16_4 (n := n) (a₂ := a₂) hv hε hθ hP
  funext i
  fin_cases i
  · exact h1
  · exact h3
  · exact h4 _ _

/-- The field (20.80) is `C¹` at the rest point (hence on a neighbourhood of it). -/
theorem acemogluGuerrieri_field_contDiffAt (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ a₂ : ℝ}
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) :
    ContDiffAt ℝ 1 (E.field n ρ θ a₁ a₂) (E.restPoint n ρ θ a₁) := by
  have hχ := acemogluGuerrieri_chiStar_pos hv hP
  have hη := acemogluGuerrieri_eta_one_pos hv
  have hc0 := acemogluGuerrieri_c_pos hv
  have hγ := hv.γ_pos
  have hα2 : 0 < E.α₂ := by linarith [hv.α₁_pos, hv.α₁_lt_α₂]
  have h1e : 1 - E.ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
  have r1 : E.restPoint n ρ θ a₁ 1 = E.chiStar ρ θ a₁ := rfl
  have r2 : E.restPoint n ρ θ a₁ 2 = 1 := rfl
  have k1 : (1 : ℝ) + E.c * ((1 - 1) / 1) ≠ 0 := by norm_num
  have k2 : ((1 : ℝ) + E.c * ((1 - 1) / 1))⁻¹ ≠ 0 := by norm_num
  have k3 : (1 : ℝ) + E.α₁ / E.α₂ * ((1 - 1) / 1) ≠ 0 := by norm_num
  have k4 : (1 : ℝ) ≠ 0 := one_ne_zero
  have k6 : E.chiStar ρ θ a₁ ≠ 0 := hχ.ne'
  have k7 : E.γ ^ (E.ε / (E.ε - 1)) * (1 + E.α₁ / E.α₂ * ((1 - 1) / 1)) ^ (E.ε / (E.ε - 1)) ≠
      0 := by
    rw [show (1 : ℝ) + E.α₁ / E.α₂ * ((1 - 1) / 1) = 1 by ring, one_rpow, mul_one]
    positivity
  have k5 : (1 - E.ε)⁻¹ + (E.α₂ - E.α₁) * (1 - (1 + E.c * ((1 - 1) / 1))⁻¹) ≠ 0 := by
    simp [h1e]
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · simp only [AcemogluGuerrieri.field, AcemogluGuerrieri.phiDot, AcemogluGuerrieri.eta,
      AcemogluGuerrieri.lam]
    simp only [Fin.isValue, one_div, neg_sub, Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop (disch := first | assumption | (simp only [r1, r2]; assumption))
  · simp only [AcemogluGuerrieri.field, AcemogluGuerrieri.chiDot, AcemogluGuerrieri.chiGrowth,
      AcemogluGuerrieri.eta, AcemogluGuerrieri.lam]
    simp only [Fin.isValue, neg_sub, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop (disch := first | assumption | (simp only [r1, r2]; assumption))
  · simp only [AcemogluGuerrieri.field, AcemogluGuerrieri.kappaDot, AcemogluGuerrieri.chiGrowth,
      AcemogluGuerrieri.eta, AcemogluGuerrieri.lam]
    simp only [Fin.isValue, neg_sub, Fin.reduceFinMk, Matrix.cons_val]
    fun_prop (disch := first | assumption | (simp only [r1, r2]; assumption))

/-- Acemoglu, Exercise 20.16(5), MS p. 847: the Jacobian of (20.80) at the rest point, as a
matrix, for any Fréchet derivative `D` there: `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` with
`J₁₂, J₂₂, μ` as in `exercise_20_16_5_partials` and `J₁₃, J₂₃` the `κ`-partials. -/
theorem acemogluGuerrieri_jacobian (hv : E.Valid) (hε : E.ε ≠ 1) {n ρ θ a₁ a₂ : ℝ}
    (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) {D : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hD : HasFDerivAt (E.field n ρ θ a₁ a₂) D (E.restPoint n ρ θ a₁)) :
    LinearMap.toMatrix' (D : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      !![0, -(E.phiStar n ρ θ a₁ * (1 - E.α₁) * (ρ + θ * (a₁ / (1 - E.α₁))) /
            (θ * E.chiStar ρ θ a₁)), D (Pi.single 2 1) 0;
          -1, ρ + θ * (a₁ / (1 - E.α₁)) - n - a₁ / (1 - E.α₁), D (Pi.single 2 1) 1;
          0, 0, -((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁))))] := by
  obtain ⟨p00, p01, p10, p11, p20, p21, p22⟩ :=
    exercise_20_16_5_partials (n := n) (a₂ := a₂) hv hε hθ hP
  have hl : ∀ (j : Fin 3) (i : Fin 3), HasDerivAt
      (fun t => E.field n ρ θ a₁ a₂ (Function.update (E.restPoint n ρ θ a₁) j t) i)
      (D (Pi.single j 1) i) (E.restPoint n ρ θ a₁ j) := by
    intro j i
    have h1 := hD
    rw [← Function.update_eq_self j (E.restPoint n ρ θ a₁)] at h1
    exact hasDerivAt_pi.1 (h1.comp_hasDerivAt _ (hasDerivAt_update _ j _)) i
  ext i j
  rw [LinearMap.toMatrix'_apply]
  fin_cases i <;> fin_cases j
  · exact (hl 0 0).unique (by convert p00 using 1 <;> rfl)
  · exact (hl 1 0).unique (by convert p01 using 1 <;> rfl)
  · simp
  · exact (hl 0 1).unique (by convert p10 using 1 <;> rfl)
  · exact (hl 1 1).unique (by convert p11 using 1 <;> rfl)
  · simp
  · exact (hl 0 2).unique (by convert p20 using 1 <;> rfl)
  · exact (hl 1 2).unique (by convert p21 using 1 <;> rfl)
  · exact (hl 2 2).unique (by convert p22 using 1 <;> rfl)

/-- A matrix `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` with `J₁₂ < 0` and `μ < 0` is
hyperbolic: no eigenvalue on the imaginary axis. -/
theorem acemogluGuerrieri_saddle3_hyperbolic {J₁₂ J₂₂ J₁₃ J₂₃ μ : ℝ} (h12 : J₁₂ < 0)
    (hμ : μ < 0) :
    DifferentialEquations.IsHyperbolic
      (!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨l1, l2, h1, h2, hsum, hprod, -, -⟩ :=
    exercise_20_16_5_eigen (J₁₃ := J₁₃) (J₂₃ := J₂₃) (J₂₂ := J₂₂) h12 hμ
  intro z hz
  have hs : (l1 : ℂ) + l2 = J₂₂ := by exact_mod_cast hsum
  have hp : (l1 : ℂ) * l2 = J₁₂ := by exact_mod_cast hprod
  have e : ((!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ).map
      (algebraMap ℝ ℂ) - z • 1).det = -((z - μ) * (z - l1) * (z - l2)) := by
    rw [Matrix.det_fin_three]
    simp
    linear_combination (z - μ) * hp - (z - μ) * z * hs
  rw [e, neg_eq_zero] at hz
  rcases mul_eq_zero.1 hz with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [sub_eq_zero.1 h]; simp; linarith
    · rw [sub_eq_zero.1 h]; simp; linarith
  · rw [sub_eq_zero.1 h]; simp; linarith

/-- A matrix `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` with `J₁₂ < 0` and `μ < 0` has exactly
two eigenvalues with negative real part (counted with multiplicity). -/
theorem acemogluGuerrieri_saddle3_stableEigenCount {J₁₂ J₂₂ J₁₃ J₂₃ μ : ℝ} (h12 : J₁₂ < 0)
    (hμ : μ < 0) :
    stableEigenCount (!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ) = 2 := by
  obtain ⟨l1, l2, h1, h2, -, -, -, hcp⟩ :=
    exercise_20_16_5_eigen (J₁₃ := J₁₃) (J₂₃ := J₂₃) (J₂₂ := J₂₂) h12 hμ
  rw [stableEigenCount, hcp, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_C,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  simp [hμ, h1, h2.le]

/-- For `[[0, J₁₂, J₁₃], [−1, J₂₂, J₂₃], [0, 0, μ]]` with `J₁₂ < 0`, `μ < 0`, the jump direction
`(1, 0, 0)` is not in the stable subspace: along `e^{tA}(1, 0, 0)` the left-eigenvector coordinate
`ϕ − l₂χ + w₂κ` of the positive root `l₂` grows like `e^{l₂t}`. -/
theorem acemogluGuerrieri_saddle3_jump_not_mem {J₁₂ J₂₂ J₁₃ J₂₃ μ : ℝ} (h12 : J₁₂ < 0)
    (hμ : μ < 0) :
    (Pi.single 0 1 : Fin 3 → ℝ) ∉
      saddleStableSpace (!![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ] : Matrix (Fin 3) (Fin 3) ℝ) := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := !![0, J₁₂, J₁₃; -1, J₂₂, J₂₃; 0, 0, μ]
  obtain ⟨l1, l2, -, h2, hsum, hprod, -, -⟩ :=
    exercise_20_16_5_eigen (J₁₃ := J₁₃) (J₂₃ := J₂₃) (J₂₂ := J₂₂) h12 hμ
  intro hmem
  set w2 := (J₁₃ - l2 * J₂₃) / (l2 - μ)
  have hw : w2 * (l2 - μ) = J₁₃ - l2 * J₂₃ := div_mul_cancel₀ _ (by linarith)
  set y : ℝ → Fin 3 → ℝ := fun t => NormedSpace.exp (t • matrixCLM M) (Pi.single 0 1)
  have hy : ∀ t, HasDerivAt y (M.mulVec (y t)) t := by
    intro t
    have := saddle_solution_hasDerivAt M (xs := 0) (b := 0) (by simp) (Pi.single 0 1) t
    simpa [y] using this
  set z : ℝ → ℝ := fun t => y t 0 - l2 * y t 1 + w2 * y t 2
  have hz : ∀ t, HasDerivAt z (l2 * z t) t := by
    intro t
    have hy' := hasDerivAt_pi.1 (hy t)
    have := ((hy' 0).sub ((hy' 1).const_mul l2)).add ((hy' 2).const_mul w2)
    refine this.congr_deriv ?_
    simp only [z, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp
    linear_combination (-(y t 1)) * hprod + (l2 * y t 1) * hsum - (y t 2) * hw
  have hz0 : z 0 = 1 := by simp [z, y]
  have hconst : ∀ t, Real.exp (-l2 * t) * z t = 1 := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => Real.exp (-l2 * s) * z s) 0 s := by
      intro s
      have h1 : HasDerivAt (fun s => Real.exp (-l2 * s)) (-l2 * Real.exp (-l2 * s)) s := by
        have := ((hasDerivAt_id s).const_mul (-l2)).exp
        exact this.congr_deriv (by simp only [id, mul_one]; ring)
      exact (h1.mul (hz s)).congr_deriv (by ring)
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      t 0
    rw [this]
    simp [hz0]
  have hge : ∀ t, 0 ≤ t → 1 ≤ z t := by
    intro t ht
    have h := hconst t
    have he : Real.exp (-l2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hp := Real.exp_pos (-l2 * t)
    nlinarith
  have hlim : Tendsto z atTop (𝓝 0) := by
    have hy0 := saddle_tendsto M hmem
    have hc : Continuous fun v : Fin 3 → ℝ => v 0 - l2 * v 1 + w2 * v 2 := by fun_prop
    have h := (hc.tendsto 0).comp hy0
    rw [show ((0 : Fin 3 → ℝ) 0 - l2 * (0 : Fin 3 → ℝ) 1 + w2 * (0 : Fin 3 → ℝ) 2) = 0 by
      simp] at h
    exact h
  have := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hge)
  linarith

/-- A smooth bounded function equal to the identity on `[−b, b]`: `s(v) = v·f(v)` with `f` a
smooth bump equal to `1` on `[−b, b]` and supported in `(−2b, 2b)`; `|s| ≤ 2b`. -/
theorem acemogluGuerrieri_cutoff {b : ℝ} (hb : 0 < b) :
    ∃ s : ℝ → ℝ, ContDiff ℝ 1 s ∧ (∀ v, |v| ≤ b → s v = v) ∧ ∀ v, |s v| ≤ 2 * b := by
  let f : ContDiffBump (0 : ℝ) := ⟨b, 2 * b, hb, by linarith⟩
  refine ⟨fun v => v * f v, contDiff_id.mul f.contDiff, fun v hv => ?_, fun v => ?_⟩
  · change v * f v = v
    rw [f.one_of_mem_closedBall (by simpa [Real.dist_eq] using hv), mul_one]
  · by_cases hv : |v| < 2 * b
    · rw [abs_mul, abs_of_nonneg f.nonneg]
      calc |v| * f v ≤ |v| * 1 := mul_le_mul_of_nonneg_left f.le_one (abs_nonneg v)
        _ ≤ 2 * b := by linarith
    · have : f v = 0 := by
        rw [← Function.notMem_support, f.support_eq]
        simpa [Real.dist_eq] using hv
      simp only [this, mul_zero, abs_zero]
      positivity

/-- Extension of a field that is `C¹` at `x*` to a `C¹` field on all of `ℝᵐ` that agrees with it
on a closed ball `‖x − x*‖ ≤ b` (with `b ≤ β` for a prescribed `β > 0`): compose with the smooth
coordinatewise retraction `x ↦ x* + s(x − x*)` of `acemogluGuerrieri_cutoff`. -/
theorem acemogluGuerrieri_extend {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ} {xs : Fin m → ℝ}
    (hF : ContDiffAt ℝ 1 F xs) {β : ℝ} (hβ : 0 < β) :
    ∃ (b : ℝ) (G : (Fin m → ℝ) → Fin m → ℝ), 0 < b ∧ b ≤ β ∧ ContDiff ℝ 1 G ∧
      (∀ x, ‖x - xs‖ ≤ b → G x = F x) ∧ ∀ x, ‖x - xs‖ ≤ b → ContDiffAt ℝ 1 F x := by
  obtain ⟨a, ha, hnb⟩ := Metric.eventually_nhds_iff.1 (hF.eventually (by simp))
  have hmin : 0 < min a β := lt_min ha hβ
  set b := min a β / 4
  have hb : 0 < b := by positivity
  obtain ⟨s, hs, hsid, hsb⟩ := acemogluGuerrieri_cutoff hb
  set σ : (Fin m → ℝ) → Fin m → ℝ := fun x i => xs i + s (x i - xs i)
  have hσ : ContDiff ℝ 1 σ := contDiff_pi.2 fun i =>
    contDiff_const.add (hs.comp ((contDiff_apply ℝ ℝ i).sub contDiff_const))
  have hσa : ∀ x, dist (σ x) xs < a := by
    intro x
    rw [dist_eq_norm]
    have h1 : ‖σ x - xs‖ ≤ 2 * b := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      simp only [σ, Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs]
      exact hsb _
    have h2 : 2 * b < a := by
      simp only [b]
      linarith [min_le_left a β]
    linarith
  have h2b : b < a := by
    simp only [b]
    linarith [min_le_left a β]
  refine ⟨b, fun x => F (σ x), hb, by simp only [b]; linarith [min_le_right a β],
    contDiff_iff_contDiffAt.2 fun x => (hnb (hσa x)).comp x hσ.contDiffAt, fun x hx => ?_,
    fun x hx => hnb (by rw [dist_eq_norm]; linarith)⟩
  have hσx : σ x = x := by
    funext i
    have h1 := norm_le_pi_norm (x - xs) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    simp only [σ]
    rw [hsid _ (h1.trans hx)]
    ring
  simp only [hσx]

/-- The local stable manifold as a graph over the predetermined coordinates. Let `S ⊆ ℝ³` be a
plane not containing the jump direction `e₀ = (1, 0, 0)`. Then there is `C ≥ 1` such that for
every `h` with `h 0 = 0` and Lipschitz constant `1/(2C)`, and every target `q`, there is exactly
one `e ∈ S` such that `e + h(e)` has the coordinates `1, 2` of `q`, and `‖e + h(e)‖ ≤ 4C‖q‖`.
(Projecting along `e₀` onto `S`, `e` is the fixed point of the contraction
`e ↦ P(q) − P(h(e))`.) -/
theorem acemogluGuerrieri_graph {S : Submodule ℝ (Fin 3 → ℝ)} (hS : finrank ℝ S = 2)
    (h0S : (Pi.single 0 1 : Fin 3 → ℝ) ∉ S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : (Fin 3 → ℝ) → Fin 3 → ℝ, h 0 = 0 →
      (∀ v w, ‖h v - h w‖ ≤ ‖v - w‖ / (2 * C)) → ∀ q : Fin 3 → ℝ,
      ∃ e ∈ S, ‖e + h e‖ ≤ 4 * C * ‖q‖ ∧ (e + h e) 1 = q 1 ∧ (e + h e) 2 = q 2 ∧
        ∀ e' ∈ S, (e' + h e') 1 = q 1 → (e' + h e') 2 = q 2 → e' = e := by
  set e₀ : Fin 3 → ℝ := Pi.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e₀] at this
  have hc : IsCompl S (ℝ ∙ e₀) := by
    refine (Submodule.isCompl_iff_disjoint _ _ ?_).2
      (Submodule.disjoint_span_singleton_of_notMem h0S)
    rw [Module.finrank_fin_fun, hS, finrank_span_singleton he₀]
  set Pe := S.projection (ℝ ∙ e₀) hc
  set Pc : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap Pe
  have hPc : ∀ v, Pc v = Pe v := fun _ => rfl
  set C := ‖Pc‖ + 1
  have hC : 1 ≤ C := by simp only [C]; linarith [norm_nonneg Pc]
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC, fun h h0 hlip q => ?_⟩
  have hspan : ∀ v : Fin 3 → ℝ, v ∈ (ℝ ∙ e₀) ↔ v 1 = 0 ∧ v 2 = 0 := by
    intro v
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      simp [e₀]
    · rintro ⟨h1, h2⟩
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i <;> simp [e₀, h1, h2]
  set T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun e => Pc q - Pc (h e)
  have hPn : ‖Pc‖ / (2 * C) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    simp only [C]
    linarith
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have e1 : T v - T w = Pc (h w - h v) := by
      simp only [T, map_sub]
      abel
    rw [e1]
    calc ‖Pc (h w - h v)‖ ≤ ‖Pc‖ * ‖h w - h v‖ := Pc.le_opNorm _
      _ ≤ ‖Pc‖ * (‖w - v‖ / (2 * C)) := mul_le_mul_of_nonneg_left (hlip w v) (norm_nonneg _)
      _ = ‖Pc‖ / (2 * C) * ‖v - w‖ := by rw [norm_sub_rev w v]; ring
      _ ≤ 1 / 2 * ‖v - w‖ := mul_le_mul_of_nonneg_right hPn (norm_nonneg _)
      _ = ((1 / 2 : NNReal) : ℝ) * ‖v - w‖ := by norm_num
  set e := ContractingWith.fixedPoint T hT
  have hfix : T e = e := hT.fixedPoint_isFixedPt
  have hTmem : ∀ v, T v ∈ S := fun v => by
    simp only [T, ← map_sub, hPc]
    exact Submodule.projection_apply_mem hc _
  have heS : e ∈ S := hfix ▸ hTmem e
  have hchar : ∀ e' ∈ S, ((e' + h e') 1 = q 1 ∧ (e' + h e') 2 = q 2) → T e' = e' := by
    intro e' he' hq
    have hPe' : Pe e' = e' := Submodule.projection_apply_of_mem_left hc he'
    have hm : e' + h e' - q ∈ (ℝ ∙ e₀) := by
      rw [hspan]
      simp only [Pi.sub_apply, hq.1, hq.2, sub_self, and_self]
    rw [← Submodule.projection_apply_eq_zero_iff hc] at hm
    simp only [map_sub, map_add] at hm
    simp only [T, hPc]
    linear_combination -hm + hPe'
  have hcoord : (e + h e) 1 = q 1 ∧ (e + h e) 2 = q 2 := by
    have hPe : Pe e = e := Submodule.projection_apply_of_mem_left hc heS
    have hm : Pe (e + h e - q) = 0 := by
      simp only [map_sub, map_add]
      have := hfix
      simp only [T, hPc] at this
      linear_combination hPe - this
    rw [Submodule.projection_apply_eq_zero_iff hc, hspan] at hm
    simp only [Pi.sub_apply, sub_eq_zero] at hm
    exact hm
  have hT0 : T 0 = Pc q := by simp [T, h0]
  have he_le : ‖e‖ ≤ 2 * ‖Pc q‖ := by
    have h1 := hT.2.dist_le_mul e 0
    rw [hfix, hT0, dist_eq_norm, dist_eq_norm, sub_zero] at h1
    have h2 : ‖e‖ ≤ ‖e - Pc q‖ + ‖Pc q‖ := by
      calc ‖e‖ = ‖(e - Pc q) + Pc q‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    push_cast at h1
    linarith
  have hhe : ‖h e‖ ≤ ‖e‖ := by
    have h1 := hlip e 0
    rw [h0, sub_zero, sub_zero] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg e]
  refine ⟨e, heS, ?_, hcoord.1, hcoord.2, fun e' he' h1 h2 =>
    hT.fixedPoint_unique' (hchar e' he' ⟨h1, h2⟩) hfix⟩
  calc ‖e + h e‖ ≤ ‖e‖ + ‖h e‖ := norm_add_le _ _
    _ ≤ 2 * (2 * ‖Pc q‖) := by linarith
    _ ≤ 2 * (2 * (‖Pc‖ * ‖q‖)) := by gcongr; exact Pc.le_opNorm q
    _ ≤ 4 * C * ‖q‖ := by
      have := norm_nonneg q
      simp only [C]
      nlinarith

/-- Acemoglu, Exercise 20.16(5), MS p. 847 (nonlinear local saddle-path stability of the CGP).
Under (20.37) (`E.Valid`), (20.64), `θ > 0`, `ρ + θa₁/(1−α₁) > 0` and the transversality
condition `(1−θ)a₁/(1−α₁) < ρ − n`, write `x* = (ϕ*, χ*, 1)` for the rest point of (20.80). There
are a plane `S ⊆ ℝ³` (the stable subspace of the Jacobian), a subspace `T` with `S ∩ T = 0`, a map
`h` into `T` with `h 0 = 0` and Lipschitz constant `1`, and radii `b, η, δ > 0` such that
* (local stable manifold) from every `x* + e + h(e)` with `e ∈ S`, `‖e + h(e)‖ < η`, the system
  (20.80) itself has a solution on `[0, ∞)` that converges to `x*`, stays within `b` of `x*`
  (where `ϕ, χ, κ > 0` and (20.80) is `C¹`), and is the only solution of (20.80) from that point
  staying within `b`;
* (saddle path) for every predetermined state `(χ₀, κ₀)` with `|χ₀ − χ*| < δ`, `|κ₀ − 1| < δ`
  there is exactly one jump value `ϕ₀` with `(ϕ₀, χ₀, κ₀)` on this manifold. -/
theorem exercise_20_16_5_nonlinear (hv : E.Valid) {n ρ θ a₁ a₂ : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁)))
    (htvc : (1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n) :
    ∃ (S T : Submodule ℝ (Fin 3 → ℝ)) (h : (Fin 3 → ℝ) → Fin 3 → ℝ) (b η δ : ℝ),
      finrank ℝ S = 2 ∧ Disjoint S T ∧ (∀ v, h v ∈ T) ∧ h 0 = 0 ∧
      (∀ v w, ‖h v - h w‖ ≤ ‖v - w‖) ∧ 0 < b ∧ 0 < η ∧ 0 < δ ∧
      (∀ v, ‖v - E.restPoint n ρ θ a₁‖ < b → ContDiffAt ℝ 1 (E.field n ρ θ a₁ a₂) v) ∧
      (∀ e ∈ S, ‖e + h e‖ < η → ∃ x : ℝ → Fin 3 → ℝ,
          x 0 = E.restPoint n ρ θ a₁ + e + h e ∧
          (∀ t, 0 ≤ t → HasDerivAt x (E.field n ρ θ a₁ a₂ (x t)) t) ∧
          Tendsto x atTop (𝓝 (E.restPoint n ρ θ a₁)) ∧
          (∀ t, 0 ≤ t → ‖x t - E.restPoint n ρ θ a₁‖ < b) ∧ (∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧
          ∀ y : ℝ → Fin 3 → ℝ, y 0 = E.restPoint n ρ θ a₁ + e + h e →
            (∀ t, 0 ≤ t → HasDerivAt y (E.field n ρ θ a₁ a₂ (y t)) t) →
            (∀ t, 0 ≤ t → ‖y t - E.restPoint n ρ θ a₁‖ < b) → ∀ t, 0 ≤ t → y t = x t) ∧
      ∀ χ₀ κ₀ : ℝ, |χ₀ - E.chiStar ρ θ a₁| < δ → |κ₀ - 1| < δ →
        ∃! ϕ₀ : ℝ, ∃ e ∈ S, ‖e + h e‖ < η ∧ E.restPoint n ρ θ a₁ + e + h e = ![ϕ₀, χ₀, κ₀] := by
  have hε := acemogluGuerrieri_64_ne_one h64
  obtain ⟨-, -, -, -, hχ, hϕ⟩ := exercise_20_16_4 (n := n) (a₂ := a₂) hv hε hθ hP
  have hϕs := hϕ htvc
  have hα21 : 0 < 1 - E.α₂ := by linarith [hv.α₂_lt_one]
  have hα11 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  set xs := E.restPoint n ρ θ a₁ with hxsdef
  set F := E.field n ρ θ a₁ a₂
  set m := min (E.phiStar n ρ θ a₁) (min (E.chiStar ρ θ a₁) 1)
  have hm : 0 < m := lt_min hϕs (lt_min hχ one_pos)
  have hxm : ∀ i, m ≤ xs i := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b, G, hb, hbm, hGc, hGF, hFb⟩ := acemogluGuerrieri_extend
    (acemogluGuerrieri_field_contDiffAt (n := n) (a₂ := a₂) hv hε hP) (β := m / 2)
    (by positivity)
  set DG := fderiv ℝ G
  have hG : ∀ x, HasFDerivAt G (DG x) x := fun x =>
    (hGc.differentiable one_ne_zero x).hasFDerivAt
  have hDGc : Continuous DG := hGc.continuous_fderiv one_ne_zero
  have hev : G =ᶠ[𝓝 xs] F := by
    filter_upwards [Metric.ball_mem_nhds xs hb] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact hGF x hx.le
  have hDF : HasFDerivAt F (DG xs) xs := (hG xs).congr_of_eventuallyEq hev.symm
  have hxsG : G xs = 0 := by
    rw [hGF xs (by rw [sub_self, norm_zero]; exact hb.le)]
    exact acemogluGuerrieri_field_restPoint hv hε hθ hP
  have hM := acemogluGuerrieri_jacobian hv hε hθ hP hDF
  have h12 : -(E.phiStar n ρ θ a₁ * (1 - E.α₁) * (ρ + θ * (a₁ / (1 - E.α₁))) /
      (θ * E.chiStar ρ θ a₁)) < 0 := by
    rw [neg_lt_zero]; positivity
  have hμ : -((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁)))) < 0 := by
    have := acemogluGuerrieri_64_pos h64
    have e : (1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁))) =
        (1 - E.α₂) * ((1 - E.ε) * (a₂ / (1 - E.α₂) - a₁ / (1 - E.α₁))) := by
      field_simp
    rw [e, neg_lt_zero]
    exact mul_pos hα21 this
  have hhyp : DifferentialEquations.IsHyperbolic
      (LinearMap.toMatrix' (DG xs : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) := by
    rw [hM]; exact acemogluGuerrieri_saddle3_hyperbolic h12 hμ
  have hS2 : finrank ℝ
      (saddleStableSpace (LinearMap.toMatrix' (DG xs : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))) = 2 := by
    rw [stableManifoldLocal_finrank, hM]
    exact acemogluGuerrieri_saddle3_stableEigenCount h12 hμ
  have hjump : (Pi.single 0 1 : Fin 3 → ℝ) ∉
      saddleStableSpace (LinearMap.toMatrix' (DG xs : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) := by
    rw [hM]; exact acemogluGuerrieri_saddle3_jump_not_mem h12 hμ
  obtain ⟨C, hC, hgraph⟩ := acemogluGuerrieri_graph hS2 hjump
  have hC0 : 0 < C := by linarith
  obtain ⟨η, h, hη, h0, hhT, hhlip, hsol⟩ := stableManifoldLocal G DG xs hG hDGc hxsG hhyp
    (r₀ := b / 2) (c₀ := 1 / (2 * C)) (by positivity) (by positivity)
  have hlip' : ∀ v w, ‖h v - h w‖ ≤ ‖v - w‖ / (2 * C) := fun v w =>
    (hhlip v w).trans (le_of_eq (by ring))
  refine ⟨_, _, h, b, η, η / (4 * C), hS2, stableManifoldLocal_disjoint _ hhyp, hhT, h0,
    fun v w => (hlip' v w).trans ?_, hb, hη, by positivity, fun v hv => hFb v hv.le,
    fun e he hsm => ?_,
    fun χ₀ κ₀ h1 h2 => ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (v - w)]
  · obtain ⟨x, hx0, hxd, hxl, hxb, hxu⟩ := hsol e he hsm
    have hxb' : ∀ t, 0 ≤ t → ‖x t - xs‖ < b := fun t ht => (hxb t ht).trans_lt (by linarith)
    have hGx : ∀ t, 0 ≤ t → G (x t) = F (x t) := fun t ht => hGF _ (hxb' t ht).le
    refine ⟨x, hx0, fun t ht => (hGx t ht) ▸ hxd t ht, hxl, hxb', fun t ht i => ?_,
      fun y hy0 hyd hyb => hxu y hy0 (fun t ht => ?_)⟩
    · have h1 := norm_le_pi_norm (x t - xs) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at h1
      have h3 := hxm i
      have h4 := hxb' t ht
      linarith [neg_abs_le (x t i - xs i)]
    · rw [hGF _ (hyb t ht).le]
      exact hyd t ht
  · set q : Fin 3 → ℝ := ![0, χ₀ - E.chiStar ρ θ a₁, κ₀ - 1]
    have hpos : 0 < η / (4 * C) := by positivity
    have hq : ‖q‖ < η / (4 * C) := by
      refine (pi_norm_lt_iff hpos).2 fun i => ?_
      fin_cases i
      · simpa [q] using hpos
      · simpa [q, Real.norm_eq_abs] using h1
      · simpa [q, Real.norm_eq_abs] using h2
    obtain ⟨e, he, hbd, hc1, hc2, huniq⟩ := hgraph h h0 hlip' q
    have hsm : ‖e + h e‖ < η := by
      calc ‖e + h e‖ ≤ 4 * C * ‖q‖ := hbd
        _ < 4 * C * (η / (4 * C)) := by gcongr
        _ = η := by field_simp
    have hq1 : q 1 = χ₀ - E.chiStar ρ θ a₁ := rfl
    have hq2 : q 2 = κ₀ - 1 := rfl
    have hx1 : xs 1 = E.chiStar ρ θ a₁ := rfl
    have hx2 : xs 2 = 1 := rfl
    refine ⟨xs 0 + (e + h e) 0, ⟨e, he, hsm, ?_⟩, fun ϕ' ⟨e', he', _, heq⟩ => ?_⟩
    · funext i
      fin_cases i
      · simp [add_assoc]
      · simp only [Pi.add_apply] at hc1 ⊢
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hq1] at hc1
        rw [hx1]
        linarith
      · simp only [Pi.add_apply] at hc2
        change xs 2 + e 2 + h e 2 = κ₀
        rw [hq2] at hc2
        rw [hx2]
        linarith
    · have e0 := congrFun heq 0
      have e1 := congrFun heq 1
      have e2 := congrFun heq 2
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at e0 e1 e2
      have hc1' : (e' + h e') 1 = q 1 := by
        rw [Pi.add_apply, hq1, ← hx1]; linarith
      have hc2' : (e' + h e') 2 = q 2 := by
        rw [Pi.add_apply, hq2]; rw [hx2] at e2; linarith
      have := huniq e' he' hc1' hc2'
      subst this
      rw [Pi.add_apply]
      linarith

/-- Non-vacuity of `exercise_20_16_5_nonlinear`: its hypotheses hold for the economy
`acemogluGuerrieri_example_valid` (`α₁ = 1/3`, `α₂ = 2/3`, `γ = ε = 1/2`) with `a₁ = a₂ = 1/10`,
`θ = 1`, `ρ = 1/20`, `n = 0` (case (i) of (20.64): `ε < 1`,
`a₁/(1−α₁) = 3/20 < a₂/(1−α₂) = 3/10`). -/
theorem exercise_20_16_5_nonlinear_hypotheses :
    AcemogluGuerrieri.Valid ⟨1 / 3, 2 / 3, 1 / 2, 1 / 2⟩ ∧
      equation_20_64 (1 / 2) (1 / 10) (1 / 10) (1 / 3) (2 / 3) ∧ (0 : ℝ) < 1 ∧
      (0 : ℝ) < 1 / 20 + 1 * (1 / 10 / (1 - 1 / 3)) ∧
      (1 - 1) * ((1 : ℝ) / 10 / (1 - 1 / 3)) < 1 / 20 - 0 :=
  ⟨acemogluGuerrieri_example_valid, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    by norm_num⟩

end AcemogluGuerrieriSaddlePath

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Agricultural productivity and industrialisation: Matsuyama's closed economy

Acemoglu, *Introduction to Modern Economic Growth*, §20.3 (MS pp. 835–841), (20.71)–(20.79),
Proposition 20.12 and Exercise 20.18 (MS p. 847).

* The technology assumptions on `F` and `G` (`MatsuyamaTechnology`): continuously
  differentiable, strictly concave on `[0,1]`, `F(0) = G(0) = 0`, positive derivatives; a
  concrete instance `matsuyama_example_technology` (`F = G = x − x²/4`).
* (20.77), the static household problem: for the printed per-period utility
  `(c^A − γ^A)^η c^M` the choice `c^A = γ^A + ηpc^M` with the budget binding is **the** maximiser
  (`equation_20_77`, both directions); Engel's law (income elasticity of food below one, of
  manufactures above one) (`matsuyama_income_elasticities`). As printed, (20.71) is linear in the
  Cobb–Douglas aggregate, so indirect utility is `C(p)(I − γ^A)^{1+η}`, strictly convex in
  spending (`matsuyama_printed_indirect_utility`, `matsuyama_printed_indirect_convex`).
* The function `φ(n) = G(1−n) − ηG'(1−n)F(n)/F'(n)` (`matsuyamaPhi`) is strictly decreasing
  (`matsuyama_phi_strictAnti`), `φ(0) = G(1)`, `φ(1) < 0` (`matsuyama_phi_zero`,
  `matsuyama_phi_one_neg`); under (20.76) the equation `φ(n) = γ^A/B^A` has a unique root
  `n* ∈ (0,1)` (`matsuyama_phi_eq_unique`, `matsuyamaNstar`, `equation_20_79`).
* (20.75), (20.78): in any equilibrium `B^AG'(1−n) = pXF'(n)` and `φ(n(t)) = γ^A/B^A`
  (`equation_20_75`, `equation_20_78`).
* Proposition 20.12 (`proposition_20_12`): the equilibrium exists and is unique, `n(t) ≡ n*`,
  `X`, `Y^M = c^M` grow at `δF(n*)`, and `n*` and `δF(n*)` are strictly increasing in `B^A`.
* Exercise 20.18: constant food output and its closed form (`exercise_20_18_1`), strictly
  increasing in `B^A` (`exercise_20_18_2`); `p` falls at rate `δF(n*)`, and in units of the
  manufactured good agricultural expenditure and aggregate output both grow at `δF(n*)`
  (`exercise_20_18_3`). In the text's numeraire (the agricultural good) agricultural expenditure
  is constant, so the text's remark that it increases (p. 841) holds only in manufacturing units
  (`matsuyama_agri_expenditure_printed_false`).
-/

namespace Acemoglu.StructuralChange

open Set

section MatsuyamaTechnologySection

/-- Acemoglu, (20.72)–(20.73), MS p. 837: the assumptions on the sectoral production functions
`Y^M = XF(L^M)` and `Y^A = B^AG(L^A)`: `F` and `G` are continuously differentiable and strictly
concave (on the relevant range `[0,1]` of labour inputs), `F(0) = G(0) = 0`, `F' > 0`,
`G' > 0`. -/
structure MatsuyamaTechnology (F G : ℝ → ℝ) : Prop where
  F_contDiff : ContDiff ℝ 1 F
  G_contDiff : ContDiff ℝ 1 G
  F_concave : StrictConcaveOn ℝ (Icc 0 1) F
  G_concave : StrictConcaveOn ℝ (Icc 0 1) G
  F_zero : F 0 = 0
  G_zero : G 0 = 0
  F_deriv_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv F x
  G_deriv_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv G x

variable {F G : ℝ → ℝ}

theorem matsuyama_F_differentiable (hT : MatsuyamaTechnology F G) : Differentiable ℝ F :=
  hT.F_contDiff.differentiable one_ne_zero

theorem matsuyama_G_differentiable (hT : MatsuyamaTechnology F G) : Differentiable ℝ G :=
  hT.G_contDiff.differentiable one_ne_zero

theorem matsuyama_F_deriv_anti (hT : MatsuyamaTechnology F G) :
    StrictAntiOn (deriv F) (Icc 0 1) :=
  hT.F_concave.strictAntiOn_deriv fun x _ => (matsuyama_F_differentiable hT) x

theorem matsuyama_G_deriv_anti (hT : MatsuyamaTechnology F G) :
    StrictAntiOn (deriv G) (Icc 0 1) :=
  hT.G_concave.strictAntiOn_deriv fun x _ => (matsuyama_G_differentiable hT) x

theorem matsuyama_F_strictMono (hT : MatsuyamaTechnology F G) : StrictMonoOn F (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (matsuyama_F_differentiable hT).continuous.continuousOn
    fun x hx => hT.F_deriv_pos x (interior_subset hx)

theorem matsuyama_G_strictMono (hT : MatsuyamaTechnology F G) : StrictMonoOn G (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (matsuyama_G_differentiable hT).continuous.continuousOn
    fun x hx => hT.G_deriv_pos x (interior_subset hx)

theorem matsuyama_F_pos (hT : MatsuyamaTechnology F G) {x : ℝ} (hx : x ∈ Ioc 0 1) : 0 < F x := by
  have h := matsuyama_F_strictMono hT ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rwa [hT.F_zero] at h

theorem matsuyama_F_nonneg (hT : MatsuyamaTechnology F G) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ F x := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, hT.F_zero]
  · exact (matsuyama_F_pos hT ⟨h, hx.2⟩).le

theorem matsuyama_G_pos (hT : MatsuyamaTechnology F G) {x : ℝ} (hx : x ∈ Ioc 0 1) : 0 < G x := by
  have h := matsuyama_G_strictMono hT ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rwa [hT.G_zero] at h

theorem matsuyama_one_sub_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The concrete technology `F(x) = G(x) = x − x²/4` has derivative `1 − x/2`. -/
theorem matsuyama_example_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => y - y ^ 2 / 4) (1 - x / 2) x := by
  have h := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 4)
  convert h using 1
  push_cast
  ring

theorem matsuyama_example_deriv :
    deriv (fun y : ℝ => y - y ^ 2 / 4) = fun x => 1 - x / 2 :=
  funext fun x => (matsuyama_example_hasDerivAt x).deriv

/-- Non-vacuity: `F(x) = G(x) = x − x²/4` satisfies `MatsuyamaTechnology`. -/
theorem matsuyama_example_technology :
    MatsuyamaTechnology (fun y : ℝ => y - y ^ 2 / 4) (fun y : ℝ => y - y ^ 2 / 4) := by
  have hc : ContDiff ℝ 1 (fun y : ℝ => y - y ^ 2 / 4) := by fun_prop
  have hconc : StrictConcaveOn ℝ (Icc 0 1) (fun y : ℝ => y - y ^ 2 / 4) := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1)
      (hc.continuous.continuousOn) ?_
    rw [matsuyama_example_deriv]
    intro a _ b _ hab
    simp only
    linarith
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (fun y : ℝ => y - y ^ 2 / 4) x := by
    intro x hx
    rw [matsuyama_example_deriv]
    linarith [hx.2]
  exact ⟨hc, hc, hconc, hconc, by norm_num, by norm_num, hpos, hpos⟩

end MatsuyamaTechnologySection

section MatsuyamaHousehold

/-- Acemoglu, (20.71), MS p. 837 (per-period part): the household's choice at one date. Given
the relative price `p` of the manufactured good and income `I` (in units of the agricultural
good), `(a, m) = (c^A, c^M)` is feasible, `a > γ^A`, `m > 0`, `a + pm ≤ I`, and maximises the
printed per-period utility `(c^A − γ^A)^η c^M` over the feasible set. -/
def MatsuyamaHouseholdChoice (η γA p I a m : ℝ) : Prop :=
  γA < a ∧ 0 < m ∧ a + p * m ≤ I ∧
    ∀ a' m', γA < a' → 0 < m' → a' + p * m' ≤ I → (a' - γA) ^ η * m' ≤ (a - γA) ^ η * m

/-- The log of the printed utility: `x^η y = exp(η log x + log y)` for `x, y > 0`. -/
theorem matsuyama_utility_exp {η x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ η * y = Real.exp (η * Real.log x + Real.log y) := by
  rw [Real.rpow_def_of_pos hx, Real.exp_add, Real.exp_log hy, mul_comm (Real.log x)]

/-- The Cobb–Douglas log inequality behind (20.77): with spending `s > 0` above subsistence and
`x + py ≤ s`, `η log x + log y` is at most its value at `x* = ηs/(1+η)`, `y* = s/((1+η)p)`,
strictly so unless `(x, y) = (x*, y*)`. -/
theorem matsuyama_log_le {η p s x y : ℝ} (hη : 0 < η) (hp : 0 < p) (hs : 0 < s) (hx : 0 < x)
    (hy : 0 < y) (hb : x + p * y ≤ s) :
    η * Real.log x + Real.log y ≤
        η * Real.log (η * s / (1 + η)) + Real.log (s / ((1 + η) * p)) ∧
      ((x ≠ η * s / (1 + η) ∨ y ≠ s / ((1 + η) * p)) →
        η * Real.log x + Real.log y <
          η * Real.log (η * s / (1 + η)) + Real.log (s / ((1 + η) * p))) := by
  set x0 := η * s / (1 + η) with hx0d
  set y0 := s / ((1 + η) * p) with hy0d
  have hx0 : 0 < x0 := by positivity
  have hy0 : 0 < y0 := by positivity
  have k1 : Real.log x - Real.log x0 ≤ x / x0 - 1 := by
    rw [← Real.log_div hx.ne' hx0.ne']; exact Real.log_le_sub_one_of_pos (div_pos hx hx0)
  have k2 : Real.log y - Real.log y0 ≤ y / y0 - 1 := by
    rw [← Real.log_div hy.ne' hy0.ne']; exact Real.log_le_sub_one_of_pos (div_pos hy hy0)
  have key : η * (x / x0 - 1) + (y / y0 - 1) ≤ 0 := by
    have e : η * (x / x0 - 1) + (y / y0 - 1) = (1 + η) * ((x + p * y) - s) / s := by
      rw [hx0d, hy0d]; field_simp; ring
    rw [e]
    apply div_nonpos_of_nonpos_of_nonneg _ hs.le
    nlinarith
  have k1' := mul_le_mul_of_nonneg_left k1 hη.le
  refine ⟨by nlinarith, fun hne => ?_⟩
  rcases hne with hne | hne
  · have k1s : Real.log x - Real.log x0 < x / x0 - 1 := by
      rw [← Real.log_div hx.ne' hx0.ne']
      refine Real.log_lt_sub_one_of_pos (div_pos hx hx0) fun h => hne ?_
      rwa [div_eq_one_iff_eq hx0.ne'] at h
    have := mul_lt_mul_of_pos_left k1s hη
    nlinarith
  · have k2s : Real.log y - Real.log y0 < y / y0 - 1 := by
      rw [← Real.log_div hy.ne' hy0.ne']
      refine Real.log_lt_sub_one_of_pos (div_pos hy hy0) fun h => hne ?_
      rwa [div_eq_one_iff_eq hy0.ne'] at h
    nlinarith

/-- Acemoglu, (20.77), MS p. 839: **the intratemporal condition**. With `η > 0`, `p > 0` and
income above subsistence, `I > γ^A`, the bundle `(c^A, c^M)` maximises the printed per-period
utility `(c^A − γ^A)^η c^M` on the budget set if and only if `c^A = γ^A + ηpc^M` and the budget
binds, `c^A + pc^M = I`. (The maximiser is unique; any increasing transform of the utility,
e.g. `η log(c^A − γ^A) + log c^M`, has the same maximiser.) -/
theorem equation_20_77 {η γA p I a m : ℝ} (hη : 0 < η) (hp : 0 < p) (hI : γA < I) :
    MatsuyamaHouseholdChoice η γA p I a m ↔ a = γA + η * p * m ∧ a + p * m = I := by
  set s := I - γA with hsd
  have hs : 0 < s := by rw [hsd]; linarith
  set x0 := η * s / (1 + η) with hx0d
  set y0 := s / ((1 + η) * p) with hy0d
  have hx0 : 0 < x0 := by positivity
  have hy0 : 0 < y0 := by positivity
  have hb0 : x0 + p * y0 = s := by rw [hx0d, hy0d]; field_simp; ring
  -- every feasible bundle is weakly worse than `(γ^A + x0, y0)`, strictly unless equal
  have hbest : ∀ a' m', γA < a' → 0 < m' → a' + p * m' ≤ I →
      (a' - γA) ^ η * m' ≤ x0 ^ η * y0 ∧
        ((a' - γA ≠ x0 ∨ m' ≠ y0) → (a' - γA) ^ η * m' < x0 ^ η * y0) := by
    intro a' m' ha' hm' hb'
    have hx' : 0 < a' - γA := by linarith
    obtain ⟨h1, h2⟩ := matsuyama_log_le hη hp hs hx' hm' (by rw [hsd]; linarith)
    rw [matsuyama_utility_exp hx' hm', matsuyama_utility_exp hx0 hy0]
    exact ⟨Real.exp_le_exp.mpr h1, fun h => Real.exp_lt_exp.mpr (h2 h)⟩
  constructor
  · rintro ⟨ha, hm, hb, hmax⟩
    have hge := hmax (γA + x0) y0 (by linarith) hy0 (by linarith)
    simp only [add_sub_cancel_left] at hge
    have heq : a - γA = x0 ∧ m = y0 := by
      by_contra hne
      rw [not_and_or] at hne
      have := (hbest a m ha hm hb).2 hne
      linarith
    obtain ⟨h1, h2⟩ := heq
    refine ⟨?_, ?_⟩
    · have : x0 = η * p * y0 := by rw [hx0d, hy0d]; field_simp
      rw [h2]; linarith
    · rw [h2]; linarith
  · rintro ⟨hfoc, hbud⟩
    have hm : 0 < m := by
      by_contra h
      push Not at h
      have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hη hp).le h
      have h2 := mul_nonpos_of_nonneg_of_nonpos hp.le h
      linarith
    have hm0 : m = y0 := by
      rw [hy0d, eq_div_iff (by positivity)]
      have : s = (1 + η) * p * m := by rw [hsd]; linarith
      rw [this]; ring
    have ha0 : a - γA = x0 := by
      rw [hfoc, hm0, hx0d, hy0d]; field_simp; ring
    refine ⟨by nlinarith [mul_pos (mul_pos hη hp) hm], hm, hbud.le, fun a' m' ha' hm' hb' => ?_⟩
    rw [ha0, hm0]
    exact (hbest a' m' ha' hm' hb').1

/-- Acemoglu, (20.71), MS p. 837, as printed: the per-period utility is the Cobb–Douglas
aggregate `(c^A − γ^A)^η c^M` itself (no logarithm). At the optimal choice its value is
`C(p)(I − γ^A)^{1+η}` with `C(p) = (η/(1+η))^η/((1+η)p)`: indirect utility is a power `1 + η > 1`
of spending above subsistence (`matsuyama_printed_indirect_convex`). This is harmless in the
static closed economy of §20.3 but makes an intertemporal problem (Exercise 20.19) convex in
spending; there the log form `η log(c^A − γ^A) + log c^M` is used. -/
theorem matsuyama_printed_indirect_utility {η γA p I a m : ℝ} (hη : 0 < η) (hp : 0 < p)
    (hI : γA < I) (h : MatsuyamaHouseholdChoice η γA p I a m) :
    (a - γA) ^ η * m = (η / (1 + η)) ^ η / ((1 + η) * p) * (I - γA) ^ (1 + η) := by
  obtain ⟨hfoc, hbud⟩ := (equation_20_77 hη hp hI).mp h
  have hs : 0 < I - γA := by linarith
  have hm : m = (I - γA) / ((1 + η) * p) := by
    rw [eq_div_iff (by positivity)]; linarith
  have ha : a - γA = η / (1 + η) * (I - γA) := by
    rw [hfoc, hm]; field_simp; ring
  rw [ha, hm, Real.mul_rpow (by positivity) hs.le, add_comm 1 η, Real.rpow_add_one hs.ne']
  field_simp

/-- The printed indirect utility is strictly convex in spending above subsistence:
`s ↦ s^{1+η}` on `[0, ∞)` (for `η > 0`; `C(p) > 0` is a constant factor). -/
theorem matsuyama_printed_indirect_convex {η : ℝ} (hη : 0 < η) :
    StrictConvexOn ℝ (Ici 0) fun s : ℝ => s ^ (1 + η) :=
  strictConvexOn_rpow (by linarith)

/-- Acemoglu, MS p. 839: **Engel's law in the Matsuyama demand system**. With `γ^A > 0`, `η > 0`,
`p > 0` and income `I > γ^A`, the demands of (20.77) are `c^A = γ^A + η(I − γ^A)/(1+η)` and
`c^M = (I − γ^A)/((1+η)p)`; the income elasticity of food demand, `(dc^A/dI)(I/c^A)`, is below one
and that of manufactures, `(dc^M/dI)(I/c^M)`, is above one. -/
theorem matsuyama_income_elasticities {η γA p I : ℝ} (hη : 0 < η) (hp : 0 < p) (hγ : 0 < γA)
    (hI : γA < I) :
    η / (1 + η) * I / (γA + η * (I - γA) / (1 + η)) < 1 ∧
      1 < 1 / ((1 + η) * p) * I / ((I - γA) / ((1 + η) * p)) := by
  have hs : 0 < I - γA := by linarith
  constructor
  · rw [div_lt_one (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : (γA + η * (I - γA) / (1 + η)) * (1 + η) = γA + η * I := by field_simp; ring
    rw [this]; linarith
  · rw [one_lt_div (by positivity)]
    rw [div_lt_iff₀ (by positivity)]
    field_simp
    linarith

end MatsuyamaHousehold

section MatsuyamaPhiSection

variable {F G : ℝ → ℝ}

/-- Acemoglu, (20.78), MS p. 839: the "excess demand" function
`φ(n) = G(1−n) − ηG'(1−n)F(n)/F'(n)`. -/
noncomputable def matsuyamaPhi (F G : ℝ → ℝ) (η n : ℝ) : ℝ :=
  G (1 - n) - η * deriv G (1 - n) * F n / deriv F n

theorem matsuyama_phi_rewrite (F G : ℝ → ℝ) (η n : ℝ) :
    matsuyamaPhi F G η n = G (1 - n) - η * (deriv G (1 - n) * (F n / deriv F n)) := by
  unfold matsuyamaPhi; ring

/-- `F/F'` is strictly increasing on `[0,1]`. -/
theorem matsuyama_F_div_deriv_strictMono (hT : MatsuyamaTechnology F G) :
    StrictMonoOn (fun n => F n / deriv F n) (Icc 0 1) := by
  intro a ha b hb hab
  have hFa := matsuyama_F_nonneg hT ha
  have hFb := matsuyama_F_pos hT ⟨lt_of_le_of_lt ha.1 hab, hb.2⟩
  have hFab := matsuyama_F_strictMono hT ha hb hab
  have hda := hT.F_deriv_pos a ha
  have hdb := hT.F_deriv_pos b hb
  have hdab := matsuyama_F_deriv_anti hT ha hb hab
  simp only
  rw [div_lt_div_iff₀ hda hdb]
  calc F a * deriv F b ≤ F b * deriv F b := by nlinarith
    _ < F b * deriv F a := by nlinarith

/-- Acemoglu, MS p. 840: **`φ` is strictly decreasing** on `[0,1]` (for `η > 0`): `G(1−n)` falls,
while `G'(1−n)` (by strict concavity of `G`) and `F(n)/F'(n)` rise. -/
theorem matsuyama_phi_strictAnti (hT : MatsuyamaTechnology F G) {η : ℝ} (hη : 0 < η) :
    StrictAntiOn (matsuyamaPhi F G η) (Icc 0 1) := by
  intro a ha b hb hab
  rw [matsuyama_phi_rewrite, matsuyama_phi_rewrite]
  have h1 : G (1 - b) < G (1 - a) :=
    matsuyama_G_strictMono hT (matsuyama_one_sub_mem hb) (matsuyama_one_sub_mem ha)
      (by linarith)
  have h2 : deriv G (1 - a) < deriv G (1 - b) :=
    matsuyama_G_deriv_anti hT (matsuyama_one_sub_mem hb) (matsuyama_one_sub_mem ha)
      (by linarith)
  have h3 := matsuyama_F_div_deriv_strictMono hT ha hb hab
  simp only at h3
  have h4 : deriv G (1 - a) * (F a / deriv F a) ≤ deriv G (1 - b) * (F b / deriv F b) :=
    mul_le_mul h2.le h3.le (div_nonneg (matsuyama_F_nonneg hT ha) (hT.F_deriv_pos a ha).le)
      (hT.G_deriv_pos _ (matsuyama_one_sub_mem hb)).le
  have := mul_le_mul_of_nonneg_left h4 hη.le
  linarith

/-- Acemoglu, MS p. 840: `φ(0) = G(1)` (since `F(0) = 0`). -/
theorem matsuyama_phi_zero (hT : MatsuyamaTechnology F G) (η : ℝ) :
    matsuyamaPhi F G η 0 = G 1 := by
  simp [matsuyamaPhi, hT.F_zero]

/-- Acemoglu, MS p. 840: `φ(1) < 0` (for `η > 0`, since `G(0) = 0` and `G'(0), F(1), F'(1) > 0`). -/
theorem matsuyama_phi_one_neg (hT : MatsuyamaTechnology F G) {η : ℝ} (hη : 0 < η) :
    matsuyamaPhi F G η 1 < 0 := by
  have hG0 := hT.G_deriv_pos 0 ⟨le_rfl, zero_le_one⟩
  have hF1 := matsuyama_F_pos hT ⟨zero_lt_one, le_rfl⟩
  have hd1 := hT.F_deriv_pos 1 ⟨zero_le_one, le_rfl⟩
  simp only [matsuyamaPhi, sub_self, hT.G_zero, zero_sub, neg_lt_zero]
  positivity

theorem matsuyama_phi_continuousOn (hT : MatsuyamaTechnology F G) (η : ℝ) :
    ContinuousOn (matsuyamaPhi F G η) (Icc 0 1) := by
  have hF := (matsuyama_F_differentiable hT).continuous
  have hG := (matsuyama_G_differentiable hT).continuous
  have hF' := hT.F_contDiff.continuous_deriv le_rfl
  have hG' := hT.G_contDiff.continuous_deriv le_rfl
  have h1 : Continuous fun n : ℝ => 1 - n := continuous_const.sub continuous_id
  refine ContinuousOn.sub (hG.comp h1).continuousOn ?_
  refine ContinuousOn.div ?_ hF'.continuousOn fun x hx => (hT.F_deriv_pos x hx).ne'
  exact ((continuous_const.mul (hG'.comp h1)).mul hF).continuousOn

/-- Acemoglu, (20.76)–(20.78), MS pp. 839–840: for `0 < y < G(1)` the equation `φ(n) = y` has a
unique solution in `(0,1)` (intermediate value theorem and strict monotonicity). -/
theorem matsuyama_phi_eq_unique (hT : MatsuyamaTechnology F G) {η y : ℝ} (hη : 0 < η)
    (hy0 : 0 < y) (hy1 : y < G 1) : ∃! n, n ∈ Ioo (0 : ℝ) 1 ∧ matsuyamaPhi F G η n = y := by
  have hivt := intermediate_value_Icc' zero_le_one (matsuyama_phi_continuousOn hT η)
  have hy : y ∈ Icc (matsuyamaPhi F G η 1) (matsuyamaPhi F G η 0) := by
    rw [matsuyama_phi_zero hT]
    exact ⟨by linarith [matsuyama_phi_one_neg hT hη], hy1.le⟩
  obtain ⟨n, hn, hφ⟩ := hivt hy
  have hn0 : n ≠ 0 := by
    rintro rfl; rw [matsuyama_phi_zero hT] at hφ; linarith
  have hn1 : n ≠ 1 := by
    rintro rfl; linarith [matsuyama_phi_one_neg hT hη]
  refine ⟨n, ⟨⟨lt_of_le_of_ne hn.1 (Ne.symm hn0), lt_of_le_of_ne hn.2 hn1⟩, hφ⟩, ?_⟩
  rintro m ⟨hm, hφm⟩
  exact (matsuyama_phi_strictAnti hT hη).injOn (Ioo_subset_Icc_self hm) hn (hφm.trans hφ.symm)

open Classical in
/-- Acemoglu, (20.79), MS p. 840: `n* = φ⁻¹(γ^A/B^A)`, the unique root in `(0,1)` (defined as
`0` when no root exists). -/
noncomputable def matsuyamaNstar (F G : ℝ → ℝ) (η γA BA : ℝ) : ℝ :=
  if h : ∃ n, n ∈ Ioo (0 : ℝ) 1 ∧ matsuyamaPhi F G η n = γA / BA then h.choose else 0

theorem matsuyama_ratio_bounds (hT : MatsuyamaTechnology F G) {γA BA : ℝ} (hγ : 0 < γA)
    (h2076 : γA < BA * G 1) : 0 < BA ∧ 0 < γA / BA ∧ γA / BA < G 1 := by
  have hG1 := matsuyama_G_pos hT ⟨zero_lt_one, le_rfl⟩
  have hB : 0 < BA := by
    by_contra h; push Not at h; nlinarith
  exact ⟨hB, div_pos hγ hB, by rw [div_lt_iff₀ hB]; linarith⟩

/-- Acemoglu, (20.79), MS p. 840: under (20.76), `n* ∈ (0,1)` and `φ(n*) = γ^A/B^A`. -/
theorem matsuyama_nstar_spec (hT : MatsuyamaTechnology F G) {η γA BA : ℝ} (hη : 0 < η)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1) :
    matsuyamaNstar F G η γA BA ∈ Ioo (0 : ℝ) 1 ∧
      matsuyamaPhi F G η (matsuyamaNstar F G η γA BA) = γA / BA := by
  obtain ⟨_, hy0, hy1⟩ := matsuyama_ratio_bounds hT hγ h2076
  have hex : ∃ n, n ∈ Ioo (0 : ℝ) 1 ∧ matsuyamaPhi F G η n = γA / BA :=
    (matsuyama_phi_eq_unique hT hη hy0 hy1).exists
  unfold matsuyamaNstar
  split_ifs
  exact hex.choose_spec

/-- Acemoglu, (20.79), MS p. 840: under (20.76) every `n ∈ (0,1)` with `φ(n) = γ^A/B^A` is `n*`. -/
theorem matsuyama_nstar_unique (hT : MatsuyamaTechnology F G) {η γA BA n : ℝ} (hη : 0 < η)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1) (hn : n ∈ Ioo (0 : ℝ) 1)
    (hφ : matsuyamaPhi F G η n = γA / BA) : n = matsuyamaNstar F G η γA BA := by
  have hs := matsuyama_nstar_spec hT hη hγ h2076
  exact (matsuyama_phi_strictAnti hT hη).injOn (Ioo_subset_Icc_self hn)
    (Ioo_subset_Icc_self hs.1) (hφ.trans hs.2.symm)

/-- Acemoglu, (20.79), MS p. 840: **`n* = φ⁻¹(γ^A/B^A)`** is the unique `n ∈ (0,1)` solving
(20.78), under (20.76) `B^AG(1) > γ^A > 0`. -/
theorem equation_20_79 (hT : MatsuyamaTechnology F G) {η γA BA : ℝ} (hη : 0 < η)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1) :
    matsuyamaNstar F G η γA BA ∈ Ioo (0 : ℝ) 1 ∧
      matsuyamaPhi F G η (matsuyamaNstar F G η γA BA) = γA / BA ∧
      ∀ n ∈ Ioo (0 : ℝ) 1, matsuyamaPhi F G η n = γA / BA → n = matsuyamaNstar F G η γA BA :=
  ⟨(matsuyama_nstar_spec hT hη hγ h2076).1, (matsuyama_nstar_spec hT hη hγ h2076).2,
    fun _ hn hφ => matsuyama_nstar_unique hT hη hγ h2076 hn hφ⟩

/-- Acemoglu, MS p. 840: **`n*` is strictly increasing in agricultural productivity `B^A`** (on
the set of `B^A` satisfying (20.76)). -/
theorem matsuyama_nstar_strictMono (hT : MatsuyamaTechnology F G) {η γA : ℝ} (hη : 0 < η)
    (hγ : 0 < γA) :
    StrictMonoOn (fun B => matsuyamaNstar F G η γA B) {B | γA < B * G 1} := by
  intro B1 hB1 B2 hB2 hlt
  simp only [mem_ofPred_eq] at hB1 hB2 ⊢
  obtain ⟨hn1, hφ1⟩ := matsuyama_nstar_spec hT hη hγ hB1
  obtain ⟨hn2, hφ2⟩ := matsuyama_nstar_spec hT hη hγ hB2
  obtain ⟨hpos1, _, _⟩ := matsuyama_ratio_bounds hT hγ hB1
  by_contra hle
  push Not at hle
  have hanti := (matsuyama_phi_strictAnti hT hη).antitoneOn (Ioo_subset_Icc_self hn2)
    (Ioo_subset_Icc_self hn1) hle
  rw [hφ1, hφ2] at hanti
  have : γA / B2 < γA / B1 := div_lt_div_of_pos_left hγ hpos1 hlt
  linarith

end MatsuyamaPhiSection

section MatsuyamaEquilibriumSection

variable {F G : ℝ → ℝ}

/-- Acemoglu, MS pp. 837–839: **an (interior) equilibrium** of Matsuyama's closed economy,
population `1`, agricultural good the numeraire. On `[0, ∞)`: learning by doing (20.74),
`Ẋ = δY^M = δXF(n)`, from `X(0) = X₀`; an interior labour allocation `n ∈ (0,1)`; positive price
`p` of the manufactured good; competitive labour demand in both sectors (the wage equals the value
of the marginal product); the household maximises its per-period utility given income
`w + π = B^AG(1−n) + pXF(n)` (the economy's value of output: wages plus profits); goods markets
clear. -/
structure MatsuyamaEquilibrium (F G : ℝ → ℝ) (η γA BA δ X0 : ℝ) (X n p w cA cM : ℝ → ℝ) :
    Prop where
  init : X 0 = X0
  learning : ∀ t, 0 ≤ t → HasDerivAt X (δ * (X t * F (n t))) t
  interior : ∀ t, 0 ≤ t → n t ∈ Ioo (0 : ℝ) 1
  price_pos : ∀ t, 0 ≤ t → 0 < p t
  wageA : ∀ t, 0 ≤ t → w t = BA * deriv G (1 - n t)
  wageM : ∀ t, 0 ≤ t → w t = p t * X t * deriv F (n t)
  household : ∀ t, 0 ≤ t →
    MatsuyamaHouseholdChoice η γA (p t) (BA * G (1 - n t) + p t * (X t * F (n t))) (cA t) (cM t)
  clearA : ∀ t, 0 ≤ t → cA t = BA * G (1 - n t)
  clearM : ∀ t, 0 ≤ t → cM t = X t * F (n t)

variable {η γA BA δ X0 : ℝ} {X n p w cA cM : ℝ → ℝ}

/-- Acemoglu, (20.75), MS p. 839: labour-market clearing `B^AG'(1−n) = pXF'(n)`. -/
theorem equation_20_75 (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) {t : ℝ}
    (ht : 0 ≤ t) : BA * deriv G (1 - n t) = p t * X t * deriv F (n t) :=
  (hE.wageA t ht).symm.trans (hE.wageM t ht)

/-- In an equilibrium the household's FOC (20.77) holds at every date. -/
theorem matsuyama_eqm_foc (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM)
    (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) : cA t = γA + η * p t * cM t := by
  obtain ⟨ha, hm, hb, _⟩ := hE.household t ht
  have hp := hE.price_pos t ht
  exact ((equation_20_77 hη hp (by nlinarith)).mp (hE.household t ht)).1

/-- Acemoglu, (20.78), MS p. 839: in any equilibrium `φ(n(t)) = γ^A/B^A` at every date
(`B^A > 0`). -/
theorem equation_20_78 (hT : MatsuyamaTechnology F G)
    (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) (hη : 0 < η) (hB : 0 < BA)
    {t : ℝ} (ht : 0 ≤ t) : matsuyamaPhi F G η (n t) = γA / BA := by
  have hfoc := matsuyama_eqm_foc hE hη ht
  rw [hE.clearA t ht, hE.clearM t ht] at hfoc
  have hw := equation_20_75 hE ht
  have hd := hT.F_deriv_pos (n t) (Ioo_subset_Icc_self (hE.interior t ht))
  have hpX : p t * X t = BA * deriv G (1 - n t) / deriv F (n t) := by
    rw [eq_div_iff hd.ne']; exact hw.symm
  have hfoc' : BA * G (1 - n t) = γA + η * (p t * X t) * F (n t) := by rw [hfoc]; ring
  rw [hpX] at hfoc'
  unfold matsuyamaPhi
  rw [eq_div_iff hB.ne']
  have : η * (BA * deriv G (1 - n t) / deriv F (n t)) * F (n t) =
      η * deriv G (1 - n t) * F (n t) / deriv F (n t) * BA := by
    field_simp
  rw [this] at hfoc'
  linarith

/-- The growth rate `δF(n*)` of manufacturing. -/
noncomputable def matsuyamaGrowth (F G : ℝ → ℝ) (η γA BA δ : ℝ) : ℝ :=
  δ * F (matsuyamaNstar F G η γA BA)

/-- The equilibrium price at date `0`, `p(0) = B^AG'(1−n*)/(X₀F'(n*))`. -/
noncomputable def matsuyamaPrice0 (F G : ℝ → ℝ) (η γA BA X0 : ℝ) : ℝ :=
  BA * deriv G (1 - matsuyamaNstar F G η γA BA) / (X0 * deriv F (matsuyamaNstar F G η γA BA))

/-- Acemoglu, MS pp. 839–840: **every equilibrium path**. Under (20.76), `n(t) ≡ n*`,
`X(t) = X₀e^{δF(n*)t}`, manufacturing output and consumption `c^M = Y^M = X₀F(n*)e^{δF(n*)t}`,
agricultural consumption and output constant at `B^AG(1−n*)`, and the price of manufactures falls
at rate `δF(n*)`: `p(t) = p(0)e^{−δF(n*)t}`. -/
theorem matsuyama_equilibrium_path (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA)
    (h2076 : γA < BA * G 1) (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM)
    {t : ℝ} (ht : 0 ≤ t) :
    n t = matsuyamaNstar F G η γA BA ∧
      X t = X0 * Real.exp (matsuyamaGrowth F G η γA BA δ * t) ∧
      cM t = X0 * F (matsuyamaNstar F G η γA BA) *
        Real.exp (matsuyamaGrowth F G η γA BA δ * t) ∧
      cA t = BA * G (1 - matsuyamaNstar F G η γA BA) ∧
      p t = matsuyamaPrice0 F G η γA BA X0 * Real.exp (-(matsuyamaGrowth F G η γA BA δ * t)) := by
  obtain ⟨hB, _, _⟩ := matsuyama_ratio_bounds hT hγ h2076
  have hn : ∀ s, 0 ≤ s → n s = matsuyamaNstar F G η γA BA := fun s hs =>
    matsuyama_nstar_unique hT hη hγ h2076 (hE.interior s hs) (equation_20_78 hT hE hη hB hs)
  set ns := matsuyamaNstar F G η γA BA
  set g := matsuyamaGrowth F G η γA BA δ with hgd
  have hX : ∀ s, 0 ≤ s → X s = X0 * Real.exp (g * s) := by
    intro s hs
    have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => g)
      continuous_const (y := X) (fun u hu => by
        have := hE.learning u hu
        rw [hn u hu] at this
        convert this using 1
        rw [hgd, matsuyamaGrowth]; ring) hs
    rw [h, hE.init, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm s]
  refine ⟨hn t ht, hX t ht, ?_, ?_, ?_⟩
  · rw [hE.clearM t ht, hX t ht, hn t ht]; ring
  · rw [hE.clearA t ht, hn t ht]
  · have hw := equation_20_75 hE ht
    rw [hn t ht, hX t ht] at hw
    have hd := hT.F_deriv_pos ns (Ioo_subset_Icc_self (hn t ht ▸ hE.interior t ht))
    have hX0 : X0 ≠ 0 := by
      intro h0
      rw [h0] at hw
      have := hT.G_deriv_pos (1 - ns)
        (matsuyama_one_sub_mem (Ioo_subset_Icc_self (hn t ht ▸ hE.interior t ht)))
      simp only [zero_mul, mul_zero] at hw
      have := mul_pos hB this
      linarith
    change p t = BA * deriv G (1 - ns) / (X0 * deriv F ns) * Real.exp (-(g * t))
    rw [hw, Real.exp_neg]
    field_simp

/-- Acemoglu, MS pp. 839–840: **the equilibrium exists** (`n ≡ n*`, `X = X₀e^{δF(n*)t}`, wage
`B^AG'(1−n*)`, `p = B^AG'(1−n*)/(XF'(n*))`, consumptions equal outputs). -/
theorem matsuyama_equilibrium_exists (hT : MatsuyamaTechnology F G) (hη : 0 < η)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1) (hX0 : 0 < X0) :
    ∃ X n p w cA cM : ℝ → ℝ, MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM := by
  obtain ⟨hB, _, _⟩ := matsuyama_ratio_bounds hT hγ h2076
  obtain ⟨hns, hφ⟩ := matsuyama_nstar_spec hT hη hγ h2076
  set ns := matsuyamaNstar F G η γA BA
  set g := δ * F ns with hgd
  have hd := hT.F_deriv_pos ns (Ioo_subset_Icc_self hns)
  have hdG := hT.G_deriv_pos (1 - ns) (matsuyama_one_sub_mem (Ioo_subset_Icc_self hns))
  have hF := matsuyama_F_pos hT ⟨hns.1, hns.2.le⟩
  set X : ℝ → ℝ := fun t => X0 * Real.exp (g * t) with hXd
  have hXpos : ∀ t, 0 < X t := fun t => by positivity
  set p : ℝ → ℝ := fun t => BA * deriv G (1 - ns) / (X t * deriv F ns) with hpd
  have hp : ∀ t, 0 < p t := fun t => by
    have := hXpos t; simp only [hpd]; positivity
  have hpX : ∀ t, p t * (X t * F ns) = BA * deriv G (1 - ns) * F ns / deriv F ns := by
    intro t; have := (hXpos t).ne'; simp only [hpd]; field_simp
  refine ⟨X, fun _ => ns, p, fun _ => BA * deriv G (1 - ns), fun _ => BA * G (1 - ns),
    fun t => X t * F ns, ?_⟩
  refine ⟨by simp [hXd], fun t _ => ?_, fun t _ => hns, fun t _ => hp t, fun t _ => rfl,
    fun t _ => ?_, fun t _ => ?_, fun t _ => rfl, fun t _ => rfl⟩
  · have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul X0
    convert h using 1
    simp only [hXd, hgd]; ring
  · simp only [hpd]; have := (hXpos t).ne'; field_simp
  · have hfoc : BA * G (1 - ns) = γA + η * p t * (X t * F ns) := by
      rw [mul_assoc η, hpX t]
      unfold matsuyamaPhi at hφ
      rw [eq_div_iff hB.ne'] at hφ
      have : η * (BA * deriv G (1 - ns) * F ns / deriv F ns) =
          η * deriv G (1 - ns) * F ns / deriv F ns * BA := by field_simp
      rw [this]; linarith
    have hpm : 0 < p t * (X t * F ns) := by have := hXpos t; have := hp t; positivity
    refine (equation_20_77 hη (hp t) ?_).mpr ⟨hfoc, rfl⟩
    nlinarith

/-- Acemoglu, Proposition 20.12, MS p. 841: **agricultural productivity and
industrialisation**. Under (20.76) (`B^AG(1) > γ^A > 0`), `η, δ, X₀ > 0`: an equilibrium exists;
in every equilibrium the manufacturing employment share is constant at `n* = φ⁻¹(γ^A/B^A)` and
manufacturing output and consumption grow at the constant rate `δF(n*)`; and both `n*` and
`δF(n*)` are strictly increasing in agricultural productivity `B^A`. -/
theorem proposition_20_12 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hδ : 0 < δ)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1) (hX0 : 0 < X0) :
    (∃ X n p w cA cM : ℝ → ℝ, MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) ∧
    (∀ X n p w cA cM : ℝ → ℝ, MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM →
      ∀ t, 0 ≤ t → n t = matsuyamaNstar F G η γA BA ∧
        cM t = X0 * F (matsuyamaNstar F G η γA BA) *
          Real.exp (matsuyamaGrowth F G η γA BA δ * t)) ∧
    StrictMonoOn (fun B => matsuyamaNstar F G η γA B) {B | γA < B * G 1} ∧
    StrictMonoOn (fun B => matsuyamaGrowth F G η γA B δ) {B | γA < B * G 1} := by
  refine ⟨matsuyama_equilibrium_exists hT hη hγ h2076 hX0, fun X n p w cA cM hE t ht =>
    ⟨(matsuyama_equilibrium_path hT hη hγ h2076 hE ht).1,
      (matsuyama_equilibrium_path hT hη hγ h2076 hE ht).2.2.1⟩,
    matsuyama_nstar_strictMono hT hη hγ, ?_⟩
  intro B1 hB1 B2 hB2 hlt
  have hm := matsuyama_nstar_strictMono hT hη hγ hB1 hB2 hlt
  have h1 := (matsuyama_nstar_spec hT hη hγ hB1).1
  have h2 := (matsuyama_nstar_spec hT hη hγ hB2).1
  have := matsuyama_F_strictMono hT (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) hm
  simp only [matsuyamaGrowth]
  exact mul_lt_mul_of_pos_left this hδ

/-- Non-vacuity of Proposition 20.12: with `F = G = x − x²/4`, `η = δ = X₀ = 1`, `γ^A = 1/2`,
`B^A = 1` ((20.76): `B^AG(1) = 3/4 > 1/2`), an equilibrium exists. -/
theorem proposition_20_12_instance :
    ∃ X n p w cA cM : ℝ → ℝ, MatsuyamaEquilibrium (fun y : ℝ => y - y ^ 2 / 4)
      (fun y : ℝ => y - y ^ 2 / 4) 1 (1 / 2) 1 1 1 X n p w cA cM :=
  matsuyama_equilibrium_exists matsuyama_example_technology one_pos (by norm_num) (by norm_num)
    one_pos

end MatsuyamaEquilibriumSection

section MatsuyamaExercise18

variable {F G : ℝ → ℝ} {η γA BA δ X0 : ℝ} {X n p w cA cM : ℝ → ℝ}

/-- Acemoglu, Exercise 20.18 (1), MS p. 847: **food consumption and production are constant**,
`c^A = Y^A = B^AG(1−n*) = γ^A + B^AηG'(1−n*)F(n*)/F'(n*)`. -/
theorem exercise_20_18_1 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA)
    (h2076 : γA < BA * G 1) (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) {t : ℝ}
    (ht : 0 ≤ t) :
    cA t = BA * G (1 - n t) ∧ cA t = BA * G (1 - matsuyamaNstar F G η γA BA) ∧
      BA * G (1 - matsuyamaNstar F G η γA BA) =
        γA + BA * η * deriv G (1 - matsuyamaNstar F G η γA BA) *
          F (matsuyamaNstar F G η γA BA) / deriv F (matsuyamaNstar F G η γA BA) := by
  obtain ⟨hB, _, _⟩ := matsuyama_ratio_bounds hT hγ h2076
  have hφ := (matsuyama_nstar_spec hT hη hγ h2076).2
  refine ⟨hE.clearA t ht, (matsuyama_equilibrium_path hT hη hγ h2076 hE ht).2.2.2.1, ?_⟩
  unfold matsuyamaPhi at hφ
  rw [eq_div_iff hB.ne'] at hφ
  have : BA * η * deriv G (1 - matsuyamaNstar F G η γA BA) * F (matsuyamaNstar F G η γA BA) /
      deriv F (matsuyamaNstar F G η γA BA) = η * deriv G (1 - matsuyamaNstar F G η γA BA) *
        F (matsuyamaNstar F G η γA BA) / deriv F (matsuyamaNstar F G η γA BA) * BA := by ring
  rw [this]; linarith

/-- Acemoglu, Exercise 20.18 (2), MS p. 847: **food output `B^AG(1−n*)` is strictly increasing in
`B^A`**: in the form `γ^A + ηB^A·G'(1−n*)·F(n*)/F'(n*)`, every factor rises with `B^A` (the
direct effect of `B^A`, and through `n*`: `G'(1−n*)` by concavity, `F/F'`). -/
theorem exercise_20_18_2 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA) :
    StrictMonoOn (fun B => B * G (1 - matsuyamaNstar F G η γA B)) {B | γA < B * G 1} := by
  have hform : ∀ B, γA < B * G 1 → B * G (1 - matsuyamaNstar F G η γA B) =
      γA + η * B * (deriv G (1 - matsuyamaNstar F G η γA B) *
        (F (matsuyamaNstar F G η γA B) / deriv F (matsuyamaNstar F G η γA B))) := by
    intro B hB
    obtain ⟨hBp, _, _⟩ := matsuyama_ratio_bounds hT hγ hB
    have hφ := (matsuyama_nstar_spec hT hη hγ hB).2
    rw [matsuyama_phi_rewrite, eq_div_iff hBp.ne'] at hφ
    linarith
  intro B1 hB1 B2 hB2 hlt
  simp only [mem_ofPred_eq] at hB1 hB2
  simp only
  rw [hform B1 hB1, hform B2 hB2]
  obtain ⟨hBp1, _, _⟩ := matsuyama_ratio_bounds hT hγ hB1
  have hm := matsuyama_nstar_strictMono hT hη hγ hB1 hB2 hlt
  simp only at hm
  have h1 := Ioo_subset_Icc_self (matsuyama_nstar_spec hT hη hγ hB1).1
  have h2 := Ioo_subset_Icc_self (matsuyama_nstar_spec hT hη hγ hB2).1
  set n1 := matsuyamaNstar F G η γA B1
  set n2 := matsuyamaNstar F G η γA B2
  have hG : deriv G (1 - n1) < deriv G (1 - n2) :=
    matsuyama_G_deriv_anti hT (matsuyama_one_sub_mem h2) (matsuyama_one_sub_mem h1)
      (by linarith)
  have hFF := matsuyama_F_div_deriv_strictMono hT h1 h2 hm
  simp only at hFF
  have hG1 := hT.G_deriv_pos _ (matsuyama_one_sub_mem h1)
  have hF1 : 0 < F n1 / deriv F n1 :=
    div_pos (matsuyama_F_pos hT ⟨(matsuyama_nstar_spec hT hη hγ hB1).1.1, h1.2⟩)
      (hT.F_deriv_pos n1 h1)
  have hk : deriv G (1 - n1) * (F n1 / deriv F n1) < deriv G (1 - n2) * (F n2 / deriv F n2) :=
    mul_lt_mul hG hFF.le hF1 (by linarith)
  have hk1 : 0 < deriv G (1 - n1) * (F n1 / deriv F n1) := mul_pos hG1 hF1
  have : η * B1 * (deriv G (1 - n1) * (F n1 / deriv F n1)) <
      η * B2 * (deriv G (1 - n2) * (F n2 / deriv F n2)) := by
    have hB : η * B1 < η * B2 := mul_lt_mul_of_pos_left hlt hη
    have hB1' : 0 < η * B1 := mul_pos hη hBp1
    exact mul_lt_mul hB hk.le hk1 (by linarith)
  linarith

/-- Acemoglu, Exercise 20.18 (3), MS p. 847: **expenditure on food grows at the rate of aggregate
output**. Along the equilibrium path `p(t) = p(0)e^{−δF(n*)t}`; in units of the agricultural
good, food expenditure `c^A` and the value of aggregate output `c^A + pc^M` are both constant
(`pX` is constant), so the food expenditure share is constant; in units of the manufactured good
both `c^A/p` and `(c^A + pc^M)/p` grow at exactly `δF(n*)`. -/
theorem exercise_20_18_3 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA)
    (h2076 : γA < BA * G 1) (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) {t : ℝ}
    (ht : 0 ≤ t) :
    p t = p 0 * Real.exp (-(matsuyamaGrowth F G η γA BA δ * t)) ∧
      cA t = cA 0 ∧ cA t + p t * cM t = cA 0 + p 0 * cM 0 ∧
      cA t / p t = cA 0 / p 0 * Real.exp (matsuyamaGrowth F G η γA BA δ * t) ∧
      (cA t + p t * cM t) / p t =
        (cA 0 + p 0 * cM 0) / p 0 * Real.exp (matsuyamaGrowth F G η γA BA δ * t) := by
  have h0 := matsuyama_equilibrium_path hT hη hγ h2076 hE le_rfl
  have h1 := matsuyama_equilibrium_path hT hη hγ h2076 hE ht
  simp only [mul_zero, Real.exp_zero, mul_one, neg_zero] at h0
  set g := matsuyamaGrowth F G η γA BA δ
  have hp0 : p 0 ≠ 0 := (hE.price_pos 0 le_rfl).ne'
  have hpt : p t = p 0 * Real.exp (-(g * t)) := by rw [h1.2.2.2.2, h0.2.2.2.2]
  have he : Real.exp (-(g * t)) * Real.exp (g * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hcA : cA t = cA 0 := by rw [h1.2.2.2.1, h0.2.2.2.1]
  have hval : p t * cM t = p 0 * cM 0 := by
    rw [hpt, h1.2.2.1, h0.2.2.1]
    calc p 0 * Real.exp (-(g * t)) * (X0 * F (matsuyamaNstar F G η γA BA) * Real.exp (g * t))
        = p 0 * (X0 * F (matsuyamaNstar F G η γA BA)) *
          (Real.exp (-(g * t)) * Real.exp (g * t)) := by ring
      _ = _ := by rw [he, mul_one]
  have hpinv : 1 / p t = 1 / p 0 * Real.exp (g * t) := by
    rw [hpt, Real.exp_neg]; field_simp
  refine ⟨hpt, hcA, by rw [hcA, hval], ?_, ?_⟩
  · rw [div_eq_mul_one_div, hpinv, hcA]; ring
  · rw [div_eq_mul_one_div, hpinv, hcA, hval]; ring

/-- Acemoglu, MS p. 841 (remark before Proposition 20.12): the text says expenditure on
agricultural goods increases; with the text's numeraire (the agricultural good) it is
constant along every equilibrium path, so it is **not** increasing. (It increases, at rate
`δF(n*)`, in units of the manufactured good: `exercise_20_18_3`.) -/
theorem matsuyama_agri_expenditure_printed_false (hT : MatsuyamaTechnology F G) (hη : 0 < η)
    (hγ : 0 < γA) (h2076 : γA < BA * G 1)
    (hE : MatsuyamaEquilibrium F G η γA BA δ X0 X n p w cA cM) :
    ¬ StrictMonoOn cA (Ici 0) := by
  intro hmono
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one)
    zero_lt_one
  rw [(exercise_20_18_3 hT hη hγ h2076 hE zero_le_one).2.1] at h
  exact lt_irrefl _ h

end MatsuyamaExercise18

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Matsuyama's open economy: comparative advantage and deindustrialisation

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.20 (MS p. 848). Two countries,
home (`B^A`, `X`) and foreign (`B^F` — printed `A^F` in the statement and `B^F` in part (2) —,
`X^F`), each with population `1`, the technology of §20.3 and identical preferences; they trade
at a common relative price `p`, with separate learning by doing.

* (1): at any common allocation `n`, home's opportunity cost of manufactures
  `B^AG'(1−n)/(XF'(n))` exceeds the foreign one iff `X/B^A < X^F/B^F` (`exercise_20_20_1`).
* World market clearing reduces to `B^Aφ(n) + B^Fφ(n^F) = 2γ^A` (`matsuyama_world_clearing`);
  the printed equation of part (2) (`exercise_20_20_2_equation`); home is less industrialised
  than the foreign country, `n < n^F` (`matsuyama_world_n_lt_nF`).
* (2), corrected: if home's **autarky** relative price of manufactures exceeds the foreign one,
  then `n*(0) < n*` (home's closed-economy share) (`exercise_20_20_2`); this holds in particular
  when `X/B^A < X^F/B^F` and `B^F ≤ B^A` (`exercise_20_20_2_of_le`). As printed (only
  `X(0)/B^A < X^F(0)/B^F`) the claim is false: autarky prices also depend on `n*`, which depends on
  `B`; an explicit two-country instance has the autarky allocations as the free-trade equilibrium,
  so `n*(0) = n*` (`exercise_20_20_2_printed_false`).
* (3): along any interior world equilibrium path with `X(0)/B^A < X^F(0)/B^F`, home's relative
  productivity `(X/B^A)/(X^F/B^F)` falls strictly, home's manufacturing share `n(t)` falls
  strictly (deindustrialisation) and the foreign share rises strictly (`exercise_20_20_3`); with
  `B^F ≤ B^A`, `n(t)` stays below the closed-economy `n*` (`exercise_20_20_3_below_closed`).
* (4)–(5) are interpretive (see the notes): not formalised.
-/

namespace Acemoglu.StructuralChange

open Set

section MatsuyamaOpenStatic

variable {F G : ℝ → ℝ}

/-- The factor `R(n) = G'(1−n)/F'(n)` of the opportunity cost of manufactures. -/
noncomputable def matsuyamaR (F G : ℝ → ℝ) (n : ℝ) : ℝ := deriv G (1 - n) / deriv F n

/-- Acemoglu, Exercise 20.20 (1), MS p. 848: a country's opportunity cost (marginal rate of
transformation) of manufactures in units of food at the allocation `n`:
`BG'(1−n)/(XF'(n)) = (B/X)R(n)`. -/
noncomputable def matsuyamaMRT (F G : ℝ → ℝ) (B X n : ℝ) : ℝ := B / X * matsuyamaR F G n

theorem matsuyama_R_pos (hT : MatsuyamaTechnology F G) {n : ℝ} (hn : n ∈ Icc (0 : ℝ) 1) :
    0 < matsuyamaR F G n :=
  div_pos (hT.G_deriv_pos _ (matsuyama_one_sub_mem hn)) (hT.F_deriv_pos n hn)

/-- `R(n) = G'(1−n)/F'(n)` is strictly increasing on `[0,1]`. -/
theorem matsuyama_R_strictMono (hT : MatsuyamaTechnology F G) :
    StrictMonoOn (matsuyamaR F G) (Icc 0 1) := by
  intro a ha b hb hab
  have hG : deriv G (1 - a) < deriv G (1 - b) :=
    matsuyama_G_deriv_anti hT (matsuyama_one_sub_mem hb) (matsuyama_one_sub_mem ha)
      (by linarith)
  have hF : deriv F b < deriv F a := matsuyama_F_deriv_anti hT ha hb hab
  have hGa := hT.G_deriv_pos _ (matsuyama_one_sub_mem ha)
  have hFb := hT.F_deriv_pos b hb
  unfold matsuyamaR
  rw [div_lt_div_iff₀ (hT.F_deriv_pos a ha) hFb]
  calc deriv G (1 - a) * deriv F b < deriv G (1 - b) * deriv F b := by nlinarith
    _ < deriv G (1 - b) * deriv F a := by nlinarith

/-- Acemoglu, Exercise 20.20 (1), MS p. 848: **comparative advantage at equal allocations**.
For `B^A, B^F, X, X^F > 0`, home's opportunity cost of manufactures exceeds the foreign one at
every common allocation `n ∈ [0,1]` iff `X/B^A < X^F/B^F` (home has the comparative advantage in
agriculture). -/
theorem exercise_20_20_1 (hT : MatsuyamaTechnology F G) {BA BF X XF : ℝ} (hBA : 0 < BA)
    (hBF : 0 < BF) (hX : 0 < X) (hXF : 0 < XF) :
    (∀ n ∈ Icc (0 : ℝ) 1, matsuyamaMRT F G BF XF n < matsuyamaMRT F G BA X n) ↔
      X / BA < XF / BF := by
  have key : BF / XF < BA / X ↔ X / BA < XF / BF := by
    rw [div_lt_div_iff₀ hXF hX, div_lt_div_iff₀ hBA hBF]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have h0 := h 0 ⟨le_rfl, zero_le_one⟩
    have hR := matsuyama_R_pos hT (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    unfold matsuyamaMRT at h0
    exact key.mp (lt_of_mul_lt_mul_right h0 hR.le)
  · intro h n hn
    unfold matsuyamaMRT
    exact mul_lt_mul_of_pos_right (key.mpr h) (matsuyama_R_pos hT hn)

/-- Acemoglu, Exercise 20.20, MS p. 848: **an interior free-trade equilibrium at one date**.
Both countries produce both goods (`n, n^F ∈ (0,1)`) at the common price `p > 0`; labour demand
(20.75) in each country; each household maximises its per-period utility given national income
(trade is balanced date by date); world goods markets clear. -/
structure MatsuyamaWorldStatic (F G : ℝ → ℝ) (η γA BA BF X XF p n nF cA cM cAF cMF : ℝ) :
    Prop where
  interior : n ∈ Ioo (0 : ℝ) 1
  interiorF : nF ∈ Ioo (0 : ℝ) 1
  price_pos : 0 < p
  wage : BA * deriv G (1 - n) = p * X * deriv F n
  wageF : BF * deriv G (1 - nF) = p * XF * deriv F nF
  household : MatsuyamaHouseholdChoice η γA p (BA * G (1 - n) + p * (X * F n)) cA cM
  householdF : MatsuyamaHouseholdChoice η γA p (BF * G (1 - nF) + p * (XF * F nF)) cAF cMF
  clearA : cA + cAF = BA * G (1 - n) + BF * G (1 - nF)
  clearM : cM + cMF = X * F n + XF * F nF

variable {η γA BA BF X XF p n nF cA cM cAF cMF : ℝ}

/-- In a world equilibrium the price equals each country's opportunity cost:
`p = (B^A/X)R(n) = (B^F/X^F)R(n^F)`, and `X, X^F > 0`. -/
theorem matsuyama_world_price (hT : MatsuyamaTechnology F G)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF) (hBA : 0 < BA)
    (hBF : 0 < BF) :
    0 < X ∧ 0 < XF ∧ p = matsuyamaMRT F G BA X n ∧ p = matsuyamaMRT F G BF XF nF := by
  have hn := Ioo_subset_Icc_self hW.interior
  have hnF := Ioo_subset_Icc_self hW.interiorF
  have hd := hT.F_deriv_pos n hn
  have hdF := hT.F_deriv_pos nF hnF
  have hg := hT.G_deriv_pos _ (matsuyama_one_sub_mem hn)
  have hgF := hT.G_deriv_pos _ (matsuyama_one_sub_mem hnF)
  have hp := hW.price_pos
  have hX : 0 < X := by
    have h1 : 0 < p * X * deriv F n := by rw [← hW.wage]; positivity
    have h2 : 0 < p * X := pos_of_mul_pos_left h1 hd.le
    exact pos_of_mul_pos_right h2 hp.le
  have hXF : 0 < XF := by
    have h1 : 0 < p * XF * deriv F nF := by rw [← hW.wageF]; positivity
    have h2 : 0 < p * XF := pos_of_mul_pos_left h1 hdF.le
    exact pos_of_mul_pos_right h2 hp.le
  refine ⟨hX, hXF, ?_, ?_⟩
  · unfold matsuyamaMRT matsuyamaR
    rw [div_mul_div_comm, hW.wage]; field_simp
  · unfold matsuyamaMRT matsuyamaR
    rw [div_mul_div_comm, hW.wageF]; field_simp

/-- Acemoglu, Exercise 20.20 (2), MS p. 848: **the printed equilibrium condition**
`X F'(n)/(B^AG'(1−n)) = X^F F'(n^F)/(B^FG'(1−n^F))` (both equal `1/p`). -/
theorem exercise_20_20_2_equation (hT : MatsuyamaTechnology F G)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF) (hBA : 0 < BA)
    (hBF : 0 < BF) :
    X * deriv F n / (BA * deriv G (1 - n)) = XF * deriv F nF / (BF * deriv G (1 - nF)) := by
  have hg := hT.G_deriv_pos _ (matsuyama_one_sub_mem (Ioo_subset_Icc_self hW.interior))
  have hgF := hT.G_deriv_pos _ (matsuyama_one_sub_mem (Ioo_subset_Icc_self hW.interiorF))
  have hp := hW.price_pos
  rw [hW.wage, hW.wageF]
  have hd := hT.F_deriv_pos n (Ioo_subset_Icc_self hW.interior)
  have hdF := hT.F_deriv_pos nF (Ioo_subset_Icc_self hW.interiorF)
  obtain ⟨hX, hXF, _, _⟩ := matsuyama_world_price hT hW hBA hBF
  field_simp

/-- Acemoglu, Exercise 20.20, MS p. 848: **world market clearing** reduces to
`B^Aφ(n) + B^Fφ(n^F) = 2γ^A` (Gorman aggregation of the Stone–Geary demands (20.77)). -/
theorem matsuyama_world_clearing (hT : MatsuyamaTechnology F G)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF) (hη : 0 < η) :
    BA * matsuyamaPhi F G η n + BF * matsuyamaPhi F G η nF = 2 * γA := by
  have hp := hW.price_pos
  have hfoc : cA = γA + η * p * cM := by
    obtain ⟨ha, hm, hb, _⟩ := hW.household
    exact ((equation_20_77 hη hp (by nlinarith)).mp hW.household).1
  have hfocF : cAF = γA + η * p * cMF := by
    obtain ⟨ha, hm, hb, _⟩ := hW.householdF
    exact ((equation_20_77 hη hp (by nlinarith)).mp hW.householdF).1
  have hd := (hT.F_deriv_pos n (Ioo_subset_Icc_self hW.interior)).ne'
  have hdF := (hT.F_deriv_pos nF (Ioo_subset_Icc_self hW.interiorF)).ne'
  have k1 : BA * (η * deriv G (1 - n) * F n / deriv F n) = η * p * (X * F n) := by
    rw [show BA * (η * deriv G (1 - n) * F n / deriv F n) =
      η * (BA * deriv G (1 - n)) * F n / deriv F n by ring, hW.wage]
    field_simp
  have k2 : BF * (η * deriv G (1 - nF) * F nF / deriv F nF) = η * p * (XF * F nF) := by
    rw [show BF * (η * deriv G (1 - nF) * F nF / deriv F nF) =
      η * (BF * deriv G (1 - nF)) * F nF / deriv F nF by ring, hW.wageF]
    field_simp
  unfold matsuyamaPhi
  have hcl := hW.clearA
  have hcm := hW.clearM
  rw [hfoc, hfocF] at hcl
  have : η * p * cM + η * p * cMF = η * p * (X * F n) + η * p * (XF * F nF) := by
    rw [← mul_add, ← mul_add, hcm]
  nlinarith

/-- Acemoglu, Exercise 20.20 (2), MS p. 848: if `X/B^A < X^F/B^F`, home's manufacturing share is
below the foreign one, `n < n^F`. -/
theorem matsuyama_world_n_lt_nF (hT : MatsuyamaTechnology F G)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF) (hBA : 0 < BA)
    (hBF : 0 < BF) (hca : X / BA < XF / BF) : n < nF := by
  obtain ⟨hX, hXF, hp1, hp2⟩ := matsuyama_world_price hT hW hBA hBF
  by_contra hle
  push Not at hle
  have hn := Ioo_subset_Icc_self hW.interior
  have hnF := Ioo_subset_Icc_self hW.interiorF
  have hR := (matsuyama_R_strictMono hT).monotoneOn hnF hn hle
  have hRF := matsuyama_R_pos hT hnF
  have hlt := (exercise_20_20_1 hT hBA hBF hX hXF).mpr hca nF hnF
  unfold matsuyamaMRT at hp1 hp2 hlt
  have : BA / X * matsuyamaR F G nF ≤ BA / X * matsuyamaR F G n :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  linarith

/-- Two world equilibria (same `B^A, B^F, γ^A, η`) move the two shares in opposite directions: if
`n₁ ≤ n₂` then `n^F₂ ≤ n^F₁` (from `B^Aφ(n) + B^Fφ(n^F) = 2γ^A`). -/
theorem matsuyama_world_opposite (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hBA : 0 < BA)
    (hBF : 0 < BF) {X₁ XF₁ p₁ n₁ nF₁ cA₁ cM₁ cAF₁ cMF₁ X₂ XF₂ p₂ n₂ nF₂ cA₂ cM₂ cAF₂ cMF₂ : ℝ}
    (hW₁ : MatsuyamaWorldStatic F G η γA BA BF X₁ XF₁ p₁ n₁ nF₁ cA₁ cM₁ cAF₁ cMF₁)
    (hW₂ : MatsuyamaWorldStatic F G η γA BA BF X₂ XF₂ p₂ n₂ nF₂ cA₂ cM₂ cAF₂ cMF₂) :
    (n₁ ≤ n₂ → nF₂ ≤ nF₁) ∧ (nF₂ ≤ nF₁ → n₁ ≤ n₂) := by
  have c1 := matsuyama_world_clearing hT hW₁ hη
  have c2 := matsuyama_world_clearing hT hW₂ hη
  have hphi := matsuyama_phi_strictAnti hT hη
  have m1 := Ioo_subset_Icc_self hW₁.interior
  have m2 := Ioo_subset_Icc_self hW₂.interior
  have mF1 := Ioo_subset_Icc_self hW₁.interiorF
  have mF2 := Ioo_subset_Icc_self hW₂.interiorF
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have a1 := hphi.antitoneOn m1 m2 hle
    have a2 := hphi mF1 mF2 hlt
    have := mul_le_mul_of_nonneg_left a1 hBA.le
    have := mul_lt_mul_of_pos_left a2 hBF
    linarith
  · intro hle
    by_contra hlt
    push Not at hlt
    have a1 := hphi.antitoneOn mF2 mF1 hle
    have a2 := hphi m2 m1 hlt
    have := mul_le_mul_of_nonneg_left a1 hBF.le
    have := mul_lt_mul_of_pos_left a2 hBA
    linarith

/-- Acemoglu, Exercise 20.20 (2), MS p. 848, **corrected**: suppose (20.76) holds in both
countries and home's autarky relative price of manufactures, `(B^A/X)R(n*)` with
`n* = φ⁻¹(γ^A/B^A)`, exceeds the foreign autarky price `(B^F/X^F)R(n^{F*})`. Then in a
free-trade equilibrium home's manufacturing share is strictly below its closed-economy value,
`n < n*`, and the foreign share is strictly above its own, `n^F > n^{F*}`. -/
theorem exercise_20_20_2 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA)
    (hA : γA < BA * G 1) (hF : γA < BF * G 1)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF)
    (haut : matsuyamaMRT F G BF XF (matsuyamaNstar F G η γA BF) <
      matsuyamaMRT F G BA X (matsuyamaNstar F G η γA BA)) :
    n < matsuyamaNstar F G η γA BA ∧ matsuyamaNstar F G η γA BF < nF := by
  obtain ⟨hBA, _, _⟩ := matsuyama_ratio_bounds hT hγ hA
  obtain ⟨hBF, _, _⟩ := matsuyama_ratio_bounds hT hγ hF
  obtain ⟨hX, hXF, hp1, hp2⟩ := matsuyama_world_price hT hW hBA hBF
  obtain ⟨hsA, hφA⟩ := matsuyama_nstar_spec hT hη hγ hA
  obtain ⟨hsF, hφF⟩ := matsuyama_nstar_spec hT hη hγ hF
  set nA := matsuyamaNstar F G η γA BA
  set nB := matsuyamaNstar F G η γA BF
  have hcl := matsuyama_world_clearing hT hW hη
  have hsum : BA * matsuyamaPhi F G η nA + BF * matsuyamaPhi F G η nB = 2 * γA := by
    rw [hφA, hφF]; field_simp; ring
  have hphi := matsuyama_phi_strictAnti hT hη
  have hn := Ioo_subset_Icc_self hW.interior
  have hnF := Ioo_subset_Icc_self hW.interiorF
  have mA := Ioo_subset_Icc_self hsA
  have mB := Ioo_subset_Icc_self hsF
  have hR := matsuyama_R_strictMono hT
  -- the key implication: `n ≥ n*` forces `n^F ≤ n^{F*}`, and then the prices cannot be equal
  have himp : nA ≤ n → nF ≤ nB → False := by
    intro h1 h2
    have e1 : matsuyamaMRT F G BA X nA ≤ matsuyamaMRT F G BA X n := by
      unfold matsuyamaMRT
      exact mul_le_mul_of_nonneg_left (hR.monotoneOn mA hn h1) (by positivity)
    have e2 : matsuyamaMRT F G BF XF nF ≤ matsuyamaMRT F G BF XF nB := by
      unfold matsuyamaMRT
      exact mul_le_mul_of_nonneg_left (hR.monotoneOn hnF mB h2) (by positivity)
    linarith
  constructor
  · by_contra hle
    push Not at hle
    refine himp hle ?_
    by_contra hlt
    push Not at hlt
    have a1 := hphi.antitoneOn mA hn hle
    have a2 := hphi mB hnF hlt
    have := mul_le_mul_of_nonneg_left a1 hBA.le
    have := mul_lt_mul_of_pos_left a2 hBF
    linarith
  · by_contra hle
    push Not at hle
    refine himp ?_ hle
    by_contra hlt
    push Not at hlt
    have a1 := hphi.antitoneOn hnF mB hle
    have a2 := hphi hn mA hlt
    have := mul_le_mul_of_nonneg_left a1 hBF.le
    have := mul_lt_mul_of_pos_left a2 hBA
    linarith

/-- Acemoglu, Exercise 20.20 (2), MS p. 848: a sufficient condition in the book's terms. If
`X/B^A < X^F/B^F` and moreover `B^F ≤ B^A`, home's autarky price of manufactures exceeds the
foreign one, so `n < n*` and `n^F > n^{F*}`. -/
theorem exercise_20_20_2_of_le (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hγ : 0 < γA)
    (hA : γA < BA * G 1) (hF : γA < BF * G 1)
    (hW : MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF)
    (hca : X / BA < XF / BF) (hle : BF ≤ BA) :
    n < matsuyamaNstar F G η γA BA ∧ matsuyamaNstar F G η γA BF < nF := by
  obtain ⟨hBA, _, _⟩ := matsuyama_ratio_bounds hT hγ hA
  obtain ⟨hBF, _, _⟩ := matsuyama_ratio_bounds hT hγ hF
  obtain ⟨hX, hXF, _, _⟩ := matsuyama_world_price hT hW hBA hBF
  have mA := Ioo_subset_Icc_self (matsuyama_nstar_spec hT hη hγ hA).1
  have mB := Ioo_subset_Icc_self (matsuyama_nstar_spec hT hη hγ hF).1
  have hns : matsuyamaNstar F G η γA BF ≤ matsuyamaNstar F G η γA BA :=
    (matsuyama_nstar_strictMono hT hη hγ).monotoneOn hF hA hle
  refine exercise_20_20_2 hT hη hγ hA hF hW ?_
  have h1 : matsuyamaMRT F G BF XF (matsuyamaNstar F G η γA BF) ≤
      matsuyamaMRT F G BF XF (matsuyamaNstar F G η γA BA) := by
    unfold matsuyamaMRT
    exact mul_le_mul_of_nonneg_left ((matsuyama_R_strictMono hT).monotoneOn mB mA hns)
      (by positivity)
  exact lt_of_le_of_lt h1 ((exercise_20_20_1 hT hBA hBF hX hXF).mpr hca _ mA)

/-- The concrete technology of `matsuyama_example_technology`, as a function. -/
noncomputable def matsuyamaExampleF : ℝ → ℝ := fun y => y - y ^ 2 / 4

/-- The two-country instance of `exercise_20_20_2_printed_false`: `F = G = x − x²/4`, `η = 1`,
`γ^A = 99/224`, `B^A = X = 1`, `B^F = 4455/3136`, `X^F = 891/560`, `p = 5/7`, `n = 1/4`,
`n^F = 1/3`, consumptions equal to the autarky outputs. -/
theorem matsuyama_example_world_static :
    MatsuyamaWorldStatic matsuyamaExampleF matsuyamaExampleF 1 (99 / 224) 1
      (4455 / 3136) 1 (891 / 560) (5 / 7) (1 / 4) (1 / 3) (39 / 64) (15 / 64)
      (4455 / 3136 * (5 / 9)) (891 / 560 * (11 / 36)) := by
  have hd : deriv matsuyamaExampleF = fun x => 1 - x / 2 := matsuyama_example_deriv
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hd]; norm_num
  · rw [hd]; norm_num
  · refine (equation_20_77 one_pos (by norm_num) ?_).mpr ⟨?_, ?_⟩ <;>
      norm_num [matsuyamaExampleF]
  · refine (equation_20_77 one_pos (by norm_num) ?_).mpr ⟨?_, ?_⟩ <;>
      norm_num [matsuyamaExampleF]
  · simp only [matsuyamaExampleF]; norm_num
  · simp only [matsuyamaExampleF]; norm_num

/-- Acemoglu, Exercise 20.20 (2), MS p. 848: **the printed claim is false**. It asserts that
whenever (20.76) holds in both countries and `X(0)/B^A < X^F(0)/B^F`, every interior free-trade
equilibrium has `n*(0) < n*`. Counterexample: `F = G = x − x²/4`, `η = 1`, `γ^A = 99/224`,
`B^A = X = 1`, `B^F = 4455/3136`, `X^F = (28/25)B^F = 891/560` (so `X/B^A = 1 < 28/25`). The
autarky allocations `n* = 1/4`, `n^{F*} = 1/3` have the same autarky price `p = 5/7`, so they are a
free-trade equilibrium, with `n*(0) = n*`. -/
theorem exercise_20_20_2_printed_false :
    ¬ ∀ (F G : ℝ → ℝ) (η γA BA BF X XF p n nF cA cM cAF cMF : ℝ), MatsuyamaTechnology F G →
      0 < η → 0 < γA → γA < BA * G 1 → γA < BF * G 1 → 0 < X → 0 < XF → X / BA < XF / BF →
      MatsuyamaWorldStatic F G η γA BA BF X XF p n nF cA cM cAF cMF →
      n < matsuyamaNstar F G η γA BA := by
  intro h
  have hT : MatsuyamaTechnology matsuyamaExampleF matsuyamaExampleF :=
    matsuyama_example_technology
  have hd : deriv matsuyamaExampleF = fun x => 1 - x / 2 := matsuyama_example_deriv
  have hW := matsuyama_example_world_static
  have hlt := h matsuyamaExampleF matsuyamaExampleF 1 (99 / 224) 1 (4455 / 3136) 1 (891 / 560)
    (5 / 7) (1 / 4) (1 / 3) (39 / 64) (15 / 64) (4455 / 3136 * (5 / 9)) (891 / 560 * (11 / 36))
    hT one_pos (by norm_num) (by simp only [matsuyamaExampleF]; norm_num)
    (by simp only [matsuyamaExampleF]; norm_num) one_pos (by norm_num) (by norm_num) hW
  have hφ : matsuyamaPhi matsuyamaExampleF matsuyamaExampleF 1 (1 / 4) = 99 / 224 / 1 := by
    unfold matsuyamaPhi; rw [hd]; simp only [matsuyamaExampleF]; norm_num
  have heq := matsuyama_nstar_unique hT one_pos (by norm_num)
    (by simp only [matsuyamaExampleF]; norm_num) ⟨by norm_num, by norm_num⟩ hφ
  rw [← heq] at hlt
  exact lt_irrefl _ hlt

end MatsuyamaOpenStatic

section MatsuyamaOpenDynamics

variable {F G : ℝ → ℝ}

/-- A barrier lemma: if `f(0) < 1` and `f' < 0` wherever `f < 1` (on `[0, ∞)`), then `f < 1` on
`[0, ∞)` and `f` is strictly decreasing there. -/
theorem matsuyama_barrier {f f' : ℝ → ℝ} (h0 : f 0 < 1)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hneg : ∀ t, 0 ≤ t → f t < 1 → f' t < 0) :
    (∀ t, 0 ≤ t → f t < 1) ∧ StrictAntiOn f (Ici 0) := by
  have hcont : ContinuousOn f (Ici 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hlt : ∀ t, 0 ≤ t → f t < 1 := by
    intro t0 ht0
    by_contra hge
    push Not at hge
    set T := Icc 0 t0 ∩ f ⁻¹' Ici 1 with hTd
    have hTc : IsClosed T :=
      (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hTne : T.Nonempty := ⟨t0, ⟨ht0, le_rfl⟩, hge⟩
    have hTb : BddBelow T := ⟨0, fun x hx => hx.1.1⟩
    have hs : sInf T ∈ T := hTc.csInf_mem hTne hTb
    set s := sInf T
    have hfs : 1 ≤ f s := hs.2
    have hs0 : 0 < s := by
      refine lt_of_le_of_ne hs.1.1 fun h => ?_
      rw [← h] at hfs
      linarith
    have hbelow : ∀ u, 0 ≤ u → u < s → f u < 1 := by
      intro u hu hus
      by_contra h
      push Not at h
      have : s ≤ u := csInf_le hTb ⟨⟨hu, by linarith [hs.1.2]⟩, h⟩
      linarith
    have hanti : StrictAntiOn f (Icc 0 s) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 s) (hcont.mono Icc_subset_Ici_self) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx.1.le).deriv]
      exact hneg x hx.1.le (hbelow x hx.1.le hx.2)
    have := hanti ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ hs0
    linarith
  refine ⟨hlt, strictAntiOn_of_deriv_neg (convex_Ici 0) hcont ?_⟩
  intro x hx
  rw [interior_Ici] at hx
  rw [(hd x (le_of_lt hx)).deriv]
  exact hneg x (le_of_lt hx) (hlt x (le_of_lt hx))

/-- Acemoglu, Exercise 20.20 (3), MS p. 848: **an interior world equilibrium path**. Learning by
doing in each country without international spillovers, `Ẋ = δXF(n)`, `Ẋ^F = δX^FF(n^F)`, and an
interior free-trade equilibrium at every date `t ≥ 0`. -/
structure MatsuyamaWorldPath (F G : ℝ → ℝ) (η γA BA BF δ X0 XF0 : ℝ)
    (X XF p n nF cA cM cAF cMF : ℝ → ℝ) : Prop where
  init : X 0 = X0
  initF : XF 0 = XF0
  learning : ∀ t, 0 ≤ t → HasDerivAt X (δ * (X t * F (n t))) t
  learningF : ∀ t, 0 ≤ t → HasDerivAt XF (δ * (XF t * F (nF t))) t
  static : ∀ t, 0 ≤ t → MatsuyamaWorldStatic F G η γA BA BF (X t) (XF t) (p t) (n t) (nF t)
    (cA t) (cM t) (cAF t) (cMF t)

variable {η γA BA BF δ X0 XF0 : ℝ} {X XF p n nF cA cM cAF cMF : ℝ → ℝ}

/-- Acemoglu, Exercise 20.20 (3), MS p. 848: **deindustrialisation**. If home starts with the
comparative advantage in agriculture, `X(0)/B^A < X^F(0)/B^F`, then along any interior world
equilibrium path (with `η, δ, B^A, B^F > 0`): home stays less industrialised (`n < n^F`), home's
relative productivity `(X/B^A)/(X^F/B^F)` falls strictly (the foreign country, with more
manufacturing, learns faster), home's manufacturing share `n(t)` falls strictly and the foreign
share `n^F(t)` rises strictly. -/
theorem exercise_20_20_3 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hδ : 0 < δ)
    (hBA : 0 < BA) (hBF : 0 < BF)
    (hP : MatsuyamaWorldPath F G η γA BA BF δ X0 XF0 X XF p n nF cA cM cAF cMF)
    (hca : X0 / BA < XF0 / BF) :
    (∀ t, 0 ≤ t → X t / BA < XF t / BF ∧ n t < nF t) ∧
      StrictAntiOn (fun t => X t * BF / (XF t * BA)) (Ici 0) ∧
      StrictAntiOn n (Ici 0) ∧ StrictMonoOn nF (Ici 0) := by
  have hpos : ∀ t, 0 ≤ t → 0 < X t ∧ 0 < XF t := fun t ht =>
    ⟨(matsuyama_world_price hT (hP.static t ht) hBA hBF).1,
      (matsuyama_world_price hT (hP.static t ht) hBA hBF).2.1⟩
  have hiff : ∀ t, 0 ≤ t → (X t * BF / (XF t * BA) < 1 ↔ X t / BA < XF t / BF) := by
    intro t ht
    obtain ⟨hX, hXF⟩ := hpos t ht
    rw [div_lt_one (by positivity), div_lt_div_iff₀ hBA hBF]
  set f : ℝ → ℝ := fun t => X t * BF / (XF t * BA) with hfd
  have hderiv : ∀ t, 0 ≤ t → HasDerivAt f (f t * (δ * (F (n t) - F (nF t)))) t := by
    intro t ht
    obtain ⟨hX, hXF⟩ := hpos t ht
    have h := ((hP.learning t ht).mul_const BF).div ((hP.learningF t ht).mul_const BA)
      (by positivity)
    convert h using 1
    simp only [hfd]
    field_simp
  have h0 : f 0 < 1 := by
    simp only [hfd]
    rw [hiff 0 le_rfl, hP.init, hP.initF]; exact hca
  have hneg : ∀ t, 0 ≤ t → f t < 1 → f t * (δ * (F (n t) - F (nF t))) < 0 := by
    intro t ht hft
    obtain ⟨hX, hXF⟩ := hpos t ht
    have hlt := matsuyama_world_n_lt_nF hT (hP.static t ht) hBA hBF ((hiff t ht).mp hft)
    have hF := matsuyama_F_strictMono hT (Ioo_subset_Icc_self (hP.static t ht).interior)
      (Ioo_subset_Icc_self (hP.static t ht).interiorF) hlt
    have hfpos : 0 < f t := by simp only [hfd]; positivity
    have : δ * (F (n t) - F (nF t)) < 0 := mul_neg_of_pos_of_neg hδ (by linarith)
    exact mul_neg_of_pos_of_neg hfpos this
  obtain ⟨hlt1, hanti⟩ := matsuyama_barrier h0 hderiv hneg
  have hca_t : ∀ t, 0 ≤ t → X t / BA < XF t / BF := fun t ht => (hiff t ht).mp (hlt1 t ht)
  -- `f = R(n)/R(n^F)` at every date
  have hfR : ∀ t, 0 ≤ t → f t = matsuyamaR F G (n t) / matsuyamaR F G (nF t) := by
    intro t ht
    obtain ⟨hX, hXF, hp1, hp2⟩ := matsuyama_world_price hT (hP.static t ht) hBA hBF
    have hR := matsuyama_R_pos hT (Ioo_subset_Icc_self (hP.static t ht).interior)
    have hRF := matsuyama_R_pos hT (Ioo_subset_Icc_self (hP.static t ht).interiorF)
    unfold matsuyamaMRT at hp1 hp2
    simp only [hfd]
    rw [div_eq_div_iff (by positivity) hRF.ne']
    have h12 := hp1.symm.trans hp2
    field_simp at h12
    linarith
  -- if `n` weakly rises and `n^F` weakly falls between two dates, `f` weakly rises
  have hfmono : ∀ t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ → n t₁ ≤ n t₂ → nF t₂ ≤ nF t₁ → f t₁ ≤ f t₂ := by
    intro t₁ t₂ h1 h2 hn hnF
    have m1 := Ioo_subset_Icc_self (hP.static t₁ h1).interior
    have m2 := Ioo_subset_Icc_self (hP.static t₂ h2).interior
    have mF1 := Ioo_subset_Icc_self (hP.static t₁ h1).interiorF
    have mF2 := Ioo_subset_Icc_self (hP.static t₂ h2).interiorF
    have hR := matsuyama_R_strictMono hT
    rw [hfR t₁ h1, hfR t₂ h2]
    exact div_le_div₀ (matsuyama_R_pos hT m2).le (hR.monotoneOn m1 m2 hn)
      (matsuyama_R_pos hT mF2) (hR.monotoneOn mF2 mF1 hnF)
  refine ⟨fun t ht => ⟨hca_t t ht, matsuyama_world_n_lt_nF hT (hP.static t ht) hBA hBF
    (hca_t t ht)⟩, hanti, ?_, ?_⟩
  · intro t₁ h1 t₂ h2 hlt
    by_contra hle
    push Not at hle
    have hop := (matsuyama_world_opposite hT hη hBA hBF (hP.static t₁ h1)
      (hP.static t₂ h2)).1 hle
    have := hfmono t₁ t₂ h1 h2 hle hop
    have := hanti h1 h2 hlt
    linarith
  · intro t₁ h1 t₂ h2 hlt
    by_contra hle
    push Not at hle
    have hop := (matsuyama_world_opposite hT hη hBA hBF (hP.static t₁ h1)
      (hP.static t₂ h2)).2 hle
    have := hfmono t₁ t₂ h1 h2 hop hle
    have := hanti h1 h2 hlt
    linarith

/-- Acemoglu, Exercise 20.20 (2)–(3), MS p. 848: with `X(0)/B^A < X^F(0)/B^F`, `B^F ≤ B^A` and
(20.76) in both countries, home's manufacturing share stays strictly below its closed-economy
value `n*` at every date of an interior world equilibrium path. -/
theorem exercise_20_20_3_below_closed (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hδ : 0 < δ)
    (hγ : 0 < γA) (hA : γA < BA * G 1) (hF : γA < BF * G 1)
    (hP : MatsuyamaWorldPath F G η γA BA BF δ X0 XF0 X XF p n nF cA cM cAF cMF)
    (hca : X0 / BA < XF0 / BF) (hle : BF ≤ BA) {t : ℝ} (ht : 0 ≤ t) :
    n t < matsuyamaNstar F G η γA BA := by
  obtain ⟨hBA, _, _⟩ := matsuyama_ratio_bounds hT hγ hA
  obtain ⟨hBF, _, _⟩ := matsuyama_ratio_bounds hT hγ hF
  have h0 := (exercise_20_20_2_of_le hT hη hγ hA hF (hP.static 0 le_rfl)
    (by rw [hP.init, hP.initF]; exact hca) hle).1
  obtain ⟨_, _, hanti, _⟩ := exercise_20_20_3 hT hη hδ hBA hBF hP hca
  have := hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  linarith

/-- Non-vacuity of `MatsuyamaWorldPath` together with the comparative-advantage hypothesis
`X(0)/B^A < X^F(0)/B^F`: without learning (`δ = 0`) the constant free-trade equilibrium of
`matsuyama_example_world_static` is a world equilibrium path. This instance only shows the
bundle is consistent; it does not exercise the conclusion of `exercise_20_20_3`, since with
`δ = 0` that theorem's hypothesis `0 < δ` fails. For `δ > 0` no path is constructed: along an
interior path the shares solve a nonlinear autonomous ODE (`n` and `n^F` move in opposite
directions, so `F(n) − F(n^F)` is never constant), strict concavity of `F, G` on `[0,1]` rules
out linear technologies, and a closed form would need `F, G` solving further functional
equations; see the notes. -/
theorem exercise_20_20_3_instance :
    MatsuyamaWorldPath matsuyamaExampleF matsuyamaExampleF 1 (99 / 224) 1 (4455 / 3136) 0 1
      (891 / 560) (fun _ => 1) (fun _ => 891 / 560) (fun _ => 5 / 7) (fun _ => 1 / 4)
      (fun _ => 1 / 3) (fun _ => 39 / 64) (fun _ => 15 / 64) (fun _ => 4455 / 3136 * (5 / 9))
      (fun _ => 891 / 560 * (11 / 36)) ∧ (1 : ℝ) / 1 < 891 / 560 / (4455 / 3136) := by
  refine ⟨⟨rfl, rfl, fun t _ => ?_, fun t _ => ?_, fun _ _ => matsuyama_example_world_static⟩,
    by norm_num⟩
  · simpa using hasDerivAt_const t (1 : ℝ)
  · simpa using hasDerivAt_const t (891 / 560 : ℝ)

end MatsuyamaOpenDynamics

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Matsuyama's model with expanding-variety manufacturing (Exercise 20.19)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.19 (MS pp. 847–848). The
manufacturing good is produced as in Chapter 13, `Y^M = (1−β)⁻¹(∫_0^N x^{1−β})(L^M)^β`, machines
cost `1 − β` units of the manufactured good, and new varieties are created with the
lab-equipment technology `Ṅ = χZ` (Chapter 13's `η`, renamed `χ` since `η` is the preference
weight here). Agriculture and preferences are as in §20.3; per-period utility is read as
`η log(c^A − γ^A) + log c^M` (the printed (20.71), `(c^A − γ^A)^η c^M`, has the same static
choice (20.77) but is not concave in spending; see the notes), so the Euler equation in units of
the manufactured good is `ċ^M/c^M = r − ρ` (Chapter 13 with `θ = 1`).

The manufacturing block is reused from Chapter 13: with a constant manufacturing labour input
`n`, the machine price is `1`, `x = n`, profits `βn`, the wage in manufacturing units is
`βN/(1−β)` (`Acemoglu.ExpandingVariety.equation_13_13`), and the dynamic block is the
lab-equipment equilibrium `LabEquipEquilibrium χ 1 (βn) κ(n) ρ 1` of Chapter 13, whose
existence and uniqueness are `labEquip_bgp_equilibrium` and `labEquip_equilibrium_unique`.

* The agricultural block (labour-market clearing, food market, (20.77)) pins `n` by
  `ψ(n) = G(1−n) − ηG'(1−n)(n + (1−β)ρ/(βχ)) = γ^A/B^A` (`matsuyamaVarPsi`,
  `matsuyama_variety_psi_eq`), the analogue of (20.78) with `F(n)/F'(n)` replaced by
  `n + (1−β)ρ/(βχ)`; `ψ` is strictly decreasing (`matsuyama_variety_psi_strictAnti`).
* `exercise_20_19`: under `γ^A/B^A < ψ(ρ/(βχ))` (positive growth; this replaces (20.76)) there is
  an equilibrium with constant manufacturing employment `n̂ ∈ (ρ/(βχ), 1)`; every equilibrium with
  constant employment and positive growth has `n = n̂`, `N`, `c^M` growing at
  `g = χβn̂ − ρ`, constant food output, and `p` falling at rate `g`; `n̂` and `g` are strictly
  increasing in `B^A` (`matsuyama_variety_nhat_strictMono`, `matsuyama_variety_growth_strictMono`).
  These are the qualitative features of Proposition 20.12.
* Not formalised: ruling out equilibria with time-varying manufacturing employment.
-/

namespace Acemoglu.StructuralChange

open Set
open Acemoglu.ExpandingVariety

section MatsuyamaVarietySection

variable {F G : ℝ → ℝ}

/-- Acemoglu, Exercise 20.19, MS p. 847: the analogue of `φ` in the expanding-variety model,
`ψ(n) = G(1−n) − ηG'(1−n)(n + (1−β)ρ/(βχ))`. -/
noncomputable def matsuyamaVarPsi (G : ℝ → ℝ) (η β ρ χ n : ℝ) : ℝ :=
  G (1 - n) - η * deriv G (1 - n) * (n + (1 - β) * ρ / (β * χ))

/-- `ψ` is strictly decreasing on `[0,1]`. -/
theorem matsuyama_variety_psi_strictAnti (hT : MatsuyamaTechnology F G) {η β ρ χ : ℝ}
    (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) :
    StrictAntiOn (matsuyamaVarPsi G η β ρ χ) (Icc 0 1) := by
  intro a ha b hb hab
  have hc : 0 ≤ (1 - β) * ρ / (β * χ) := by
    apply div_nonneg (mul_nonneg (by linarith) hρ.le) (by positivity)
  have h1 : G (1 - b) < G (1 - a) :=
    matsuyama_G_strictMono hT (matsuyama_one_sub_mem hb) (matsuyama_one_sub_mem ha)
      (by linarith)
  have h2 : deriv G (1 - a) < deriv G (1 - b) :=
    matsuyama_G_deriv_anti hT (matsuyama_one_sub_mem hb) (matsuyama_one_sub_mem ha)
      (by linarith)
  have hGa := hT.G_deriv_pos _ (matsuyama_one_sub_mem ha)
  have h4 : deriv G (1 - a) * (a + (1 - β) * ρ / (β * χ)) ≤
      deriv G (1 - b) * (b + (1 - β) * ρ / (β * χ)) :=
    mul_le_mul h2.le (by linarith) (by linarith [ha.1]) (by linarith)
  have := mul_le_mul_of_nonneg_left h4 hη.le
  unfold matsuyamaVarPsi
  nlinarith

/-- The positive-growth threshold `ρ/(βχ)`: `χβn > ρ` iff `n > ρ/(βχ)`. -/
theorem matsuyama_variety_threshold {β ρ χ n : ℝ} (hβ0 : 0 < β) (hχ : 0 < χ) :
    ρ / (β * χ) < n ↔ ρ < χ * (β * n) := by
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

open Classical in
/-- Acemoglu, Exercise 20.19, MS p. 847: the equilibrium manufacturing employment
`n̂ = ψ⁻¹(γ^A/B^A)` (the unique root in `(0,1)`; `0` if there is none). -/
noncomputable def matsuyamaVarNhat (G : ℝ → ℝ) (η β ρ χ γA BA : ℝ) : ℝ :=
  if h : ∃ n, n ∈ Ioo (0 : ℝ) 1 ∧ matsuyamaVarPsi G η β ρ χ n = γA / BA then h.choose else 0

/-- Existence of `n̂`: if `0 < γ^A/B^A < ψ(ρ/(βχ))` and `ρ/(βχ) < 1`, then
`n̂ ∈ (ρ/(βχ), 1)` and `ψ(n̂) = γ^A/B^A`; it is the only root in `(0,1)`. -/
theorem matsuyama_variety_nhat_spec (hT : MatsuyamaTechnology F G) {η β ρ χ γA BA : ℝ}
    (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) (hγ : 0 < γA)
    (hB : 0 < BA) (hmin : ρ / (β * χ) < 1)
    (hroot : γA / BA < matsuyamaVarPsi G η β ρ χ (ρ / (β * χ))) :
    matsuyamaVarNhat G η β ρ χ γA BA ∈ Ioo (ρ / (β * χ)) 1 ∧
      matsuyamaVarPsi G η β ρ χ (matsuyamaVarNhat G η β ρ χ γA BA) = γA / BA ∧
      ∀ n ∈ Ioo (0 : ℝ) 1, matsuyamaVarPsi G η β ρ χ n = γA / BA →
        n = matsuyamaVarNhat G η β ρ χ γA BA := by
  set a := ρ / (β * χ) with had
  have ha0 : 0 < a := by positivity
  have hanti := matsuyama_variety_psi_strictAnti hT hη hβ0 hβ1 hρ hχ
  have hcont : ContinuousOn (matsuyamaVarPsi G η β ρ χ) (Icc a 1) := by
    have hG := (matsuyama_G_differentiable hT).continuous
    have hG' := hT.G_contDiff.continuous_deriv le_rfl
    have h1 : Continuous fun n : ℝ => 1 - n := continuous_const.sub continuous_id
    unfold matsuyamaVarPsi
    exact ((hG.comp h1).sub ((continuous_const.mul (hG'.comp h1)).mul
      (continuous_id.add continuous_const))).continuousOn
  have hpsi1 : matsuyamaVarPsi G η β ρ χ 1 < 0 := by
    have hG0 := hT.G_deriv_pos 0 ⟨le_rfl, zero_le_one⟩
    have hc : 0 < 1 + (1 - β) * ρ / (β * χ) := by
      have : 0 ≤ (1 - β) * ρ / (β * χ) :=
        div_nonneg (mul_nonneg (by linarith) hρ.le) (by positivity)
      linarith
    simp only [matsuyamaVarPsi, sub_self, hT.G_zero, zero_sub, neg_lt_zero]
    positivity
  have hy : γA / BA ∈ Icc (matsuyamaVarPsi G η β ρ χ 1) (matsuyamaVarPsi G η β ρ χ a) :=
    ⟨by linarith [div_pos hγ hB], hroot.le⟩
  obtain ⟨n, hn, hψ⟩ := intermediate_value_Icc' hmin.le hcont hy
  have hna : n ≠ a := by rintro rfl; linarith
  have hn1 : n ≠ 1 := by rintro rfl; linarith [div_pos hγ hB]
  have hnI : n ∈ Ioo a 1 := ⟨lt_of_le_of_ne hn.1 (Ne.symm hna), lt_of_le_of_ne hn.2 hn1⟩
  have hn01 : n ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hnI.1], hnI.2⟩
  have hex : ∃ n, n ∈ Ioo (0 : ℝ) 1 ∧ matsuyamaVarPsi G η β ρ χ n = γA / BA := ⟨n, hn01, hψ⟩
  have huniq : ∀ m ∈ Ioo (0 : ℝ) 1, matsuyamaVarPsi G η β ρ χ m = γA / BA → m = n :=
    fun m hm hψm => hanti.injOn (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self hn01)
      (hψm.trans hψ.symm)
  have hch : matsuyamaVarNhat G η β ρ χ γA BA = n := by
    unfold matsuyamaVarNhat
    split_ifs
    exact huniq _ hex.choose_spec.1 hex.choose_spec.2
  rw [hch]
  exact ⟨hnI, hψ, huniq⟩

/-- The growth rate `g = χβn̂ − ρ` (Chapter 13's `(r* − ρ)/θ` with `θ = 1`, `r* = χβn̂`). -/
theorem matsuyama_variety_g_eq (β ρ χ n : ℝ) :
    labEquip_g χ 1 (β * n) ρ 1 = χ * β * n - ρ := by
  unfold labEquip_g labEquip_rstar; ring

/-- The key identity: `((1−β)/β)(κ − g/χ) = n + (1−β)ρ/(βχ)`, with `κ = β(2−β)n/(1−β)` and
`g = χβn − ρ`. -/
theorem matsuyama_variety_identity {β ρ χ n : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hχ : 0 < χ) :
    (1 - β) / β * (labEquip_kappa β n - labEquip_g χ 1 (β * n) ρ 1 / χ) =
      n + (1 - β) * ρ / (β * χ) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [matsuyama_variety_g_eq]
  unfold labEquip_kappa
  field_simp
  ring

/-- Acemoglu, Exercise 20.19, MS pp. 847–848: **an equilibrium with constant manufacturing
employment `n`**. The manufacturing block is Chapter 13's lab-equipment equilibrium with labour
`n` (machine price `1`, `x = n`, profit `βn`, net output `κ(n)N`, `Ṅ = χZ`, free entry, the
Euler equation `ċ^M/c^M = r − ρ`, TVC); `p` is the price of the manufactured good in food units;
the wage `B^AG'(1−n)` equals `p` times the marginal product `βN/(1−β)` of manufacturing labour
(13.13); the household splits spending as in (20.77); food consumption equals food output. -/
structure MatsuyamaVarietyEquilibrium (G : ℝ → ℝ) (η γA BA β χ ρ N0 nM : ℝ)
    (N cM Z r V p cA : ℝ → ℝ) : Prop where
  interior : nM ∈ Ioo (0 : ℝ) 1
  manufacturing : LabEquipEquilibrium χ 1 (β * nM) (labEquip_kappa β nM) ρ 1 N0 N cM Z r V
  price_pos : ∀ t, 0 ≤ t → 0 < p t
  wage : ∀ t, 0 ≤ t → BA * deriv G (1 - nM) = p t * (β / (1 - β) * N t)
  household : ∀ t, 0 ≤ t →
    MatsuyamaHouseholdChoice η γA (p t) (cA t + p t * cM t) (cA t) (cM t)
  clearA : ∀ t, 0 ≤ t → cA t = BA * G (1 - nM)

/-- The wage condition is the value of the marginal product of manufacturing labour: at
`x = n`, `∂Y^M/∂L^M = βN/(1−β)` (Chapter 13, (13.13)). -/
theorem matsuyama_variety_marginal_product {β N n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun l => labEquip_output β N n l) (β / (1 - β) * N) n :=
  equation_13_13 hn

variable {η γA BA β χ ρ N0 nM : ℝ} {N cM Z r V p cA : ℝ → ℝ}

/-- Acemoglu, Exercise 20.19: in an equilibrium with constant employment, positive growth
(`ρ < χβn`) and `ρ, χ > 0`, `0 < β < 1`, `N(0) > 0`, the manufacturing block grows at
`g = χβn − ρ` from `t = 0` (Chapter 13's `labEquip_equilibrium_unique`), and `ψ(n) = γ^A/B^A`. -/
theorem matsuyama_variety_psi_eq (hη : 0 < η) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) (hN0 : 0 < N0) (hB : 0 < BA)
    (hE : MatsuyamaVarietyEquilibrium G η γA BA β χ ρ N0 nM N cM Z r V p cA)
    (hgrow : ρ < χ * (β * nM)) :
    matsuyamaVarPsi G η β ρ χ nM = γA / BA ∧
      cM 0 = (labEquip_kappa β nM - labEquip_g χ 1 (β * nM) ρ 1 / χ) * N0 ∧
      ∀ t, 0 ≤ t → r t = χ * β * nM ∧ N t = N0 * Real.exp ((χ * β * nM - ρ) * t) ∧
        cM t = cM 0 * Real.exp ((χ * β * nM - ρ) * t) := by
  have hn := hE.interior
  have hprof : 0 < β * nM := mul_pos hβ0 hn.1
  have h1β : 0 < 1 - β := by linarith
  have hκ : labEquip_rstar χ 1 (β * nM) ≤ χ * labEquip_kappa β nM := by
    unfold labEquip_rstar labEquip_kappa
    rw [div_one, mul_div_assoc', le_div_iff₀ h1β]
    have : 0 < χ * β * nM := mul_pos (mul_pos hχ hβ0) hn.1
    nlinarith
  have hg : labEquip_g χ 1 (β * nM) ρ 1 < labEquip_rstar χ 1 (β * nM) := by
    unfold labEquip_g; rw [div_one]; linarith
  obtain ⟨hC0, hpath⟩ := (labEquip_equilibrium_unique hχ one_pos hprof hρ one_pos hN0
    (by linarith) hg hκ).2 N cM Z r V hE.manufacturing
  rw [matsuyama_variety_g_eq] at hC0 hpath
  refine ⟨?_, by rw [matsuyama_variety_g_eq]; exact hC0, fun t ht => ⟨?_, (hpath t ht).2.2.1,
    (hpath t ht).2.2.2.1⟩⟩
  · -- the static block at `t = 0`
    have hp := hE.price_pos 0 le_rfl
    obtain ⟨ha, hm, hb, _⟩ := hE.household 0 le_rfl
    have hfoc := ((equation_20_77 hη hp (by nlinarith)).mp (hE.household 0 le_rfl)).1
    rw [hE.clearA 0 le_rfl] at hfoc
    have hw := hE.wage 0 le_rfl
    have hN00 : N 0 = N0 := hE.manufacturing.init
    rw [hN00] at hw
    have hp0 : p 0 = BA * deriv G (1 - nM) * (1 - β) / (β * N0) := by
      rw [eq_div_iff (by positivity), hw]; field_simp
    rw [hp0, hC0] at hfoc
    have hid := matsuyama_variety_identity (ρ := ρ) (n := nM) hβ0 hβ1 hχ
    rw [matsuyama_variety_g_eq] at hid
    unfold matsuyamaVarPsi
    rw [eq_div_iff hB.ne', ← hid]
    have : η * (BA * deriv G (1 - nM) * (1 - β) / (β * N0)) *
        ((labEquip_kappa β nM - (χ * β * nM - ρ) / χ) * N0) =
        η * deriv G (1 - nM) * ((1 - β) / β * (labEquip_kappa β nM - (χ * β * nM - ρ) / χ)) *
          BA := by
      field_simp
    linarith
  · have := (hpath t ht).1
    rw [this]; unfold labEquip_rstar; ring

/-- Acemoglu, Exercise 20.19, MS pp. 847–848: **Matsuyama with expanding varieties**. Suppose
`η, χ, ρ, N(0), γ^A, B^A > 0`, `0 < β < 1`, `ρ/(βχ) < 1` and `γ^A/B^A < ψ(ρ/(βχ))`. Then
(1) an equilibrium with constant manufacturing employment `n̂ = ψ⁻¹(γ^A/B^A)` exists;
(2) every equilibrium with constant employment `n` and positive growth has `n = n̂`, the number of
varieties and manufacturing consumption grow at `g = χβn̂ − ρ > 0` from `t = 0`, the interest rate
is `χβn̂`, food output is constant at `B^AG(1−n̂)`, and the price of manufactures falls at
rate `g`. (Comparative statics in `B^A`: `matsuyama_variety_nhat_strictMono`,
`matsuyama_variety_growth_strictMono`.) -/
theorem exercise_20_19 (hT : MatsuyamaTechnology F G) (hη : 0 < η) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) (hN0 : 0 < N0) (hγ : 0 < γA) (hB : 0 < BA)
    (hmin : ρ / (β * χ) < 1) (hroot : γA / BA < matsuyamaVarPsi G η β ρ χ (ρ / (β * χ))) :
    (∃ N cM Z r V p cA : ℝ → ℝ, MatsuyamaVarietyEquilibrium G η γA BA β χ ρ N0
      (matsuyamaVarNhat G η β ρ χ γA BA) N cM Z r V p cA) ∧
    0 < χ * β * matsuyamaVarNhat G η β ρ χ γA BA - ρ ∧
    ∀ (n : ℝ) (N cM Z r V p cA : ℝ → ℝ),
      MatsuyamaVarietyEquilibrium G η γA BA β χ ρ N0 n N cM Z r V p cA → ρ < χ * (β * n) →
      n = matsuyamaVarNhat G η β ρ χ γA BA ∧ ∀ t, 0 ≤ t →
        r t = χ * β * n ∧ N t = N0 * Real.exp ((χ * β * n - ρ) * t) ∧
        cM t = cM 0 * Real.exp ((χ * β * n - ρ) * t) ∧ cA t = BA * G (1 - n) ∧
        p t = p 0 * Real.exp (-((χ * β * n - ρ) * t)) := by
  obtain ⟨hnI, hψ, huniq⟩ := matsuyama_variety_nhat_spec hT hη hβ0 hβ1 hρ hχ hγ hB hmin hroot
  set nh := matsuyamaVarNhat G η β ρ χ γA BA
  have hn01 : nh ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by positivity) hnI.1, hnI.2⟩
  have hgrow : ρ < χ * (β * nh) := (matsuyama_variety_threshold hβ0 hχ).mp hnI.1
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, by nlinarith, fun n N cM Z r V p cA hE hgr => ?_⟩
  · -- existence: Chapter 13's balanced path with labour `n̂`, plus the agricultural block
    set g := labEquip_g χ 1 (β * nh) ρ 1 with hgd
    have hgeq : g = χ * β * nh - ρ := matsuyama_variety_g_eq β ρ χ nh
    have hprof : 0 < β * nh := mul_pos hβ0 hn01.1
    have hg0 : 0 ≤ g := by rw [hgeq]; nlinarith
    have hg : g < labEquip_rstar χ 1 (β * nh) := by
      rw [hgeq]; unfold labEquip_rstar; rw [div_one]; nlinarith
    have hκ : g < χ * labEquip_kappa β nh := by
      have : labEquip_rstar χ 1 (β * nh) ≤ χ * labEquip_kappa β nh := by
        unfold labEquip_rstar labEquip_kappa
        rw [div_one, mul_div_assoc', le_div_iff₀ h1β]
        have : 0 < χ * β * nh := mul_pos (mul_pos hχ hβ0) hn01.1
        nlinarith
      linarith
    have hM := labEquip_bgp_equilibrium hχ one_pos hprof hN0 hg0 hg hκ
    have hc : 0 < labEquip_kappa β nh - g / χ := by
      rw [sub_pos, div_lt_iff₀ hχ]; linarith
    have hGd := hT.G_deriv_pos (1 - nh) (matsuyama_one_sub_mem (Ioo_subset_Icc_self hn01))
    set Nf : ℝ → ℝ := fun t => N0 * Real.exp (g * t) with hNf
    have hNpos : ∀ t, 0 < Nf t := fun t => by positivity
    set pf : ℝ → ℝ := fun t => BA * deriv G (1 - nh) * (1 - β) / (β * Nf t) with hpf
    have hppos : ∀ t, 0 < pf t := fun t => by have := hNpos t; simp only [hpf]; positivity
    refine ⟨Nf, fun t => (labEquip_kappa β nh - g / χ) * N0 * Real.exp (g * t),
      fun t => g / χ * N0 * Real.exp (g * t), fun _ => labEquip_rstar χ 1 (β * nh),
      fun _ => 1 / χ, pf, fun _ => BA * G (1 - nh), hn01, hM, fun t _ => hppos t,
      fun t _ => ?_, fun t _ => ?_, fun _ _ => rfl⟩
    · simp only [hpf]; have := (hNpos t).ne'; field_simp
    · have hpc : pf t * ((labEquip_kappa β nh - g / χ) * N0 * Real.exp (g * t)) =
          BA * deriv G (1 - nh) * ((1 - β) / β * (labEquip_kappa β nh - g / χ)) := by
        simp only [hpf, hNf]; have := (Real.exp_pos (g * t)).ne'; field_simp
      have hfoc : BA * G (1 - nh) =
          γA + η * pf t * ((labEquip_kappa β nh - g / χ) * N0 * Real.exp (g * t)) := by
        rw [mul_assoc η, hpc, hgd, matsuyama_variety_identity hβ0 hβ1 hχ]
        unfold matsuyamaVarPsi at hψ
        rw [eq_div_iff hB.ne'] at hψ
        linarith
      have hpm : 0 < pf t * ((labEquip_kappa β nh - g / χ) * N0 * Real.exp (g * t)) := by
        have := hppos t; positivity
      exact (equation_20_77 hη (hppos t) (by nlinarith)).mpr ⟨hfoc, rfl⟩
  · obtain ⟨hψn, hC0, hpath⟩ := matsuyama_variety_psi_eq hη hβ0 hβ1 hρ hχ hN0 hB hE hgr
    have hn := huniq n hE.interior hψn
    refine ⟨hn, fun t ht => ⟨(hpath t ht).1, (hpath t ht).2.1, (hpath t ht).2.2,
      hE.clearA t ht, ?_⟩⟩
    have hw0 := hE.wage 0 le_rfl
    have hwt := hE.wage t ht
    have hN0' : N 0 = N0 := hE.manufacturing.init
    rw [(hpath t ht).2.1] at hwt
    rw [hN0'] at hw0
    have hp0 := hE.price_pos 0 le_rfl
    have hpt := hE.price_pos t ht
    have he := Real.exp_pos ((χ * β * n - ρ) * t)
    have hβ' : 0 < β / (1 - β) := div_pos hβ0 h1β
    -- `p(t)N(t) = p(0)N(0)`
    have hkey : p t * Real.exp ((χ * β * n - ρ) * t) = p 0 := by
      have : p t * (β / (1 - β) * (N0 * Real.exp ((χ * β * n - ρ) * t))) =
          p 0 * (β / (1 - β) * N0) := by rw [← hwt, ← hw0]
      have h2 : (β / (1 - β) * N0) * (p t * Real.exp ((χ * β * n - ρ) * t) - p 0) = 0 := by
        linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (by positivity)
      · linarith
    rw [Real.exp_neg, ← hkey]
    field_simp

/-- Acemoglu, Exercise 20.19: **`n̂` is strictly increasing in `B^A`** (on the set of `B^A > 0`
with `γ^A/B^A < ψ(ρ/(βχ))`). -/
theorem matsuyama_variety_nhat_strictMono (hT : MatsuyamaTechnology F G) {η β ρ χ γA : ℝ}
    (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) (hγ : 0 < γA)
    (hmin : ρ / (β * χ) < 1) :
    StrictMonoOn (fun B => matsuyamaVarNhat G η β ρ χ γA B)
      {B | 0 < B ∧ γA / B < matsuyamaVarPsi G η β ρ χ (ρ / (β * χ))} := by
  intro B1 hB1 B2 hB2 hlt
  obtain ⟨hn1, hψ1, _⟩ := matsuyama_variety_nhat_spec hT hη hβ0 hβ1 hρ hχ hγ hB1.1 hmin hB1.2
  obtain ⟨hn2, hψ2, _⟩ := matsuyama_variety_nhat_spec hT hη hβ0 hβ1 hρ hχ hγ hB2.1 hmin hB2.2
  have ha : 0 < ρ / (β * χ) := by positivity
  have m1 : matsuyamaVarNhat G η β ρ χ γA B1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hn1.1], hn1.2.le⟩
  have m2 : matsuyamaVarNhat G η β ρ χ γA B2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hn2.1], hn2.2.le⟩
  by_contra hle
  push Not at hle
  have hanti := (matsuyama_variety_psi_strictAnti hT hη hβ0 hβ1 hρ hχ).antitoneOn m2 m1 hle
  rw [hψ1, hψ2] at hanti
  have : γA / B2 < γA / B1 := div_lt_div_of_pos_left hγ hB1.1 hlt
  linarith

/-- Acemoglu, Exercise 20.19: **the growth rate `χβn̂ − ρ` is strictly increasing in `B^A`**. -/
theorem matsuyama_variety_growth_strictMono (hT : MatsuyamaTechnology F G) {η β ρ χ γA : ℝ}
    (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (hχ : 0 < χ) (hγ : 0 < γA)
    (hmin : ρ / (β * χ) < 1) :
    StrictMonoOn (fun B => χ * β * matsuyamaVarNhat G η β ρ χ γA B - ρ)
      {B | 0 < B ∧ γA / B < matsuyamaVarPsi G η β ρ χ (ρ / (β * χ))} := by
  intro B1 hB1 B2 hB2 hlt
  have := matsuyama_variety_nhat_strictMono hT hη hβ0 hβ1 hρ hχ hγ hmin hB1 hB2 hlt
  simp only at this ⊢
  have hcb : 0 < χ * β := mul_pos hχ hβ0
  nlinarith

/-- Non-vacuity of `exercise_20_19`: `G = x − x²/4`, `η = 1`, `β = 1/2`, `ρ = 1/10`, `χ = 1`,
`γ^A = 1/10`, `B^A = 1`: `ρ/(βχ) = 1/5 < 1` and `γ^A/B^A = 1/10 < ψ(1/5) = 23/50`. -/
theorem exercise_20_19_instance :
    (1 / 10 : ℝ) / (1 / 2 * 1) < 1 ∧
      (1 / 10 : ℝ) / 1 <
        matsuyamaVarPsi (fun y : ℝ => y - y ^ 2 / 4) 1 (1 / 2) (1 / 10) 1
          ((1 / 10) / (1 / 2 * 1)) := by
  refine ⟨by norm_num, ?_⟩
  unfold matsuyamaVarPsi
  rw [matsuyama_example_deriv]
  norm_num

end MatsuyamaVarietySection

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Services and manufacturing: Stone–Geary demand with different capital intensities

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.17 (MS p. 847). Consumption
aggregator `c = (c^S + γ^S)^{η^S}(c^M)^{η^M}`; both sectors Cobb–Douglas,
`Y^j = A K_j^{α_j} L_j^{1−α_j}` with the same Hicks-neutral technology `A`, manufacturing more
capital-intensive (`α^S < α^M`); closed economy, so services output is services consumption.

* Factor markets (`ServicesManufFOC`): with common `r`, `w`, `k_j = (α_j/(1−α_j))(w/r)`
  (`servicesManuf_k_eq`), and the relative price of services depends on `w/r` only (the common
  `A` cancels): `p^S/p^M = Π(w/r)` (`servicesManuf_relative_price`), with
  `Π(ω) = C ω^{α^M−α^S}` (`servicesManuf_relPrice_eq`) strictly increasing
  (`servicesManuf_relPrice_strictMono`). The factor-market conditions are consistent
  (`servicesManuf_foc_exists`).
* Exercise 20.17, relative price: whenever `p^M A/r` rises over time (e.g. a constant interest
  rate, as on a constant growth path, with `A` growing; manufacturing the numeraire), `w/r` and
  the relative price of services rise strictly (`exercise_20_17_relative_price`; instance
  `exercise_20_17_instance`).
* Demand: the household's choice is characterised by `c^S + γ^S = (η^S/η^M)(p^M/p^S)c^M` with the
  budget binding (`servicesManuf_demand`, reduced to (20.77) of the Matsuyama module).
* Employment: `L^S/L^M = ((1−α^S)/(1−α^M))((η^S/η^M)c^M/Y^M − (p^S/p^M)γ^S/Y^M)`
  (`exercise_20_17_employment_ratio`). With `γ^S > 0`, a non-decreasing consumption share of
  manufacturing output and `(p^S/p^M)/Y^M` falling, the employment share of services rises
  strictly (`exercise_20_17_employment`); with `γ^S = 0` the ratio is a constant multiple of the
  consumption share (`servicesManuf_employment_gammaS_zero`), so the Stone–Geary term drives the
  reallocation.
* The last question: `c^M` grows faster than `c^S + γ^S` whenever the relative price of services
  rises, and with `γ^S = 0` faster than `c^S` (`exercise_20_17_consumption`): yes, it is possible.
* Not formalised: existence of the full dynamic equilibrium path (capital accumulation from
  manufacturing output, Euler equation).
-/

namespace Acemoglu.StructuralChange

open Set

section ServicesManufStatic

/-- Acemoglu, Exercise 20.17, MS p. 847: competitive factor markets with Cobb–Douglas sectors
`Y^j = A K_j^{α_j}L_j^{1−α_j}` (capital–labour ratios `k_j`, prices `p_j`, common rental rate `r`
and wage `w`): `r = p_jAα_jk_j^{α_j−1}` and `w = p_jA(1−α_j)k_j^{α_j}` for `j = S, M`. -/
structure ServicesManufFOC (αS αM A r w pS pM kS kM : ℝ) : Prop where
  A_pos : 0 < A
  r_pos : 0 < r
  w_pos : 0 < w
  pS_pos : 0 < pS
  pM_pos : 0 < pM
  kS_pos : 0 < kS
  kM_pos : 0 < kM
  rS : r = pS * A * αS * kS ^ (αS - 1)
  wS : w = pS * A * (1 - αS) * kS ^ αS
  rM : r = pM * A * αM * kM ^ (αM - 1)
  wM : w = pM * A * (1 - αM) * kM ^ αM

/-- `k^α = k^{α−1}k` for `k > 0`. -/
theorem servicesManuf_rpow_split {k : ℝ} (hk : 0 < k) (α : ℝ) : k ^ α = k ^ (α - 1) * k := by
  rw [Real.rpow_sub_one hk.ne']; field_simp

/-- One sector's factor-market conditions give `k = (α/(1−α))(w/r)`. -/
theorem servicesManuf_k_eq {α p A k r w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k)
    (hr0 : 0 < r) (hr : r = p * A * α * k ^ (α - 1)) (hw : w = p * A * (1 - α) * k ^ α) :
    k = α / (1 - α) * (w / r) := by
  have h1α : (1 - α) ≠ 0 := by linarith
  have hX : p * A * k ^ (α - 1) ≠ 0 := by
    intro h
    rw [show p * A * α * k ^ (α - 1) = (p * A * k ^ (α - 1)) * α by ring, h, zero_mul] at hr
    linarith
  have hpA : p * A ≠ 0 := left_ne_zero_of_mul hX
  rw [hw, hr, servicesManuf_rpow_split hk α]
  field_simp
  exact (div_self hpA).symm

/-- One sector's rental condition gives `pA = rk^{1−α}/α`. -/
theorem servicesManuf_pA_eq {α p A k r : ℝ} (hα0 : 0 < α) (hk : 0 < k)
    (hr : r = p * A * α * k ^ (α - 1)) : p * A = r * k ^ (1 - α) / α := by
  have h1 : k ^ (α - 1) * k ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hk, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
  have h2 : p * A * α * k ^ (α - 1) * k ^ (1 - α) = p * A * α := by rw [mul_assoc, h1, mul_one]
  rw [hr, h2]
  field_simp

/-- Acemoglu, Exercise 20.17: the relative price of services as a function of the factor-price
ratio `ω = w/r`: `Π(ω) = (α^M/α^S)(α^Sω/(1−α^S))^{1−α^S}/(α^Mω/(1−α^M))^{1−α^M}`. -/
noncomputable def servicesManufRelPrice (αS αM ω : ℝ) : ℝ :=
  αM / αS * (αS / (1 - αS) * ω) ^ (1 - αS) / (αM / (1 - αM) * ω) ^ (1 - αM)

/-- The constant `C` of `Π(ω) = Cω^{α^M−α^S}`. -/
noncomputable def servicesManufRelPriceConst (αS αM : ℝ) : ℝ :=
  αM / αS * (αS / (1 - αS)) ^ (1 - αS) / (αM / (1 - αM)) ^ (1 - αM)

/-- Acemoglu, Exercise 20.17: **the relative price of services depends only on `w/r`**. Under the
factor-market conditions (common Hicks-neutral `A`, `0 < α^S, α^M < 1`),
`p^S/p^M = Π(w/r)`. -/
theorem servicesManuf_relative_price {αS αM A r w pS pM kS kM : ℝ} (hαS0 : 0 < αS)
    (hαS1 : αS < 1) (hαM0 : 0 < αM) (hαM1 : αM < 1)
    (h : ServicesManufFOC αS αM A r w pS pM kS kM) :
    pS / pM = servicesManufRelPrice αS αM (w / r) := by
  have hk1 := servicesManuf_k_eq hαS0 hαS1 h.kS_pos h.r_pos h.rS h.wS
  have hk2 := servicesManuf_k_eq hαM0 hαM1 h.kM_pos h.r_pos h.rM h.wM
  have e1 := servicesManuf_pA_eq hαS0 h.kS_pos h.rS
  have e2 := servicesManuf_pA_eq hαM0 h.kM_pos h.rM
  have hA := h.A_pos
  have hpM := h.pM_pos
  have hr := h.r_pos
  have hkS := Real.rpow_pos_of_pos h.kS_pos (1 - αS)
  have hkM := Real.rpow_pos_of_pos h.kM_pos (1 - αM)
  unfold servicesManufRelPrice
  rw [← hk1, ← hk2]
  calc pS / pM = (pS * A) / (pM * A) := by field_simp
    _ = (r * kS ^ (1 - αS) / αS) / (r * kM ^ (1 - αM) / αM) := by rw [e1, e2]
    _ = αM / αS * kS ^ (1 - αS) / kM ^ (1 - αM) := by field_simp

/-- `Π(ω) = Cω^{α^M−α^S}` for `ω > 0`. -/
theorem servicesManuf_relPrice_eq {αS αM ω : ℝ} (hαS0 : 0 < αS) (hαS1 : αS < 1) (hαM0 : 0 < αM)
    (hαM1 : αM < 1) (hω : 0 < ω) :
    servicesManufRelPrice αS αM ω = servicesManufRelPriceConst αS αM * ω ^ (αM - αS) := by
  have h1 : 0 < αS / (1 - αS) := div_pos hαS0 (by linarith)
  have h2 : 0 < αM / (1 - αM) := div_pos hαM0 (by linarith)
  have p1 := Real.rpow_pos_of_pos h2 (1 - αM)
  have p2 := Real.rpow_pos_of_pos hω (1 - αM)
  unfold servicesManufRelPrice servicesManufRelPriceConst
  rw [Real.mul_rpow h1.le hω.le, Real.mul_rpow h2.le hω.le,
    show αM - αS = (1 - αS) - (1 - αM) by ring, Real.rpow_sub hω (1 - αS) (1 - αM)]
  set u := (αS / (1 - αS)) ^ (1 - αS)
  set v := (αM / (1 - αM)) ^ (1 - αM)
  set x := ω ^ (1 - αS)
  set y := ω ^ (1 - αM)
  clear_value u v x y
  field_simp

theorem servicesManuf_relPriceConst_pos {αS αM : ℝ} (hαS0 : 0 < αS) (hαS1 : αS < 1)
    (hαM0 : 0 < αM) (hαM1 : αM < 1) : 0 < servicesManufRelPriceConst αS αM := by
  have h1 : 0 < αS / (1 - αS) := div_pos hαS0 (by linarith)
  have h2 : 0 < αM / (1 - αM) := div_pos hαM0 (by linarith)
  unfold servicesManufRelPriceConst
  have := Real.rpow_pos_of_pos h1 (1 - αS)
  have := Real.rpow_pos_of_pos h2 (1 - αM)
  positivity

/-- Acemoglu, Exercise 20.17: **`Π` is strictly increasing** when manufacturing is more
capital-intensive, `α^S < α^M`: a higher wage–rental ratio raises the cost of the labour-intensive
good. -/
theorem servicesManuf_relPrice_strictMono {αS αM : ℝ} (hαS0 : 0 < αS) (hlt : αS < αM)
    (hαM1 : αM < 1) : StrictMonoOn (servicesManufRelPrice αS αM) (Ioi 0) := by
  have hαS1 : αS < 1 := by linarith
  have hαM0 : 0 < αM := by linarith
  intro a ha b hb hab
  rw [servicesManuf_relPrice_eq hαS0 hαS1 hαM0 hαM1 ha,
    servicesManuf_relPrice_eq hαS0 hαS1 hαM0 hαM1 hb]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt ha) hab (by linarith))
    (servicesManuf_relPriceConst_pos hαS0 hαS1 hαM0 hαM1)

/-- One sector's factor-market conditions can always be met: given `A, r, w > 0`, take
`k = (α/(1−α))(w/r)` and `p = rk^{1−α}/(Aα)`. -/
theorem servicesManuf_sector_exists {α A r w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hr : 0 < r) (hw : 0 < w) :
    0 < α / (1 - α) * (w / r) ∧
      0 < r * (α / (1 - α) * (w / r)) ^ (1 - α) / (A * α) ∧
      r = r * (α / (1 - α) * (w / r)) ^ (1 - α) / (A * α) * A * α *
        (α / (1 - α) * (w / r)) ^ (α - 1) ∧
      w = r * (α / (1 - α) * (w / r)) ^ (1 - α) / (A * α) * A * (1 - α) *
        (α / (1 - α) * (w / r)) ^ α := by
  have h1α : 0 < 1 - α := by linarith
  set k := α / (1 - α) * (w / r) with hkd
  have hk : 0 < k := by positivity
  have hk1 : k ^ (1 - α) * k ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hk, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
  have hk2 : k ^ (1 - α) * k ^ α = k := by
    rw [← Real.rpow_add hk, show 1 - α + α = 1 by ring, Real.rpow_one]
  have hkp := Real.rpow_pos_of_pos hk (1 - α)
  refine ⟨hk, by positivity, ?_, ?_⟩
  · calc r = r * (k ^ (1 - α) * k ^ (α - 1)) := by rw [hk1, mul_one]
      _ = _ := by field_simp
  · calc w = r * (1 - α) / α * k := by rw [hkd]; field_simp
      _ = r * (1 - α) / α * (k ^ (1 - α) * k ^ α) := by rw [hk2]
      _ = _ := by field_simp

/-- Non-vacuity of `ServicesManufFOC`: for any `A, r, w > 0` and `0 < α^S, α^M < 1` the
factor-market conditions have a solution. -/
theorem servicesManuf_foc_exists {αS αM A r w : ℝ} (hαS0 : 0 < αS) (hαS1 : αS < 1)
    (hαM0 : 0 < αM) (hαM1 : αM < 1) (hA : 0 < A) (hr : 0 < r) (hw : 0 < w) :
    ∃ pS pM kS kM, ServicesManufFOC αS αM A r w pS pM kS kM := by
  obtain ⟨a1, a2, a3, a4⟩ := servicesManuf_sector_exists hαS0 hαS1 hA hr hw
  obtain ⟨b1, b2, b3, b4⟩ := servicesManuf_sector_exists hαM0 hαM1 hA hr hw
  exact ⟨_, _, _, _, ⟨hA, hr, hw, a2, b2, a1, b1, a3, a4, b3, b4⟩⟩

end ServicesManufStatic

section ServicesManufDynamics

/-- Acemoglu, Exercise 20.17, MS p. 847: **the relative price of services rises**. Along any path
satisfying the factor-market conditions at each date of `S`, if `p^M A/r` is strictly increasing
on `S` (for instance a constant interest rate with growing `A`, the manufactured good being the
numeraire), then the capital–labour ratio in manufacturing, the wage–rental ratio `w/r` and the
relative price of services `p^S/p^M` are all strictly increasing on `S` (`α^S < α^M`). -/
theorem exercise_20_17_relative_price {αS αM : ℝ} (hαS0 : 0 < αS) (hlt : αS < αM)
    (hαM1 : αM < 1) {S : Set ℝ} {A r w pS pM kS kM : ℝ → ℝ}
    (hF : ∀ t ∈ S, ServicesManufFOC αS αM (A t) (r t) (w t) (pS t) (pM t) (kS t) (kM t))
    (hq : StrictMonoOn (fun t => pM t * A t / r t) S) :
    StrictMonoOn kM S ∧ StrictMonoOn (fun t => w t / r t) S ∧
      StrictMonoOn (fun t => pS t / pM t) S := by
  have hαS1 : αS < 1 := by linarith
  have hαM0 : 0 < αM := by linarith
  -- `k_M^{α^M−1} = 1/(α^M q)` with `q = p^M A/r`
  have hkq : ∀ t ∈ S, kM t ^ (αM - 1) = 1 / (αM * (pM t * A t / r t)) := by
    intro t ht
    have h := hF t ht
    have hp := h.pM_pos
    have hA := h.A_pos
    have hkz := Real.rpow_pos_of_pos h.kM_pos (αM - 1)
    rw [h.rM]
    set z := kM t ^ (αM - 1)
    field_simp
  have hkM : StrictMonoOn kM S := by
    intro t₁ h1 t₂ h2 hlt12
    have hq12 := hq h1 h2 hlt12
    simp only at hq12
    have hq1 : 0 < pM t₁ * A t₁ / r t₁ := by
      have := hF t₁ h1; have := this.pM_pos; have := (hF t₁ h1).A_pos
      have := (hF t₁ h1).r_pos; positivity
    have hpow : kM t₂ ^ (αM - 1) < kM t₁ ^ (αM - 1) := by
      rw [hkq t₁ h1, hkq t₂ h2]
      exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hq12 hαM0)
    by_contra hle
    push Not at hle
    have := Real.rpow_le_rpow_of_nonpos (hF t₂ h2).kM_pos hle (by linarith : αM - 1 ≤ 0)
    linarith
  have hω : StrictMonoOn (fun t => w t / r t) S := by
    intro t₁ h1 t₂ h2 hlt12
    have e1 := servicesManuf_k_eq hαM0 hαM1 (hF t₁ h1).kM_pos (hF t₁ h1).r_pos (hF t₁ h1).rM
      (hF t₁ h1).wM
    have e2 := servicesManuf_k_eq hαM0 hαM1 (hF t₂ h2).kM_pos (hF t₂ h2).r_pos (hF t₂ h2).rM
      (hF t₂ h2).wM
    have hk := hkM h1 h2 hlt12
    rw [e1, e2] at hk
    have hc : 0 < αM / (1 - αM) := div_pos hαM0 (by linarith)
    exact lt_of_mul_lt_mul_left hk hc.le
  refine ⟨hkM, hω, fun t₁ h1 t₂ h2 hlt12 => ?_⟩
  simp only
  rw [servicesManuf_relative_price hαS0 hαS1 hαM0 hαM1 (hF t₁ h1),
    servicesManuf_relative_price hαS0 hαS1 hαM0 hαM1 (hF t₂ h2)]
  have p1 : 0 < w t₁ / r t₁ := div_pos (hF t₁ h1).w_pos (hF t₁ h1).r_pos
  have p2 : 0 < w t₂ / r t₂ := div_pos (hF t₂ h2).w_pos (hF t₂ h2).r_pos
  exact servicesManuf_relPrice_strictMono hαS0 hlt hαM1 p1 p2 (hω h1 h2 hlt12)

/-- Non-vacuity of `exercise_20_17_relative_price`: with `α^S = 1/3`, `α^M = 1/2`, `A = r = 1` and
`w(t) = e^t`, the factor-market conditions hold at every date (prices from
`servicesManuf_sector_exists`) and `p^M A/r` is strictly increasing. -/
theorem exercise_20_17_instance :
    ∃ A r w pS pM kS kM : ℝ → ℝ,
      (∀ t, ServicesManufFOC (1 / 3) (1 / 2) (A t) (r t) (w t) (pS t) (pM t) (kS t) (kM t)) ∧
      StrictMonoOn (fun t => pM t * A t / r t) univ := by
  have hS := fun t : ℝ => servicesManuf_sector_exists (α := 1 / 3) (A := 1) (r := 1)
    (w := Real.exp t) (by norm_num) (by norm_num) one_pos one_pos (Real.exp_pos t)
  have hM := fun t : ℝ => servicesManuf_sector_exists (α := 1 / 2) (A := 1) (r := 1)
    (w := Real.exp t) (by norm_num) (by norm_num) one_pos one_pos (Real.exp_pos t)
  refine ⟨fun _ => 1, fun _ => 1, fun t => Real.exp t, _, _, _, _, fun t =>
    ⟨one_pos, one_pos, Real.exp_pos t, (hS t).2.1, (hM t).2.1, (hS t).1, (hM t).1, (hS t).2.2.1,
      (hS t).2.2.2, (hM t).2.2.1, (hM t).2.2.2⟩, ?_⟩
  intro a _ b _ hab
  simp only [mul_one, div_one, one_mul]
  have hk : (1 / 2 : ℝ) / (1 - 1 / 2) * Real.exp a < 1 / 2 / (1 - 1 / 2) * Real.exp b := by
    norm_num; exact hab
  have ha : 0 < (1 / 2 : ℝ) / (1 - 1 / 2) * Real.exp a := by positivity
  have := Real.rpow_lt_rpow ha.le hk (by norm_num : (0 : ℝ) < 1 - 1 / 2)
  exact div_lt_div_of_pos_right this (by norm_num)

end ServicesManufDynamics

section ServicesManufDemand

/-- Acemoglu, Exercise 20.17, MS p. 847: the household's choice of `(c^S, c^M)` at one date:
feasible (`c^S > −γ^S`, `c^M > 0`, `p^Sc^S + p^Mc^M ≤ I`) and maximising
`(c^S + γ^S)^{η^S}(c^M)^{η^M}` over the feasible set. -/
def ServicesManufChoice (ηS ηM γS pS pM I cS cM : ℝ) : Prop :=
  -γS < cS ∧ 0 < cM ∧ pS * cS + pM * cM ≤ I ∧
    ∀ s m, -γS < s → 0 < m → pS * s + pM * m ≤ I →
      (s + γS) ^ ηS * m ^ ηM ≤ (cS + γS) ^ ηS * cM ^ ηM

/-- `x^{η^S}y^{η^M} = (x^{η^S/η^M}y)^{η^M}` for `x, y > 0`. -/
theorem servicesManuf_util_pow {ηS ηM x y : ℝ} (hηM : 0 < ηM) (hx : 0 < x) (hy : 0 < y) :
    x ^ ηS * y ^ ηM = (x ^ (ηS / ηM) * y) ^ ηM := by
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hx _).le hy.le, ← Real.rpow_mul hx.le,
    div_mul_cancel₀ _ hηM.ne']

/-- Acemoglu, Exercise 20.17, MS p. 847: **the Stone–Geary demand**. With `η^S, η^M, p^S, p^M > 0`
and `I > −p^Sγ^S`, the bundle is the household's choice iff
`c^S + γ^S = (η^S/η^M)(p^M/p^S)c^M` and the budget binds. (Proof: an increasing transform turns
the problem into (20.77) with subsistence `−γ^S`, weight `η^S/η^M`, price `p^M/p^S`.) -/
theorem servicesManuf_demand {ηS ηM γS pS pM I cS cM : ℝ} (hηS : 0 < ηS) (hηM : 0 < ηM)
    (hpS : 0 < pS) (hpM : 0 < pM) (hI : -(pS * γS) < I) :
    ServicesManufChoice ηS ηM γS pS pM I cS cM ↔
      cS + γS = ηS / ηM * (pM / pS) * cM ∧ pS * cS + pM * cM = I := by
  have hbud : ∀ s m, pS * s + pM * m ≤ I ↔ s + pM / pS * m ≤ I / pS := by
    intro s m
    rw [le_div_iff₀ hpS]
    constructor <;> intro h
    · have : (s + pM / pS * m) * pS = pS * s + pM * m := by field_simp
      linarith
    · have : (s + pM / pS * m) * pS = pS * s + pM * m := by field_simp
      linarith
  have hequiv : ServicesManufChoice ηS ηM γS pS pM I cS cM ↔
      MatsuyamaHouseholdChoice (ηS / ηM) (-γS) (pM / pS) (I / pS) cS cM := by
    unfold ServicesManufChoice MatsuyamaHouseholdChoice
    simp only [sub_neg_eq_add]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, (hbud cS cM).mp h3, fun s m hs hm hb => ?_⟩
      have := h4 s m hs hm ((hbud s m).mpr hb)
      have hs' : 0 < s + γS := by linarith
      have hc' : 0 < cS + γS := by linarith
      have q1 := Real.rpow_pos_of_pos hs' (ηS / ηM)
      have q2 := Real.rpow_pos_of_pos hc' (ηS / ηM)
      rw [servicesManuf_util_pow hηM hs' hm, servicesManuf_util_pow hηM hc' h2] at this
      exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) hηM).mp this
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, (hbud cS cM).mpr h3, fun s m hs hm hb => ?_⟩
      have := h4 s m hs hm ((hbud s m).mp hb)
      have hs' : 0 < s + γS := by linarith
      have hc' : 0 < cS + γS := by linarith
      have q1 := Real.rpow_pos_of_pos hs' (ηS / ηM)
      rw [servicesManuf_util_pow hηM hs' hm, servicesManuf_util_pow hηM hc' h2]
      exact Real.rpow_le_rpow (by positivity) this hηM.le
  rw [hequiv, equation_20_77 (div_pos hηS hηM) (div_pos hpM hpS)
    (by rw [lt_div_iff₀ hpS]; linarith)]
  have key : (cS + pM / pS * cM) * pS = pS * cS + pM * cM := by field_simp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; ring, ?_⟩
    rw [eq_div_iff hpS.ne'] at h2
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rw [eq_div_iff hpS.ne']
    linarith

end ServicesManufDemand

section ServicesManufEmployment

/-- Cobb–Douglas labour share: `w = pA(1−α)k^α` and `Y = Ak^αL` give `wL = (1−α)pY`. -/
theorem servicesManuf_labour_share {α p A k L w Y : ℝ} (hw : w = p * A * (1 - α) * k ^ α)
    (hY : Y = A * k ^ α * L) : w * L = (1 - α) * p * Y := by
  rw [hw, hY]; ring

/-- Acemoglu, Exercise 20.17: **relative employment**. With labour shares `wL^j = (1−α_j)p_jY^j`,
services output equal to services consumption, and the demand
`c^S + γ^S = (η^S/η^M)(p^M/p^S)c^M`,
`L^S/L^M = ((1−α^S)/(1−α^M))((η^S/η^M)(c^M/Y^M) − (p^S/p^M)γ^S/Y^M)`. -/
theorem exercise_20_17_employment_ratio {αS αM ηS ηM γS w pS pM LS LM YS YM cS cM : ℝ}
    (hαM1 : αM < 1) (hw : 0 < w) (hpS : 0 < pS) (hpM : 0 < pM) (hYM : 0 < YM)
    (hS : w * LS = (1 - αS) * pS * YS) (hM : w * LM = (1 - αM) * pM * YM) (hYS : YS = cS)
    (hdem : cS + γS = ηS / ηM * (pM / pS) * cM) :
    LS / LM = (1 - αS) / (1 - αM) * (ηS / ηM * (cM / YM) - pS / pM * γS / YM) := by
  have h1α : (1 - αM) ≠ 0 := by linarith
  have hcS : cS = ηS / ηM * (pM / pS) * cM - γS := by linarith
  have hLS : LS = (1 - αS) * pS * YS / w := by rw [eq_div_iff hw.ne']; linarith
  have hLM' : LM = (1 - αM) * pM * YM / w := by rw [eq_div_iff hw.ne']; linarith
  rw [hLS, hLM', hYS, hcS]
  field_simp

/-- With `γ^S = 0` the employment ratio is `((1−α^S)/(1−α^M))(η^S/η^M)(c^M/Y^M)`: it moves only
with the consumption share of manufacturing output (no reallocation from the relative price
alone in this Cobb–Douglas economy). -/
theorem servicesManuf_employment_gammaS_zero {αS αM ηS ηM w pS pM LS LM YS YM cS cM : ℝ}
    (hαM1 : αM < 1) (hw : 0 < w) (hpS : 0 < pS) (hpM : 0 < pM) (hYM : 0 < YM)
    (hS : w * LS = (1 - αS) * pS * YS) (hM : w * LM = (1 - αM) * pM * YM) (hYS : YS = cS)
    (hdem : cS + 0 = ηS / ηM * (pM / pS) * cM) :
    LS / LM = (1 - αS) / (1 - αM) * (ηS / ηM) * (cM / YM) := by
  rw [exercise_20_17_employment_ratio hαM1 hw hpS hpM hYM hS hM hYS hdem]
  ring

/-- Acemoglu, Exercise 20.17, MS p. 847: **the employment share of services rises**. Suppose at
every date of `S` relative employment is given by `exercise_20_17_employment_ratio`'s formula,
`L^S, L^M > 0`, `γ^S > 0`, `α^S < α^M < 1`, `η^S, η^M > 0`; the consumption share of
manufacturing output `c^M/Y^M` is non-decreasing and `(p^S/p^M)/Y^M` is strictly decreasing on `S`
(manufacturing output outgrows the relative price of services). Then `L^S/L^M` and the employment
share `L^S/(L^S + L^M)` of services are strictly increasing on `S`. -/
theorem exercise_20_17_employment {αS αM ηS ηM γS : ℝ} (hαS : αS < αM) (hαM1 : αM < 1)
    (hηS : 0 < ηS) (hηM : 0 < ηM) (hγS : 0 < γS) {S : Set ℝ} {pS pM LS LM YM cM : ℝ → ℝ}
    (hpos : ∀ t ∈ S, 0 < LS t ∧ 0 < LM t)
    (hratio : ∀ t ∈ S, LS t / LM t = (1 - αS) / (1 - αM) *
      (ηS / ηM * (cM t / YM t) - pS t / pM t * γS / YM t))
    (hcons : MonotoneOn (fun t => cM t / YM t) S)
    (hprice : StrictAntiOn (fun t => pS t / pM t / YM t) S) :
    StrictMonoOn (fun t => LS t / LM t) S ∧ StrictMonoOn (fun t => LS t / (LS t + LM t)) S := by
  have hc : 0 < (1 - αS) / (1 - αM) := div_pos (by linarith) (by linarith)
  have hmono : StrictMonoOn (fun t => LS t / LM t) S := by
    intro t₁ h1 t₂ h2 hlt
    simp only
    rw [hratio t₁ h1, hratio t₂ h2]
    have a := hcons h1 h2 hlt.le
    have b := hprice h1 h2 hlt
    simp only at a b
    have e : ∀ t, pS t / pM t * γS / YM t = γS * (pS t / pM t / YM t) := fun t => by ring
    rw [e, e]
    have a' := mul_le_mul_of_nonneg_left a (div_pos hηS hηM).le
    have b' := mul_lt_mul_of_pos_left b hγS
    exact mul_lt_mul_of_pos_left (by linarith) hc
  refine ⟨hmono, fun t₁ h1 t₂ h2 hlt => ?_⟩
  have m := hmono h1 h2 hlt
  simp only at m ⊢
  obtain ⟨a1, b1⟩ := hpos t₁ h1
  obtain ⟨a2, b2⟩ := hpos t₂ h2
  have e : ∀ x y : ℝ, 0 < x → 0 < y → x / (x + y) = (x / y) / (x / y + 1) := by
    intro x y hx hy; field_simp
  rw [e _ _ a1 b1, e _ _ a2 b2]
  have q1 : 0 < LS t₁ / LM t₁ := div_pos a1 b1
  have q2 : 0 < LS t₂ / LM t₂ := div_pos a2 b2
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Acemoglu, Exercise 20.17, MS p. 847, last question: **manufacturing consumption can grow
faster than services**. Along a path satisfying the demand condition, if the relative price of
services is strictly increasing on `S`, then `(c^S + γ^S)/c^M` is strictly decreasing on `S`; with
`γ^S = 0`, `c^S/c^M` itself is strictly decreasing, so `c^M` grows faster than `c^S`. -/
theorem exercise_20_17_consumption {ηS ηM γS : ℝ} (hηS : 0 < ηS) (hηM : 0 < ηM) {S : Set ℝ}
    {pS pM cS cM : ℝ → ℝ} (hpos : ∀ t ∈ S, 0 < pS t ∧ 0 < pM t ∧ 0 < cM t)
    (hdem : ∀ t ∈ S, cS t + γS = ηS / ηM * (pM t / pS t) * cM t)
    (hprice : StrictMonoOn (fun t => pS t / pM t) S) :
    StrictAntiOn (fun t => (cS t + γS) / cM t) S ∧
      (γS = 0 → StrictAntiOn (fun t => cS t / cM t) S) := by
  have hanti : StrictAntiOn (fun t => (cS t + γS) / cM t) S := by
    intro t₁ h1 t₂ h2 hlt
    obtain ⟨a1, b1, c1⟩ := hpos t₁ h1
    obtain ⟨a2, b2, c2⟩ := hpos t₂ h2
    have hp := hprice h1 h2 hlt
    simp only at hp ⊢
    rw [hdem t₁ h1, hdem t₂ h2]
    have e2 : ηS / ηM * (pM t₂ / pS t₂) * cM t₂ / cM t₂ = ηS / ηM * (pM t₂ / pS t₂) := by
      field_simp
    have e1 : ηS / ηM * (pM t₁ / pS t₁) * cM t₁ / cM t₁ = ηS / ηM * (pM t₁ / pS t₁) := by
      field_simp
    rw [e1, e2]
    have hq : pM t₂ / pS t₂ < pM t₁ / pS t₁ := by
      rw [div_lt_div_iff₀ a2 a1]
      rw [div_lt_div_iff₀ b1 b2] at hp
      linarith
    exact mul_lt_mul_of_pos_left hq (div_pos hηS hηM)
  refine ⟨hanti, fun h0 => ?_⟩
  intro t₁ h1 t₂ h2 hlt
  have := hanti h1 h2 hlt
  simp only [h0, add_zero] at this
  exact this

end ServicesManufEmployment

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Necessity of the household's Euler equation and transversality condition

Acemoglu, *Introduction to Modern Economic Growth*, §8.2 (MS pp. 312–316) and §20.1
(MS pp. 815–819). Proved by direct variations of the consumption plan (a two-sided variation
financed through the asset path, and a one-sided one financed from terminal wealth); no maximum
principle is used.

* `krx_nec_euler`: for a catching-up optimal plan of the one-good household of Chapter 8
  (`HouseholdOptimal`), with `u` differentiable on `(0, ∞)` with continuous `u'` and `r`
  continuous, the present-value marginal utility is proportional to the market discount factor:
  `e^{−(ρ−n)t}u'(c(t)) = u'(c(0)) exp(−∫_0^t (r − n))` for all `t ≥ 0`.
* `krx_nec_tvc_liminf`: if moreover `u' > 0`, the discounted wealth
  `exp(−∫_0^t (r − n)) a(t)` comes arbitrarily close to `0` at arbitrarily late dates (its
  lim inf is `0`; the no-Ponzi condition gives `≥ 0`).
* `krx_household_necessity`: the costate `μ = u'(c)` obeys `μ̇ = −(r − ρ)μ` on `[0, ∞)`
  (`r` continuous on `[0, ∞)` only); the transversality expression `e^{−(ρ−n)t}μ(t)a(t)` has
  lim inf `0`, and it tends to `0` whenever the discounted wealth converges.
* `krx_householdOptimal_reduce`: with constant prices, an optimal Kongsamut–Rebelo–Xie plan
  that buys the Stone–Geary bundle is an optimal plan of the reduced one-good household
  (reduced utility, wage `w − (p^Aγ^A − p^Sγ^S)`, consumption = supernumerary expenditure).
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth Interval

section HouseholdNecessity

/-- The tent function of height `h` centred at `x`. -/
noncomputable def krx_nec_tent (x h s : ℝ) : ℝ := max 0 (h - |s - x|)

theorem krx_nec_tent_continuous (x h : ℝ) : Continuous (krx_nec_tent x h) := by
  unfold krx_nec_tent
  fun_prop

theorem krx_nec_tent_nonneg (x h s : ℝ) : 0 ≤ krx_nec_tent x h s := le_max_left _ _

theorem krx_nec_tent_center {x h : ℝ} (hh : 0 ≤ h) : krx_nec_tent x h x = h := by
  simp [krx_nec_tent, hh]

theorem krx_nec_tent_eq_zero {x h s : ℝ} (hs : h ≤ |s - x|) : krx_nec_tent x h s = 0 := by
  unfold krx_nec_tent
  exact max_eq_left (by linarith)

theorem krx_nec_tent_pos {x h s : ℝ} (hs : 0 < krx_nec_tent x h s) : |s - x| < h := by
  unfold krx_nec_tent at hs
  by_contra hc
  push Not at hc
  rw [max_eq_left (by linarith)] at hs
  exact lt_irrefl 0 hs

/-- `∫_0^T ψ > 0` for a tent of positive height centred in `[0, T]`. -/
theorem krx_nec_tent_integral_pos {x h T : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hxT : x ≤ T)
    (hT : 0 < T) : 0 < ∫ s in (0 : ℝ)..T, krx_nec_tent x h s := by
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
    (continuousOn_const (c := (0 : ℝ))) (krx_nec_tent_continuous x h).continuousOn
    (fun s _ => krx_nec_tent_nonneg x h s)
    ⟨x, ⟨hx, hxT⟩, by rw [krx_nec_tent_center hh.le]; exact hh⟩
  simpa using this

/-- The interest rate extended to `t < 0` by its value at `0`. -/
noncomputable def krx_nec_rext (r : ℝ → ℝ) (t : ℝ) : ℝ := r (max t 0)

theorem krx_nec_rext_continuous {r : ℝ → ℝ} (hr : ContinuousOn r (Ici 0)) :
    Continuous (krx_nec_rext r) :=
  hr.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0

theorem krx_nec_rext_eq {r : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) : krx_nec_rext r t = r t := by
  simp [krx_nec_rext, max_eq_left ht]

/-- The discount factor depends on `r` only through its values on `[0, t]`. -/
theorem krx_nec_discount_congr {n : ℝ} {r R : ℝ → ℝ} (hR : ∀ t, 0 ≤ t → R t = r t) {t : ℝ}
    (ht : 0 ≤ t) : household_discount n R t = household_discount n r t := by
  unfold household_discount
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [hR s hs.1]

/-- Feasibility depends on `r` only through its values on `[0, ∞)`. -/
theorem krx_nec_feasible_congr {n a0 : ℝ} {r R w a c : ℝ → ℝ} (hR : ∀ t, 0 ≤ t → R t = r t)
    (h : HouseholdFeasible n r w a0 a c) : HouseholdFeasible n R w a0 a c :=
  ⟨h.init, h.cpos, h.ccont, fun t ht => by rw [hR t ht]; exact h.budget t ht, fun η hη => by
    filter_upwards [h.npg η hη, eventually_ge_atTop 0] with T hT hT0
    rw [krx_nec_discount_congr hR hT0]
    exact hT⟩

/-- Optimality depends on `r` only through its values on `[0, ∞)`. -/
theorem krx_nec_optimal_congr {ρ n a0 : ℝ} {u r R w a c : ℝ → ℝ} (hR : ∀ t, 0 ≤ t → R t = r t)
    (h : HouseholdOptimal ρ n u r w a0 a c) : HouseholdOptimal ρ n u R w a0 a c :=
  ⟨krx_nec_feasible_congr hR h.1, fun a' c' hf =>
    h.2 a' c' (krx_nec_feasible_congr (fun t ht => (hR t ht).symm) hf)⟩

/-- **A variation financed through assets.** Changing consumption by a continuous `δ` that
vanishes from `T₀` on, and assets by `−(∫_0^t Dδ)/D(t)` (`D` the discount factor), keeps the flow
budget and `a(0)`; from `T₀` on the discounted wealth falls by `∫_0^{T₀} Dδ`. -/
theorem krx_nec_perturb {n : ℝ} {r w a c δ : ℝ → ℝ} {T0 : ℝ} (hr : Continuous r)
    (hδ : Continuous δ) (hδ0 : ∀ t, T0 ≤ t → δ t = 0)
    (ha : ∀ t, 0 ≤ t → HasDerivAt a ((r t - n) * a t + w t - c t) t) :
    (fun t => a t - (∫ s in (0 : ℝ)..t, household_discount n r s * δ s) /
        household_discount n r t) 0 = a 0 ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun t => a t - (∫ s in (0 : ℝ)..t,
          household_discount n r s * δ s) / household_discount n r t)
        ((r t - n) * (a t - (∫ s in (0 : ℝ)..t, household_discount n r s * δ s) /
          household_discount n r t) + w t - (c t + δ t)) t) ∧
      ∀ t, T0 ≤ t → household_discount n r t * (a t - (∫ s in (0 : ℝ)..t,
          household_discount n r s * δ s) / household_discount n r t) =
        household_discount n r t * a t - ∫ s in (0 : ℝ)..T0, household_discount n r s * δ s := by
  set D := household_discount n r with hD
  have hDc : Continuous D := household_discount_continuous hr
  have hDpos : ∀ t, 0 < D t := household_discount_pos n r
  have hIc : Continuous fun s => D s * δ s := hDc.mul hδ
  refine ⟨by simp, fun t ht => ?_, fun t ht => ?_⟩
  · have hI : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, D s * δ s) (D t * δ t) t :=
      (hIc.integral_hasStrictDerivAt 0 t).hasDerivAt
    have h := (ha t ht).sub (hI.div (household_discount_hasDerivAt hr t) (hDpos t).ne')
    rw [← hD] at h
    refine h.congr_deriv ?_
    have := (hDpos t).ne'
    field_simp
    ring
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hIc.intervalIntegrable (μ := volume) 0 T0) (hIc.intervalIntegrable (μ := volume) T0 t)
    have htail : ∫ s in T0..t, D s * δ s = 0 := by
      have : ∫ s in T0..t, D s * δ s = ∫ _ in T0..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht] at hs
        simp [hδ0 s hs.1]
      rw [this, intervalIntegral.integral_zero]
    rw [← hsplit, htail, add_zero]
    have := (hDpos t).ne'
    field_simp

/-- Continuity of the objective's integrand along a positive continuous plan. -/
theorem krx_nec_integrand_continuousOn {ρ n : ℝ} {u c : ℝ → ℝ} {s : Set ℝ}
    (hu : ContinuousOn u (Ioi 0)) (hc : ∀ t ∈ s, 0 < c t) (hcc : ContinuousOn c s) :
    ContinuousOn (fun t => Real.exp (-(ρ - n) * t) * u (c t)) s :=
  (Continuous.continuousOn (by fun_prop)).mul (hu.comp hcc fun t ht => hc t ht)

/-- Two plans that agree from `T₀ ≥ 0` on have the same objective difference at every
`T ≥ T₀`. -/
theorem krx_nec_objective_split {ρ n T0 T : ℝ} {u c c' : ℝ → ℝ} (hu : ContinuousOn u (Ioi 0))
    (hc : ∀ t, 0 ≤ t → 0 < c t) (hcc : ContinuousOn c (Ici 0)) (hc' : ∀ t, 0 ≤ t → 0 < c' t)
    (hcc' : ContinuousOn c' (Ici 0)) (hT0 : 0 ≤ T0) (hT : T0 ≤ T)
    (heq : ∀ t, T0 ≤ t → c' t = c t) :
    household_objective ρ n u c' T - household_objective ρ n u c T =
      household_objective ρ n u c' T0 - household_objective ρ n u c T0 := by
  have h1 := krx_nec_integrand_continuousOn (ρ := ρ) (n := n) hu hc hcc
  have h2 := krx_nec_integrand_continuousOn (ρ := ρ) (n := n) hu hc' hcc'
  have hint : ∀ {H : ℝ → ℝ}, ContinuousOn H (Ici 0) → ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      IntervalIntegrable H volume x y := fun hH x y hx hxy =>
    (hH.mono (by rw [uIcc_of_le hxy]; exact fun s hs => le_trans hx hs.1)).intervalIntegrable
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hint h1 0 T0 le_rfl hT0)
    (hint h1 T0 T hT0 hT)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hint h2 0 T0 le_rfl hT0)
    (hint h2 T0 T hT0 hT)
  have htail : ∫ t in T0..T, Real.exp (-(ρ - n) * t) * u (c' t) =
      ∫ t in T0..T, Real.exp (-(ρ - n) * t) * u (c t) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT] at hs
    simp only [heq s hs.1]
  unfold household_objective
  linarith

/-- **First-order condition.** Along an optimal plan, `∫_0^{T₀} e^{−(ρ−n)t}u'(c)δ = 0` for every
continuous `δ` vanishing from `T₀` on with `∫_0^{T₀} Dδ = 0`. -/
theorem krx_nec_foc {ρ n a0 T0 : ℝ} {u u' r w a c δ : ℝ → ℝ} (hr : Continuous r)
    (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y) (hu' : ContinuousOn u' (Ioi 0))
    (hopt : HouseholdOptimal ρ n u r w a0 a c) (hδ : Continuous δ) (hT0 : 0 < T0)
    (hδ0 : ∀ t, T0 ≤ t → δ t = 0)
    (hδI : ∫ t in (0 : ℝ)..T0, household_discount n r t * δ t = 0) :
    ∫ t in (0 : ℝ)..T0, Real.exp (-(ρ - n) * t) * u' (c t) * δ t = 0 := by
  obtain ⟨hf, hbest⟩ := hopt
  have huc : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hcK : ContinuousOn c (Icc 0 T0) := hf.ccont.mono Icc_subset_Ici_self
  obtain ⟨t1, ht1, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT0.le) hcK
  obtain ⟨t2, ht2, hmax⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT0.le)
    (f := fun t => -c t) hcK.neg
  set m := c t1 with hm
  set Mc := c t2 with hMc
  have hmpos : 0 < m := hf.cpos t1 ht1.1
  have hcm : ∀ t ∈ Icc 0 T0, m ≤ c t := fun t ht => hmin ht
  have hcM : ∀ t ∈ Icc 0 T0, c t ≤ Mc := fun t ht => by
    have := (isMinOn_iff.mp hmax) t ht
    linarith
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hδ.continuousOn (s := Icc 0 T0))
  set Mδ := |C| + 1 with hMδ
  have hMδpos : 0 < Mδ := by positivity
  have hδM : ∀ t ∈ Icc 0 T0, |δ t| ≤ Mδ := fun t ht => by
    have := hC t ht
    rw [Real.norm_eq_abs] at this
    have := le_abs_self C
    linarith
  set h0 := m / (2 * Mδ) with hh0
  have hh0pos : 0 < h0 := by positivity
  have hclose : ∀ h, |h| < h0 → ∀ t ∈ Icc 0 T0, m / 2 < c t + h * δ t ∧
      c t + h * δ t ≤ Mc + m / 2 := fun h hh t ht => by
    have h1 : |h * δ t| < m / 2 := by
      rw [abs_mul]
      calc |h| * |δ t| ≤ |h| * Mδ := mul_le_mul_of_nonneg_left (hδM t ht) (abs_nonneg h)
        _ < h0 * Mδ := mul_lt_mul_of_pos_right hh hMδpos
        _ = m / 2 := by simp only [hh0]; field_simp
    obtain ⟨h2, h3⟩ := abs_lt.mp h1
    exact ⟨by linarith [hcm t ht], by linarith [hcM t ht]⟩
  have hpos : ∀ h, |h| < h0 → ∀ t, 0 ≤ t → 0 < c t + h * δ t := fun h hh t ht => by
    rcases le_or_gt t T0 with htT | htT
    · linarith [(hclose h hh t ⟨ht, htT⟩).1]
    · rw [hδ0 t htT.le, mul_zero, add_zero]
      exact hf.cpos t ht
  -- the value of the variation
  set Φ : ℝ → ℝ := fun h => household_objective ρ n u (fun t => c t + h * δ t) T0 with hΦ
  have hΦ0 : Φ 0 = household_objective ρ n u c T0 := by simp [hΦ]
  have hle : ∀ h, |h| < h0 → Φ h ≤ Φ 0 := fun h hh => by
    set δh : ℝ → ℝ := fun t => h * δ t with hδh
    obtain ⟨p0, pd, pT⟩ := krx_nec_perturb (n := n) (w := w) (c := c) (δ := δh) (T0 := T0) hr
      (continuous_const.mul hδ) (fun t ht => by simp [hδh, hδ0 t ht]) hf.budget
    have hI : ∫ s in (0 : ℝ)..T0, household_discount n r s * δh s = 0 := by
      have : ∫ s in (0 : ℝ)..T0, household_discount n r s * δh s =
          h * ∫ s in (0 : ℝ)..T0, household_discount n r s * δ s := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext s
        simp only [hδh]
        ring
      rw [this, hδI, mul_zero]
    have hcc' : ContinuousOn (fun t => c t + h * δ t) (Ici 0) :=
      hf.ccont.add (continuous_const.mul hδ).continuousOn
    have hfeas : HouseholdFeasible n r w a0 (fun t => a t - (∫ s in (0 : ℝ)..t,
        household_discount n r s * δh s) / household_discount n r t)
        (fun t => c t + h * δ t) :=
      ⟨p0.trans hf.init, hpos h hh, hcc', pd, fun η hη => by
        filter_upwards [hf.npg η hη, eventually_ge_atTop T0] with T hT hT0'
        rw [pT T hT0', hI, sub_zero]
        exact hT⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨T, hT, hTT⟩ := ((hbest _ _ hfeas ε hε).and (eventually_ge_atTop T0)).exists
    have hsp := krx_nec_objective_split (ρ := ρ) (n := n) huc hf.cpos hf.ccont (hpos h hh) hcc'
      hT0.le hTT (fun t ht => by simp [hδ0 t ht])
    rw [hΦ0]
    simp only [hΦ]
    linarith
  have hmaxΦ : IsLocalMax Φ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hh0pos] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    exact hle h hh
  -- the derivative of the variation
  have hsub : Ι (0 : ℝ) T0 ⊆ Icc 0 T0 := by rw [uIoc_of_le hT0.le]; exact Ioc_subset_Icc_self
  obtain ⟨Bu, hBu⟩ := (isCompact_Icc (a := m / 2) (b := Mc + m / 2)).exists_bound_of_continuousOn
    (hu'.mono fun y (hy : y ∈ Icc (m / 2) (Mc + m / 2)) =>
      (lt_of_lt_of_le (by linarith) hy.1 : (0 : ℝ) < y))
  obtain ⟨Be, hBe⟩ := (isCompact_Icc (a := 0) (b := T0)).exists_bound_of_continuousOn
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(ρ - n) * t)).continuousOn)
  have hFc : ∀ h, |h| < h0 → ContinuousOn
      (fun t => Real.exp (-(ρ - n) * t) * u (c t + h * δ t)) (Icc 0 T0) := fun h hh =>
    krx_nec_integrand_continuousOn huc (fun t ht => hpos h hh t ht.1)
      (hcK.add (continuous_const.mul hδ).continuousOn)
  have hF'c : ContinuousOn (fun t => Real.exp (-(ρ - n) * t) * u' (c t + 0 * δ t) * δ t)
      (Icc 0 T0) := by
    refine (((Continuous.continuousOn (by fun_prop)).mul (hu'.comp
      (hcK.add (continuous_const.mul hδ).continuousOn) fun t ht => ?_)).mul hδ.continuousOn)
    exact hpos 0 (by simpa using hh0pos) t ht.1
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := T0) (x₀ := (0 : ℝ)) (bound := fun _ => Be * Bu * Mδ)
    (F := fun h t => Real.exp (-(ρ - n) * t) * u (c t + h * δ t))
    (F' := fun h t => Real.exp (-(ρ - n) * t) * u' (c t + h * δ t) * δ t)
    (Metric.ball_mem_nhds (0 : ℝ) hh0pos)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hh0pos] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      exact ((hFc h hh).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hFc 0 (by simpa using hh0pos)).intervalIntegrable_of_Icc hT0.le)
    ((hF'c.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht h hh => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have htI := hsub ht
      obtain ⟨q1, q2⟩ := hclose h hh t htI
      have e1 := hBe t htI
      have e2 := hBu (c t + h * δ t) ⟨q1.le, q2⟩
      have e3 := hδM t htI
      rw [Real.norm_eq_abs] at e1 e2 ⊢
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul e1 e2 (abs_nonneg _) ((abs_nonneg _).trans e1)) e3
        (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans e1) ((abs_nonneg _).trans e2)))
    intervalIntegrable_const
    (Eventually.of_forall fun t ht h hh => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have hp := hpos h hh t (hsub ht).1
      have h1 : HasDerivAt (fun x => c t + x * δ t) (δ t) h :=
        (hasDerivAt_mul_const (δ t)).const_add (c t)
      exact (((hu _ hp).comp h h1).const_mul (Real.exp (-(ρ - n) * t))).congr_deriv (by ring))
  have hz := hmaxΦ.hasDerivAt_eq_zero hderiv.2
  simpa using hz

/-- `G(t) = e^{−(ρ−n)t}u'(c(t))/D(t)` is not strictly increasing between two positive dates
along an optimal plan (the tent variation of `krx_nec_foc` would gain). -/
theorem krx_nec_ratio_not_lt {ρ n a0 : ℝ} {u u' r w a c : ℝ → ℝ} (hr : Continuous r)
    (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y) (hu' : ContinuousOn u' (Ioi 0))
    (hopt : HouseholdOptimal ρ n u r w a0 a c) {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hlt : Real.exp (-(ρ - n) * t1) * u' (c t1) / household_discount n r t1 <
      Real.exp (-(ρ - n) * t2) * u' (c t2) / household_discount n r t2) : False := by
  set D := household_discount n r with hD
  have hDc : Continuous D := household_discount_continuous hr
  have hDpos : ∀ t, 0 < D t := household_discount_pos n r
  set G : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) * u' (c t) / D t with hG
  have hGc : ContinuousOn G (Ici 0) :=
    (((Continuous.continuousOn (by fun_prop)).mul (hu'.comp hopt.1.ccont
      fun t ht => hopt.1.cpos t ht)).div hDc.continuousOn fun t _ => (hDpos t).ne')
  set m := (G t1 + G t2) / 2 with hm
  have hG1 : G t1 < m := by simp only [hm]; linarith
  have hG2 : m < G t2 := by simp only [hm]; linarith
  obtain ⟨e1, he1, hb1⟩ := Metric.eventually_nhds_iff.mp
    (((hGc.continuousAt (Ici_mem_nhds ht1))).eventually (Iio_mem_nhds hG1))
  obtain ⟨e2, he2, hb2⟩ := Metric.eventually_nhds_iff.mp
    (((hGc.continuousAt (Ici_mem_nhds ht2))).eventually (Ioi_mem_nhds hG2))
  set h1 := min e1 (t1 / 2) with hh1
  set h2 := min e2 (t2 / 2) with hh2
  have hh1pos : 0 < h1 := lt_min he1 (by linarith)
  have hh2pos : 0 < h2 := lt_min he2 (by linarith)
  have hh1t : h1 ≤ t1 / 2 := min_le_right _ _
  have hh2t : h2 ≤ t2 / 2 := min_le_right _ _
  set ψ1 := krx_nec_tent t1 h1 with hψ1
  set ψ2 := krx_nec_tent t2 h2 with hψ2
  have hψ1G : ∀ s, 0 < ψ1 s → G s < m := fun s hs => by
    have := krx_nec_tent_pos hs
    exact hb1 (by rw [Real.dist_eq]; exact lt_of_lt_of_le this (min_le_left _ _))
  have hψ2G : ∀ s, 0 < ψ2 s → m < G s := fun s hs => by
    have := krx_nec_tent_pos hs
    exact hb2 (by rw [Real.dist_eq]; exact lt_of_lt_of_le this (min_le_left _ _))
  set T0 := t1 + h1 + (t2 + h2) with hT0
  have hT0pos : 0 < T0 := by positivity
  have hzero : ∀ {x h : ℝ}, 0 < x → 0 < h → x + h ≤ T0 → ∀ s, T0 ≤ s →
      krx_nec_tent x h s = 0 := fun hx hh hxT s hs => krx_nec_tent_eq_zero (by
        rw [abs_of_nonneg (by linarith)]; linarith)
  have hψ1z : ∀ s, T0 ≤ s → ψ1 s = 0 := hzero ht1 hh1pos (by simp only [hT0]; linarith)
  have hψ2z : ∀ s, T0 ≤ s → ψ2 s = 0 := hzero ht2 hh2pos (by simp only [hT0]; linarith)
  have hJ1 : 0 < ∫ s in (0 : ℝ)..T0, ψ1 s :=
    krx_nec_tent_integral_pos hh1pos ht1.le (by simp only [hT0]; linarith) hT0pos
  have hJ2 : 0 < ∫ s in (0 : ℝ)..T0, ψ2 s :=
    krx_nec_tent_integral_pos hh2pos ht2.le (by simp only [hT0]; linarith) hT0pos
  set J1 := ∫ s in (0 : ℝ)..T0, ψ1 s with hJ1d
  set J2 := ∫ s in (0 : ℝ)..T0, ψ2 s with hJ2d
  set κ := J1 / J2 with hκ
  have hκpos : 0 < κ := div_pos hJ1 hJ2
  have hψ1c := krx_nec_tent_continuous t1 h1
  have hψ2c := krx_nec_tent_continuous t2 h2
  set δ : ℝ → ℝ := fun s => (ψ1 s - κ * ψ2 s) / D s with hδ
  have hδc : Continuous δ :=
    (hψ1c.sub (continuous_const.mul hψ2c)).div hDc fun s => (hDpos s).ne'
  have hint : ∀ {H : ℝ → ℝ}, Continuous H → IntervalIntegrable H volume 0 T0 :=
    fun hH => hH.intervalIntegrable _ _
  have hδI : ∫ t in (0 : ℝ)..T0, D t * δ t = 0 := by
    have : ∫ t in (0 : ℝ)..T0, D t * δ t = ∫ t in (0 : ℝ)..T0, (ψ1 t - κ * ψ2 t) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hδ]
      field_simp [(hDpos s).ne']
    rw [this, intervalIntegral.integral_sub (hint hψ1c)
      (hint (H := fun t => κ * ψ2 t) (continuous_const.mul hψ2c)),
      intervalIntegral.integral_const_mul]
    simp only [hκ, ← hJ2d]
    field_simp
    ring
  have hfoc := krx_nec_foc hr hu hu' hopt hδc hT0pos
    (fun t ht => by simp only [hδ, hψ1z t ht, hψ2z t ht]; ring) hδI
  have hGc' : ContinuousOn G (Icc 0 T0) := hGc.mono Icc_subset_Ici_self
  have i1 : IntervalIntegrable (fun t => G t * ψ1 t) volume 0 T0 :=
    (hGc'.mul hψ1c.continuousOn).intervalIntegrable_of_Icc hT0pos.le
  have i2 : IntervalIntegrable (fun t => κ * (G t * ψ2 t)) volume 0 T0 :=
    ((hGc'.mul hψ2c.continuousOn).intervalIntegrable_of_Icc hT0pos.le).const_mul κ
  have hrw : ∫ t in (0 : ℝ)..T0, Real.exp (-(ρ - n) * t) * u' (c t) * δ t =
      ∫ t in (0 : ℝ)..T0, (G t * ψ1 t - κ * (G t * ψ2 t)) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hδ, hG]
    field_simp [(hDpos s).ne']
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at hrw
  have hlt1 : ∫ t in (0 : ℝ)..T0, G t * ψ1 t < ∫ t in (0 : ℝ)..T0, m * ψ1 t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT0pos
      (hGc'.mul hψ1c.continuousOn) (continuous_const.mul hψ1c).continuousOn
      (fun s _ => by
        rcases (krx_nec_tent_nonneg t1 h1 s).eq_or_lt with h0 | h0
        · have e : ψ1 s = 0 := h0.symm
          rw [e]; simp
        · exact mul_le_mul_of_nonneg_right (hψ1G s h0).le h0.le)
      ⟨t1, ⟨ht1.le, by simp only [hT0]; linarith⟩, by
        have hp : 0 < ψ1 t1 := by rw [hψ1, krx_nec_tent_center hh1pos.le]; exact hh1pos
        exact mul_lt_mul_of_pos_right (hψ1G t1 hp) hp⟩
  have hlt2 : ∫ t in (0 : ℝ)..T0, m * ψ2 t < ∫ t in (0 : ℝ)..T0, G t * ψ2 t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT0pos
      (continuous_const.mul hψ2c).continuousOn (hGc'.mul hψ2c.continuousOn)
      (fun s _ => by
        rcases (krx_nec_tent_nonneg t2 h2 s).eq_or_lt with h0 | h0
        · have e : ψ2 s = 0 := h0.symm
          rw [e]; simp
        · exact mul_le_mul_of_nonneg_right (hψ2G s h0).le h0.le)
      ⟨t2, ⟨ht2.le, by simp only [hT0]; linarith⟩, by
        have hp : 0 < ψ2 t2 := by rw [hψ2, krx_nec_tent_center hh2pos.le]; exact hh2pos
        exact mul_lt_mul_of_pos_right (hψ2G t2 hp) hp⟩
  rw [intervalIntegral.integral_const_mul] at hlt1 hlt2
  have hκJ : κ * J2 = J1 := by simp only [hκ]; field_simp
  have h3 := mul_lt_mul_of_pos_left hlt2 hκpos
  have h4 : κ * (m * J2) = m * J1 := by rw [← hκJ]; ring
  rw [hrw] at hfoc
  linarith

/-- **Euler equation (necessity).** Along a catching-up optimal plan, with `r` continuous and
`u` differentiable on `(0, ∞)` with continuous derivative `u'`, the present-value marginal
utility is `e^{−(ρ−n)t}u'(c(t)) = u'(c(0)) exp(−∫_0^t (r − n))` for every `t ≥ 0`. -/
theorem krx_nec_euler {ρ n a0 : ℝ} {u u' r w a c : ℝ → ℝ} (hr : Continuous r)
    (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y) (hu' : ContinuousOn u' (Ioi 0))
    (hopt : HouseholdOptimal ρ n u r w a0 a c) :
    ∀ t, 0 ≤ t → Real.exp (-(ρ - n) * t) * u' (c t) = u' (c 0) * household_discount n r t := by
  set D := household_discount n r with hD
  have hDc : Continuous D := household_discount_continuous hr
  have hDpos : ∀ t, 0 < D t := household_discount_pos n r
  set G : ℝ → ℝ := fun t => Real.exp (-(ρ - n) * t) * u' (c t) / D t with hG
  have hGc : ContinuousOn G (Ici 0) :=
    (((Continuous.continuousOn (by fun_prop)).mul (hu'.comp hopt.1.ccont
      fun t ht => hopt.1.cpos t ht)).div hDc.continuousOn fun t _ => (hDpos t).ne')
  have hpos : ∀ t, 0 < t → G t = G 1 := fun t ht => by
    rcases lt_trichotomy (G t) (G 1) with h | h | h
    · exact (krx_nec_ratio_not_lt hr hu hu' hopt ht one_pos h).elim
    · exact h
    · exact (krx_nec_ratio_not_lt hr hu hu' hopt one_pos ht h).elim
  have hG0 : G 0 = G 1 := by
    have t1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
      ((hGc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
    have t2 : Tendsto G (𝓝[>] 0) (𝓝 (G 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hpos t ht).symm
    exact tendsto_nhds_unique t1 t2
  have hGval : G 0 = u' (c 0) := by
    simp [hG, hD, household_discount_zero]
  intro t ht
  have hGt : G t = u' (c 0) := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hGval]
    · rw [hpos t h, ← hG0, hGval]
  have := (hDpos t).ne'
  simp only [hG] at hGt
  rw [div_eq_iff this] at hGt
  exact hGt

/-- **Transversality (lim inf form).** Along a catching-up optimal plan with `u' > 0`, the
discounted wealth `exp(−∫_0^t (r − n))a(t)` is below any `η > 0` at arbitrarily late dates:
otherwise extra consumption on `[1/2, 3/2]` worth `η/2` in present value, financed from
terminal wealth, is feasible and strictly better. -/
theorem krx_nec_tvc_liminf {ρ n a0 : ℝ} {u u' r w a c : ℝ → ℝ} (hr : Continuous r)
    (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y) (hu'pos : ∀ y, 0 < y → 0 < u' y)
    (hopt : HouseholdOptimal ρ n u r w a0 a c) :
    ∀ η > 0, ∃ᶠ T in atTop, household_discount n r T * a T < η := by
  obtain ⟨hf, hbest⟩ := hopt
  intro η hη
  by_contra hcon
  rw [not_frequently] at hcon
  have hge : ∀ᶠ T in atTop, η ≤ household_discount n r T * a T := hcon.mono fun T hT =>
    not_lt.mp hT
  set D := household_discount n r with hD
  have hDc : Continuous D := household_discount_continuous hr
  have hDpos : ∀ t, 0 < D t := household_discount_pos n r
  have huc : ContinuousOn u (Ioi 0) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn u (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) huc fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(hu x hx).deriv]
    exact hu'pos x hx
  set ψ := krx_nec_tent 1 (1 / 2) with hψ
  have hψc := krx_nec_tent_continuous 1 (1 / 2)
  have hJ : 0 < ∫ s in (0 : ℝ)..2, ψ s :=
    krx_nec_tent_integral_pos (by norm_num) zero_le_one one_le_two two_pos
  set J := ∫ s in (0 : ℝ)..2, ψ s with hJd
  set k := η / (2 * J) with hk
  have hkpos : 0 < k := by positivity
  set δ : ℝ → ℝ := fun s => k * ψ s / D s with hδ
  have hδc : Continuous δ := (continuous_const.mul hψc).div hDc fun s => (hDpos s).ne'
  have hδnn : ∀ s, 0 ≤ δ s := fun s =>
    div_nonneg (mul_nonneg hkpos.le (krx_nec_tent_nonneg _ _ _)) (hDpos s).le
  have hψz : ∀ s, 2 ≤ s → ψ s = 0 := fun s hs => krx_nec_tent_eq_zero (by
    rw [abs_of_nonneg (by linarith)]; linarith)
  have hδ0 : ∀ s, 2 ≤ s → δ s = 0 := fun s hs => by simp [hδ, hψz s hs]
  obtain ⟨p0, pd, pT⟩ := krx_nec_perturb (n := n) (w := w) (c := c) (δ := δ) (T0 := 2) hr hδc
    hδ0 hf.budget
  have hI : ∫ s in (0 : ℝ)..2, D s * δ s = η / 2 := by
    have : ∫ s in (0 : ℝ)..2, D s * δ s = ∫ s in (0 : ℝ)..2, k * ψ s := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hδ]
      field_simp [(hDpos s).ne']
    rw [this, intervalIntegral.integral_const_mul, ← hJd, hk]
    field_simp
  have hpos : ∀ t, 0 ≤ t → 0 < c t + δ t := fun t ht =>
    add_pos_of_pos_of_nonneg (hf.cpos t ht) (hδnn t)
  have hcc' : ContinuousOn (fun t => c t + δ t) (Ici 0) := hf.ccont.add hδc.continuousOn
  have hfeas : HouseholdFeasible n r w a0 (fun t => a t - (∫ s in (0 : ℝ)..t, D s * δ s) / D t)
      (fun t => c t + δ t) :=
    ⟨p0.trans hf.init, hpos, hcc', pd, fun η' hη' => by
      filter_upwards [hge, eventually_ge_atTop 2] with T hT hT2
      rw [pT T hT2, hI]
      linarith⟩
  -- the gain on `[0, 2]`
  have hgain : household_objective ρ n u c 2 <
      household_objective ρ n u (fun t => c t + δ t) 2 := by
    have hδ1 : 0 < δ 1 := by
      simp only [hδ, hψ, krx_nec_tent_center (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact div_pos (mul_pos hkpos (by norm_num)) (hDpos 1)
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pos
      (krx_nec_integrand_continuousOn huc (fun t ht => hf.cpos t ht.1)
        (hf.ccont.mono Icc_subset_Ici_self))
      (krx_nec_integrand_continuousOn huc (fun t ht => hpos t ht.1)
        (hcc'.mono Icc_subset_Ici_self)) (fun t ht => ?_) ⟨1, ⟨zero_le_one, one_le_two⟩, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact hmono.monotoneOn (hf.cpos t ht.1.le) (hpos t ht.1.le) (by linarith [hδnn t])
    · refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
      exact hmono (hf.cpos 1 zero_le_one) (hpos 1 zero_le_one) (by linarith)
  set gap := household_objective ρ n u (fun t => c t + δ t) 2 - household_objective ρ n u c 2
  have hgap : 0 < gap := by simp only [gap]; linarith
  obtain ⟨T, hT, hT2⟩ := ((hbest _ _ hfeas (gap / 2) (half_pos hgap)).and
    (eventually_ge_atTop 2)).exists
  have hsp := krx_nec_objective_split (ρ := ρ) (n := n) huc hf.cpos hf.ccont hpos hcc'
    zero_le_two hT2 (fun t ht => by simp [hδ0 t ht])
  simp only [gap] at hgap hT
  linarith

/-- **Necessity of the household's optimality conditions** (Acemoglu §8.2, MS pp. 314–316: the
conditions (8.12)–(8.13) and the transversality condition, there obtained from Theorem 7.14).
Let `u` be differentiable on `(0, ∞)` with continuous positive derivative `u'`, and `r` continuous
on `[0, ∞)`. For every catching-up optimal plan `(a, c)` there is a costate `μ` with
`μ = u'(c)` and `μ̇ = −(r − ρ)μ` on `[0, ∞)`; the transversality expression
`e^{−(ρ−n)t}μ(t)a(t)` is below every `η > 0` at arbitrarily late dates; and it tends to `0`
whenever the discounted wealth `exp(−∫_0^t (r − n))a(t)` converges. -/
theorem krx_household_necessity {ρ n a0 : ℝ} {u u' r w a c : ℝ → ℝ}
    (hr : ContinuousOn r (Ici 0)) (hu : ∀ y, 0 < y → HasDerivAt u (u' y) y)
    (hu' : ContinuousOn u' (Ioi 0)) (hu'pos : ∀ y, 0 < y → 0 < u' y)
    (hopt : HouseholdOptimal ρ n u r w a0 a c) :
    ∃ μ : ℝ → ℝ, (∀ t, 0 ≤ t → μ t = u' (c t)) ∧
      (∀ t, 0 ≤ t → HasDerivAt μ (-(r t - ρ) * μ t) t) ∧
      (∀ η > 0, ∃ᶠ T in atTop, Real.exp (-(ρ - n) * T) * μ T * a T < η) ∧
      ((∃ L, Tendsto (fun t => household_discount n r t * a t) atTop (𝓝 L)) →
        Tendsto (fun t => Real.exp (-(ρ - n) * t) * μ t * a t) atTop (𝓝 0)) := by
  set R := krx_nec_rext r with hRd
  have hRc : Continuous R := krx_nec_rext_continuous hr
  have hR : ∀ t, 0 ≤ t → R t = r t := fun t ht => krx_nec_rext_eq ht
  have hoptR := krx_nec_optimal_congr hR hopt
  have heul := krx_nec_euler hRc hu hu' hoptR
  have htvc := krx_nec_tvc_liminf hRc hu hu'pos hoptR
  set D := household_discount n R with hD
  set K := u' (c 0) with hK
  have hKpos : 0 < K := hu'pos _ (hopt.1.cpos 0 le_rfl)
  set μ : ℝ → ℝ := fun t => K * D t * Real.exp ((ρ - n) * t) with hμ
  have hμe : ∀ t, Real.exp (-(ρ - n) * t) * μ t = K * D t := fun t => by
    simp only [hμ]
    have : Real.exp (-(ρ - n) * t) * Real.exp ((ρ - n) * t) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    linear_combination (K * D t) * this
  have hμu : ∀ t, 0 ≤ t → μ t = u' (c t) := fun t ht => by
    have h1 := heul t ht
    have h2 := hμe t
    have hpos := Real.exp_pos (-(ρ - n) * t)
    have : Real.exp (-(ρ - n) * t) * (μ t - u' (c t)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hpos.ne'
    · linarith
  have hDR : ∀ t, 0 ≤ t → D t = household_discount n r t := fun t ht =>
    krx_nec_discount_congr hR ht
  refine ⟨μ, hμu, fun t ht => ?_, fun η hη => ?_, fun ⟨L, hL⟩ => ?_⟩
  · have he : HasDerivAt (fun s => Real.exp ((ρ - n) * s)) (Real.exp ((ρ - n) * t) * (ρ - n)) t :=
      by simpa using ((hasDerivAt_id t).const_mul (ρ - n)).exp
    have := ((household_discount_hasDerivAt (n := n) hRc t).const_mul K).mul he
    refine this.congr_deriv ?_
    simp only [hμ, hR t ht]
    ring
  · have h := htvc (η / K) (div_pos hη hKpos)
    refine h.mono fun T hT => ?_
    rw [hμe T]
    have := mul_lt_mul_of_pos_left hT hKpos
    rw [mul_div_cancel₀ _ hKpos.ne'] at this
    linarith
  · have hLR : Tendsto (fun t => D t * a t) atTop (𝓝 L) := by
      refine hL.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hDR t ht]
    have hL0 : L ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      by_contra hc
      push Not at hc
      have hev := hLR.eventually (lt_mem_nhds (by linarith : η < L))
      obtain ⟨T, h1, h2⟩ := ((htvc η hη).and_eventually hev).exists
      linarith
    have hL0' : 0 ≤ L := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have hnpg := hoptR.1.npg η hη
      have := ge_of_tendsto hLR hnpg
      linarith
    have hLz : L = 0 := le_antisymm hL0 hL0'
    rw [hLz] at hLR
    have := hLR.const_mul K
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards with t
    rw [hμe t]
    ring

/-- **Reduction of the Kongsamut–Rebelo–Xie household** (Acemoglu §20.1, MS p. 818, Exercise
20.3 (2)). With prices constant at `p^A, p^S > 0` on `[0, ∞)`, an optimal plan whose
bundle is the Stone–Geary bundle of its supernumerary expenditure `Z` is an optimal plan of the
one-good household with utility the reduced utility `v`, wage `w − (p^Aγ^A − p^Sγ^S)` and
consumption `Z`. -/
theorem krx_householdOptimal_reduce {θ ρ n ηA ηM ηS γA γS pA pS a0 : ℝ}
    {r w pAt pSt a cA cM cS : ℝ → ℝ} (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS)
    (hpA : 0 < pA) (hpS : 0 < pS) (hpAt : ∀ t, 0 ≤ t → pAt t = pA)
    (hpSt : ∀ t, 0 ≤ t → pSt t = pS)
    (hopt : krx_HouseholdOptimal θ ρ n ηA ηM ηS γA γS r w pAt pSt a0 a cA cM cS)
    (hcA : ∀ t, 0 ≤ t → cA t = stoneGeary_demandA ηA ηM ηS γA pA
      (stoneGeary_supernumerary γA γS pA pS (cA t) (cM t) (cS t)))
    (hcM : ∀ t, 0 ≤ t → cM t = stoneGeary_demandM ηA ηM ηS
      (stoneGeary_supernumerary γA γS pA pS (cA t) (cM t) (cS t)))
    (hcS : ∀ t, 0 ≤ t → cS t = stoneGeary_demandS ηA ηM ηS γS pS
      (stoneGeary_supernumerary γA γS pA pS (cA t) (cM t) (cS t))) :
    HouseholdOptimal ρ n (stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS) r
      (fun t => w t - (pA * γA - pS * γS)) a0 a
      (fun t => stoneGeary_supernumerary γA γS pA pS (cA t) (cM t) (cS t)) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  obtain ⟨hf, hbest⟩ := hopt
  set Z : ℝ → ℝ := fun t => stoneGeary_supernumerary γA γS pA pS (cA t) (cM t) (cS t) with hZ
  have hZpos : ∀ t, 0 ≤ t → 0 < Z t := fun t ht => by
    simp only [hZ, stoneGeary_supernumerary]
    have := mul_pos hpA (sub_pos.mpr (hf.cA_pos t ht))
    have := mul_pos hpS (hf.cS_pos t ht)
    have := hf.cM_pos t ht
    linarith
  have hZc : ContinuousOn Z (Ici 0) := by
    simp only [hZ, stoneGeary_supernumerary]
    exact ((continuousOn_const.mul (hf.cA_cont.sub continuousOn_const)).add hf.cM_cont).add
      (continuousOn_const.mul (hf.cS_cont.add continuousOn_const))
  refine ⟨⟨hf.init, hZpos, hZc, fun t ht => ?_, hf.npg⟩, fun a' Z' hf' ε hε => ?_⟩
  · convert hf.budget t ht using 1
    rw [hpAt t ht, hpSt t ht]
    simp only [hZ, stoneGeary_supernumerary]
    ring
  obtain ⟨hdA, hdM, hdS⟩ := stoneGeary_demand_continuousOn (ηA := ηA) (ηM := ηM) (ηS := ηS)
    (γA := γA) (γS := γS) (pA := fun _ => pA) (pS := fun _ => pS) continuousOn_const
    continuousOn_const hf'.ccont (fun _ _ => hpA.ne') (fun _ _ => hpS.ne') hs.ne'
  have hfeas : krx_HouseholdFeasible γA γS n a0 r w pAt pSt a'
      (fun t => stoneGeary_demandA ηA ηM ηS γA pA (Z' t))
      (fun t => stoneGeary_demandM ηA ηM ηS (Z' t))
      (fun t => stoneGeary_demandS ηA ηM ηS γS pS (Z' t)) :=
    ⟨hf'.init,
      fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
        (hf'.cpos t ht)).1,
      fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
        (hf'.cpos t ht)).2.1,
      fun t ht => (stoneGeary_demand_pos (γA := γA) (γS := γS) hA hM hS hpA hpS
        (hf'.cpos t ht)).2.2,
      hdA, hdM, hdS, fun t ht => by
        convert hf'.budget t ht using 1
        rw [hpAt t ht, hpSt t ht, stoneGeary_demand_expenditure hA hM hS hpA hpS]
        ring, hf'.npg⟩
  filter_upwards [hbest _ _ _ _ hfeas ε hε, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  have e1 : krx_objective θ ρ n ηA ηM ηS γA γS
      (fun t => stoneGeary_demandA ηA ηM ηS γA pA (Z' t))
      (fun t => stoneGeary_demandM ηA ηM ηS (Z' t))
      (fun t => stoneGeary_demandS ηA ηM ηS γS pS (Z' t)) T =
      household_objective ρ n (stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS) Z' T := rfl
  have e2 : krx_objective θ ρ n ηA ηM ηS γA γS cA cM cS T =
      household_objective ρ n (stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS) Z T := by
    unfold krx_objective household_objective stoneGeary_reducedUtility
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT0] at ht
    simp only [hZ]
    rw [← hcA t ht.1, ← hcM t ht.1, ← hcS t ht.1]
  rw [e1, e2] at hT
  exact hT

end HouseholdNecessity

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Kongsamut–Rebelo–Xie: necessity of the household's maximum-principle conditions

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 816–820 (Propositions
20.2–20.4, Exercises 20.4 (1), 20.5). The first pass took the household's reduced costate and
transversality conditions (`krx_MaxPrinciple`) as a per-path hypothesis. Here they are derived
from household optimality (`krx_Equilibrium.household`), by the direct variational arguments of
`HouseholdNecessity` (no Pontryagin principle).

* `krx_deriv_continuousOn`: `f'` is continuous on `(0, ∞)` for `f` strictly concave and
  differentiable there (monotone + Darboux), so the equilibrium interest rate is continuous on
  `[0, ∞)` (`krx_r_continuousOn`).
* `krx_equilibrium_necessity`: in every equilibrium (standing assumptions on `f`), the costate
  `μ = A Z^{−ε}` obeys `μ̇ = −(r − ρ)μ` on `[0, ∞)` (Euler equation); the transversality
  expression has lim inf `0`; it tends to `0` if the discounted per-capita capital
  `exp(−∫_0^t (r − n)) K/L` converges.
* `krx_maxPrinciple_of_equilibrium`, `krx_maxPrinciple_iff_converges`: an equilibrium satisfies
  `krx_MaxPrinciple` iff its discounted per-capita capital converges. (`KRXTransversality`
  proves the convergence when a steady state exists.)
* `krx_maxPrinciple_of_cgp`: **every constant growth path satisfies `krx_MaxPrinciple`**, with
  no further hypothesis (along a CGP the transversality expression is `C e^{βt}`, and lim inf `0`
  forces `β < 0`).
* Unconditional versions of the results that assumed `krx_MaxPrinciple`:
  `krx_cgp_necessary_unconditional`, `proposition_20_4_unconditional`,
  `exercise_20_5_unconditional`, `equation_20_22_unconditional`,
  `krx_cgp_employment_unconditional`, `krx_cgp_capital_share_unconditional`,
  `proposition_20_3_unconditional`, `exercise_20_4_1_unconditional` (no BGP at all when
  `g ≠ 0` and `γ^A > 0` or `γ^S > 0`), and `proposition_20_2_unconditional` (the corrected
  Euler equation (20.18) in every equilibrium).
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth

section KRXNecessity

/-- For `f` strictly concave on `[0, ∞)` and differentiable on `(0, ∞)`, `f'` is continuous on
`(0, ∞)`: it is monotone, and by Darboux's theorem its image of `(0, ∞)` is an interval. -/
theorem krx_deriv_continuousOn {f : ℝ → ℝ} (hconc : StrictConcaveOn ℝ (Ici 0) f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ f k) : ContinuousOn (deriv f) (Ioi 0) := by
  have hanti : StrictAntiOn (deriv f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  have himg : OrdConnected (deriv f '' Ioi 0) :=
    (convex_Ioi (0 : ℝ)).ordConnected.image_deriv fun x hx => hdiff x hx
  have hmono : MonotoneOn (fun y => -deriv f y) (Ioi 0) := fun a ha b hb hab =>
    neg_le_neg (hanti.antitoneOn ha hb hab)
  have hmid : ∀ p q v : ℝ, 0 < p → 0 < q → deriv f p ≤ v → v ≤ deriv f q →
      ∃ c ∈ Ioi (0 : ℝ), deriv f c = v := fun p q v hp hq h1 h2 => by
    obtain ⟨c, hc, hcv⟩ := himg.out ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨h1, h2⟩
    exact ⟨c, hc, hcv⟩
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hc : ContinuousAt (fun y => -deriv f y) x := by
    refine continuousAt_of_monotoneOn_of_exists_between hmono (Ioi_mem_nhds hx0) ?_ ?_
    · intro b hb
      have hlt : deriv f x < deriv f (x / 2) := hanti (half_pos hx0) hx0 (by linarith)
      have hb1 : b ≤ max b (-deriv f (x / 2)) := le_max_left _ _
      have hb2 : -deriv f (x / 2) ≤ max b (-deriv f (x / 2)) := le_max_right _ _
      have hb3 : max b (-deriv f (x / 2)) < -deriv f x := max_lt hb (by linarith)
      obtain ⟨c, hc, hcv⟩ := hmid x (x / 2) (-((max b (-deriv f (x / 2)) + -deriv f x) / 2))
        hx0 (half_pos hx0) (by linarith) (by linarith)
      refine ⟨c, hc, ?_⟩
      simp only [hcv, neg_neg, mem_Ioo]
      constructor <;> linarith
    · intro b hb
      have hlt : deriv f (2 * x) < deriv f x :=
        hanti hx0 (show (0 : ℝ) < 2 * x by linarith) (by linarith)
      have hb1 : min b (-deriv f (2 * x)) ≤ b := min_le_left _ _
      have hb2 : min b (-deriv f (2 * x)) ≤ -deriv f (2 * x) := min_le_right _ _
      have hb3 : -deriv f x < min b (-deriv f (2 * x)) := lt_min hb (by linarith)
      obtain ⟨c, hc, hcv⟩ := hmid (2 * x) x (-((min b (-deriv f (2 * x)) + -deriv f x) / 2))
        (by linarith) hx0 (by linarith) (by linarith)
      refine ⟨c, hc, ?_⟩
      simp only [hcv, neg_neg, mem_Ioo]
      constructor <;> linarith
  have h2 : ContinuousAt (fun y => -(-deriv f y)) x := hc.neg
  exact (h2.congr (Eventually.of_forall fun y => neg_neg (deriv f y))).continuousWithinAt

/-- In every equilibrium (standing assumptions on `f`) the interest rate is continuous on
`[0, ∞)`: `r = B^M f'(K/(XL))` there. -/
theorem krx_r_continuousOn {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    ContinuousOn P.r (Ici 0) := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hfc := krx_deriv_continuousOn hconc hdiff
  have hkc : ContinuousOn (fun t => P.K t / (krx_X E t * krx_L E t)) (Ici 0) := fun t ht =>
    ((h.manufacturing t ht).continuousAt.div ((krx_X_hasDerivAt E t).continuousAt.mul
      (krx_L_hasDerivAt E t).continuousAt)
      (mul_pos (krx_X_pos hE t) (krx_L_pos hE t)).ne').continuousWithinAt
  have hc : ContinuousOn (fun t => E.BM * deriv E.f (P.K t / (krx_X E t * krx_L E t)))
      (Ici 0) := continuousOn_const.mul (hfc.comp hkc fun t ht => (hF t ht).2.2.2.2.2.1)
  refine hc.congr fun t ht => ?_
  rw [h.rM t ht, (hF t ht).2.1]

/-- **Necessity of the household's conditions in every equilibrium** (Acemoglu §20.1,
MS pp. 818–819). Let `f` be strictly concave on `[0, ∞)`, differentiable with `f' > 0` on
`(0, ∞)`, `f(0) ≥ 0`. In every competitive equilibrium there is a costate `μ` with
`μ = A Z^{−ε}` and `μ̇ = −(r − ρ)μ` on `[0, ∞)`; the transversality expression
`e^{−(ρ−n)t}μ(t)K(t)/L(t)` is below every `η > 0` at arbitrarily late dates; and it tends to `0`
whenever the discounted per-capita capital `exp(−∫_0^t (r − n)) K(t)/L(t)` converges. -/
theorem krx_equilibrium_necessity {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    ∃ μ : ℝ → ℝ, (∀ t, 0 ≤ t → μ t = krx_scale E * krx_Z E P t ^ (-krx_ε E)) ∧
      (∀ t, 0 ≤ t → HasDerivAt μ (-(P.r t - E.ρ) * μ t) t) ∧
      (∀ η > 0, ∃ᶠ T in atTop, Real.exp (-(E.ρ - E.n) * T) * μ T * (P.K T / krx_L E T) < η) ∧
      ((∃ L, Tendsto (fun t => household_discount E.n P.r t * (P.K t / krx_L E t)) atTop
          (𝓝 L)) →
        Tendsto (fun t => Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t)) atTop
          (𝓝 0)) := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hred := krx_householdOptimal_reduce (θ := E.θ) hA hM hS hpA hpS
    (fun t ht => (hF t ht).2.2.2.1) (fun t ht => (hF t ht).2.2.2.2.1) h.household
    (fun t ht => (hF t ht).2.2.2.2.2.2.2.1) (fun t ht => (hF t ht).2.2.2.2.2.2.2.2.1)
    (fun t ht => (hF t ht).2.2.2.2.2.2.2.2.2)
  have hu'c : ContinuousOn (fun y : ℝ => krx_scale E * y ^ (-krx_ε E)) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun y hy => Or.inl (ne_of_gt hy))
  obtain ⟨μ, hμ, hμd, hlim, htvc⟩ := krx_household_necessity
    (u' := fun y => krx_scale E * y ^ (-krx_ε E))
    (krx_r_continuousOn hE hconc hdiff hfpos hf0 h)
    (fun y hy => stoneGeary_reducedUtility_hasDerivAt hE.θ_ne_one hA hM hS hpA hpS hy) hu'c
    (fun y hy => mul_pos (stoneGeary_scale_pos hA hM hS hpA hpS) (Real.rpow_pos_of_pos hy _))
    hred
  exact ⟨μ, hμ, hμd, hlim, htvc⟩

/-- An equilibrium whose discounted per-capita capital converges satisfies the household's
maximum-principle conditions. -/
theorem krx_maxPrinciple_of_equilibrium {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P)
    (hconv : ∃ L, Tendsto (fun t => household_discount E.n P.r t * (P.K t / krx_L E t)) atTop
      (𝓝 L)) : krx_MaxPrinciple E P := by
  obtain ⟨μ, hμ, hμd, -, htvc⟩ := krx_equilibrium_necessity hE hconc hdiff hfpos hf0 h
  exact ⟨μ, hμ, hμd, htvc hconv⟩

/-- **`krx_MaxPrinciple` characterised.** An equilibrium satisfies the household's
maximum-principle conditions iff its discounted per-capita capital
`exp(−∫_0^t (r − n)) K(t)/L(t)` converges (and then the limit is `0`). -/
theorem krx_maxPrinciple_iff_converges {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    krx_MaxPrinciple E P ↔
      ∃ L, Tendsto (fun t => household_discount E.n P.r t * (P.K t / krx_L E t)) atTop
        (𝓝 L) := by
  refine ⟨fun ⟨μ, hμ, hμd, htvc⟩ => ⟨0, ?_⟩,
    krx_maxPrinciple_of_equilibrium hE hconc hdiff hfpos hf0 h⟩
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  set R := krx_nec_rext P.r with hRd
  have hRc : Continuous R := krx_nec_rext_continuous (krx_r_continuousOn hE hconc hdiff hfpos hf0 h)
  have hR : ∀ t, 0 ≤ t → R t = P.r t := fun t ht => krx_nec_rext_eq ht
  have hμdR : ∀ t, 0 ≤ t → HasDerivAt μ (-(R t - E.ρ) * μ t) t := fun t ht => by
    rw [hR t ht]; exact hμd t ht
  have hμ0 : 0 < μ 0 := by
    rw [hμ 0 le_rfl]
    exact mul_pos (stoneGeary_scale_pos hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
      (krx_pS_pos hE)) (Real.rpow_pos_of_pos (hF 0 le_rfl).2.2.2.2.2.2.1 _)
  have h1 := htvc.const_mul (μ 0)⁻¹
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [(household_costate_formula (n := E.n) hRc hμdR ht).2, krx_nec_discount_congr hR ht]
  field_simp

/-- **Every constant growth path satisfies the household's maximum-principle conditions**
(standing assumptions on `f`). The Euler equation holds in every equilibrium; along a CGP, `Z`
grows at a constant rate, so `r` and `k = K/(XL)` are constant for `t > 0` and the transversality
expression is `C e^{βt}` with `C > 0`; its lim inf being `0` forces `β < 0`. -/
theorem krx_maxPrinciple_of_cgp {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hcgp : krx_CGP E P) :
    krx_MaxPrinciple E P := by
  obtain ⟨h, gc, hgc⟩ := hcgp
  obtain ⟨μ, hμ, hμd, hlim, -⟩ := krx_equilibrium_necessity hE hconc hdiff hfpos hf0 h
  refine ⟨μ, hμ, hμd, ?_⟩
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by linarith
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hBM := hE.BM_pos
  have hε := hE.ε_pos
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  set Z := krx_Z E P with hZdef
  set kk : ℝ → ℝ := fun t => P.K t / (krx_X E t * krx_L E t) with hkk
  have hZpos : ∀ t, 0 ≤ t → 0 < Z t := fun t ht => (hF t ht).2.2.2.2.2.2.1
  -- `Z` grows at the constant rate `gZ = gc/Ση`
  have hcZ : ∀ t, 0 ≤ t → krx_c E P t =
      stoneGeary_kappa E.ηA E.ηM E.ηS (krx_pA E) (krx_pS E) * Z t ^ (E.ηA + E.ηM + E.ηS) :=
    fun t ht => by
      obtain ⟨-, -, -, -, -, -, -, f1, f2, f3⟩ := hF t ht
      simp only [krx_c]
      rw [f1, f2, f3]
      exact stoneGeary_aggregator_demand hA hM hS hpA hpS (hZpos t ht)
  set gZ := gc / (E.ηA + E.ηM + E.ηS) with hgZ
  have hZexp : ∀ t, 0 ≤ t → Z t = Z 0 * Real.exp (gZ * t) := fun t ht => by
    have e := hgc t ht
    rw [hcZ t ht, hcZ 0 le_rfl, mul_assoc] at e
    have e2 := mul_left_cancel₀ (stoneGeary_kappa_pos hA hM hS hpA hpS).ne' e
    have h1 : Z t = (Z t ^ (E.ηA + E.ηM + E.ηS)) ^ (E.ηA + E.ηM + E.ηS)⁻¹ :=
      (Real.rpow_rpow_inv (hZpos t ht).le hs.ne').symm
    rw [h1, e2, Real.mul_rpow (Real.rpow_pos_of_pos (hZpos 0 le_rfl) _).le (Real.exp_pos _).le,
      Real.rpow_rpow_inv (hZpos 0 le_rfl).le hs.ne', ← Real.exp_mul]
    congr 2
    simp only [hgZ]
    field_simp
  -- Euler: `r = ρ + ε gZ` for `t > 0`, so `k` is constant there
  have hZd : ∀ t, 0 < t → HasDerivAt Z (gZ * Z t) t := fun t ht => by
    have h1 := ((hasDerivAt_id' t).const_mul gZ).exp.const_mul (Z 0)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hZexp s (le_of_lt hs)
    · rw [hZexp t ht.le]; ring
  have hr : ∀ t, 0 < t → P.r t = E.ρ + krx_ε E * gZ := fun t ht => by
    have h1 := (equation_20_18 (ηA := E.ηA) (ηM := E.ηM) (ηS := E.ηS)
      (stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS) hε.ne' hZpos hμ hμd ht).1
    have h2 := h1.unique (hZd t ht)
    have hZt := hZpos t ht.le
    field_simp at h2
    simp only [krx_ε]
    linarith
  have hkpos : ∀ t, 0 ≤ t → 0 < kk t := fun t ht => (hF t ht).2.2.2.2.2.1
  have hrk : ∀ t, 0 ≤ t → P.r t = E.BM * deriv E.f (kk t) := fun t ht => by
    rw [h.rM t ht, (hF t ht).2.1]
  have hanti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  set kbar := kk 1 with hkbar
  have hkconst : ∀ t, 0 < t → kk t = kbar := fun t ht => by
    have e : E.BM * deriv E.f (kk t) = E.BM * deriv E.f (kk 1) := by
      rw [← hrk t ht.le, ← hrk 1 zero_le_one, hr t ht, hr 1 one_pos]
    exact hanti.injOn (hkpos t ht.le) (hkpos 1 zero_le_one) (mul_left_cancel₀ hBM.ne' e)
  have hkb : 0 < kbar := hkpos 1 zero_le_one
  have hKL : ∀ t, 0 < t → P.K t / krx_L E t = kbar * krx_X E t := fun t ht => by
    have e := hkconst t ht
    simp only [hkk] at e
    rw [← e]
    field_simp [(krx_X_pos hE t).ne', (krx_L_pos hE t).ne']
  -- the transversality expression is `C e^{βt}`
  have hZ0 := hZpos 0 le_rfl
  set β := -(E.ρ - E.n) - krx_ε E * gZ + E.g with hβ
  set C := krx_scale E * Z 0 ^ (-krx_ε E) * kbar * E.X0 with hC
  have hCpos : 0 < C := by
    have := stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS
    have := Real.rpow_pos_of_pos hZ0 (-krx_ε E)
    have := hE.X0_pos
    simp only [hC, krx_scale]
    positivity
  have hform : ∀ t, 0 < t → Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t) =
      C * Real.exp (β * t) := fun t ht => by
    rw [hμ t ht.le, hKL t ht, hZexp t ht.le, Real.mul_rpow hZ0.le (Real.exp_pos _).le,
      ← Real.exp_mul]
    simp only [hC, hβ, krx_X]
    rw [show (-(E.ρ - E.n) - krx_ε E * gZ + E.g) * t =
        -(E.ρ - E.n) * t + gZ * t * -krx_ε E + E.g * t by ring, Real.exp_add, Real.exp_add]
    ring
  have hβneg : β < 0 := by
    by_contra hb
    push Not at hb
    obtain ⟨T, hT, hT0⟩ := ((hlim C hCpos).and_eventually (eventually_gt_atTop 0)).exists
    rw [hform T hT0] at hT
    have : 1 ≤ Real.exp (β * T) := Real.one_le_exp (mul_nonneg hb hT0.le)
    nlinarith
  have h1 := (krx_exp_neg_tendsto (d := -β) (by linarith)).const_mul C
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hform t ht, neg_neg]

/-- Acemoglu, Proposition 20.4 ("only if"; Exercise 20.5 (1)), with `g ≠ 0`, **unconditional**:
every CGP has (20.21), a constant `k ≡ k̄` with `B^M f'(k̄) = ρ + εg`, and `Z` growing at `g`
(`krx_cgp_necessary` without the hypothesis `krx_MaxPrinciple`). -/
theorem krx_cgp_necessary_unconditional {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) :
    krx_Δ E = 0 ∧ ∃ kbar : ℝ, 0 < kbar ∧ E.BM * deriv E.f kbar = E.ρ + krx_ε E * E.g ∧
      (∀ t, 0 ≤ t → P.K t = kbar * krx_X E t * krx_L E t) ∧
      ∀ t, 0 ≤ t → krx_Z E P t = krx_Z E P 0 * Real.exp (E.g * t) :=
  krx_cgp_necessary hE hconc hdiff hfpos hf0 hg hcgp
    (krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp)

/-- Acemoglu, Proposition 20.4 (1), MS p. 819, **unconditional**: with `g ≠ 0`, if a CGP
exists then (20.21) `γ^A/B^A = γ^S/B^S` holds. -/
theorem proposition_20_4_unconditional {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0) :
    (∃ P, krx_CGP E P) → E.γA / E.BA = E.γS / E.BS := fun ⟨_, hP⟩ =>
  (krx_Δ_eq_zero_iff hE).mp (krx_cgp_necessary_unconditional hE hconc hdiff hfpos hf0 hg hP).1

/-- Acemoglu, Exercise 20.5, MS p. 845, **unconditional** (`exercise_20_5` without
`krx_MaxPrinciple`). -/
theorem exercise_20_5_unconditional {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) :
    ∃ kstar, 0 < kstar ∧ E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g ∧
      (∀ k, 0 < k → E.BM * deriv E.f k = E.ρ + krx_ε E * E.g → k = kstar) ∧
      (∀ t, 0 ≤ t → P.K t / (krx_X E t * krx_L E t) = kstar) ∧
      (E.ηA + E.ηM + E.ηS = 1 → krx_ε E = E.θ) :=
  exercise_20_5 hE hconc hdiff hfpos hf0 hg hcgp
    (krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp)

/-- Acemoglu, (20.22), MS p. 820, **unconditional**: in every CGP (`g ≠ 0`),
`ċ^A = g(c^A − γ^A)`, `ċ^M = g c^M`, `ċ^S = g(c^S + γ^S)` at every `t > 0`. -/
theorem equation_20_22_unconditional {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hcgp : krx_CGP E P) {t : ℝ} (ht : 0 < t) :
    HasDerivAt P.cA (E.g * (P.cA t - E.γA)) t ∧ HasDerivAt P.cM (E.g * P.cM t) t ∧
      HasDerivAt P.cS (E.g * (P.cS t + E.γS)) t :=
  equation_20_22 hE hconc hdiff hfpos hf0 hg hcgp
    (krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp) ht

/-- Acemoglu, Proposition 20.4, MS p. 820, sectoral employment (corrected), **unconditional**
(`krx_cgp_employment` without `krx_MaxPrinciple`). -/
theorem krx_cgp_employment_unconditional {E : krx_Economy} {P : krx_Path}
    (hE : krx_Admissible E) (hconc : StrictConcaveOn ℝ (Ici 0) E.f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0) (hcgp : krx_CGP E P) {kstar t : ℝ}
    (hk : ∀ s, 0 ≤ s → P.K s / (krx_X E s * krx_L E s) = kstar) (ht : 0 < t) :
    HasDerivAt P.LA (E.n * P.LA t - E.g * (E.γA * krx_L E t /
        (E.BA * krx_X E t * E.f kstar))) t ∧
      HasDerivAt P.LM (E.n * P.LM t) t ∧
      HasDerivAt P.LS (E.n * P.LS t + E.g * (E.γS * krx_L E t /
        (E.BS * krx_X E t * E.f kstar))) t :=
  krx_cgp_employment hE hconc hdiff hfpos hf0 hg hcgp
    (krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp) hk ht

/-- Acemoglu, Proposition 20.4, MS p. 820 (constant interest rate and capital share),
**unconditional** (`krx_cgp_capital_share` without `krx_MaxPrinciple`). -/
theorem krx_cgp_capital_share_unconditional {E : krx_Economy} {P : krx_Path}
    (hE : krx_Admissible E) (hconc : StrictConcaveOn ℝ (Ici 0) E.f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0) (hcgp : krx_CGP E P) :
    ∃ kstar, 0 < kstar ∧ ∀ t, 0 ≤ t → P.r t = E.BM * deriv E.f kstar ∧
      P.r t * P.K t = kstar * deriv E.f kstar / E.f kstar *
        (E.BM * krx_X E t * krx_L E t * E.f kstar) :=
  krx_cgp_capital_share hE hconc hdiff hfpos hf0 hg hcgp
    (krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp)

/-- Acemoglu, Proposition 20.3, MS p. 819 (Exercise 20.4 (1)), with `g ≠ 0`,
**unconditional**: if `γ^A > 0` or `γ^S > 0`, no balanced growth path exists at all. A BGP with
common rate `0` is a CGP, which satisfies `krx_MaxPrinciple` (`krx_maxPrinciple_of_cgp`) and is
excluded by `proposition_20_3`; with a nonzero common rate, (20.19)–(20.20) at all dates force
`γ^A = γ^S = 0`. -/
theorem proposition_20_3_unconditional {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hγ : 0 < E.γA ∨ 0 < E.γS) : ¬ ∃ P, krx_BGP E P := by
  rintro ⟨P, hbgp⟩
  have ⟨h, gb, hgb⟩ := hbgp
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  by_cases hgb0 : gb = 0
  · have hcgp : krx_CGP E P := ⟨h, 0, fun t ht => by
      obtain ⟨e1, e2, e3⟩ := hgb t ht
      rw [hgb0, zero_mul, Real.exp_zero, mul_one] at e1 e2 e3
      simp only [krx_c, e1, e2, e3, zero_mul, Real.exp_zero, mul_one]⟩
    exact proposition_20_3 hE hconc hdiff hfpos hf0 hg hγ
      ⟨P, hbgp, krx_maxPrinciple_of_cgp hE hconc hdiff hfpos hf0 hcgp⟩
  · have h19 : ∀ t, 0 ≤ t → krx_pA E * (P.cA t - E.γA) / E.ηA = P.cM t / E.ηM ∧
        krx_pS E * (P.cS t + E.γS) / E.ηS = P.cM t / E.ηM := fun t ht => by
      obtain ⟨-, -, -, -, -, -, -, f1, f2, f3⟩ := hF t ht
      rw [f1, f2, f3]
      exact ⟨equation_20_10 hA hM hS hpA, equation_20_11 hA hM hS hpS⟩
    have hA' : ∀ t, 0 < t → (krx_pA E * P.cA 0 * E.ηM - E.ηA * P.cM 0) * Real.exp (gb * t) +
        (-(krx_pA E * E.γA * E.ηM)) = 0 := fun t ht => by
      have e := (h19 t ht.le).1
      obtain ⟨e1, e2, -⟩ := hgb t ht.le
      rw [e1, e2, div_eq_div_iff hA.ne' hM.ne'] at e
      linear_combination e
    have hS' : ∀ t, 0 < t → (krx_pS E * P.cS 0 * E.ηM - E.ηS * P.cM 0) * Real.exp (gb * t) +
        krx_pS E * E.γS * E.ηM = 0 := fun t ht => by
      have e := (h19 t ht.le).2
      obtain ⟨-, e2, e3⟩ := hgb t ht.le
      rw [e3, e2, div_eq_div_iff hS.ne' hM.ne'] at e
      linear_combination e
    obtain ⟨-, hγA⟩ := krx_two_exp hgb0 hA'
    obtain ⟨-, hγS⟩ := krx_two_exp hgb0 hS'
    have hγA0 : E.γA = 0 := by
      have : krx_pA E * E.γA * E.ηM = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · linarith
        · exact h2
      · linarith
    have hγS0 : E.γS = 0 := by
      rcases mul_eq_zero.mp hγS with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · linarith
        · exact h2
      · linarith
    rcases hγ with h1 | h1 <;> linarith

/-- Acemoglu, Exercise 20.4 (1), MS p. 844, **unconditional**
(`proposition_20_3_unconditional`). -/
theorem exercise_20_4_1_unconditional {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : E.g ≠ 0)
    (hγ : 0 < E.γA ∨ 0 < E.γS) : ¬ ∃ P, krx_BGP E P :=
  proposition_20_3_unconditional hE hconc hdiff hfpos hf0 hg hγ

/-- Acemoglu, Proposition 20.2, (20.18) corrected, MS p. 819, **unconditional**: in every
equilibrium (standing assumptions on `f`), at every `t > 0`, `ċ^M = c^M (r − ρ)/ε` with
`ε = 1 − (1 − θ)Ση` (the printed `(r − ρ)/θ` when `Ση = 1`). Only the Euler part of the
necessity theorem is used. -/
theorem proposition_20_2_unconditional {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    ∀ t, 0 < t → HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / krx_ε E)) t ∧
      (E.ηA + E.ηM + E.ηS = 1 → HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / E.θ)) t) := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hA := hE.ηA_pos
  have hM := hE.ηM_pos
  have hS := hE.ηS_pos
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  obtain ⟨μ, hμ, hμd, -, -⟩ := krx_equilibrium_necessity hE hconc hdiff hfpos hf0 h
  intro t ht
  have h1 := (equation_20_18 (ηA := E.ηA) (ηM := E.ηM) (ηS := E.ηS)
    (stoneGeary_scale_pos (θ := E.θ) hA hM hS hpA hpS) hE.ε_pos.ne'
    (fun s hs => (hF s hs).2.2.2.2.2.2.1) hμ hμd ht).2
  have h2 : HasDerivAt P.cM (P.cM t * ((P.r t - E.ρ) / krx_ε E)) t := by
    rw [(hF t ht.le).2.2.2.2.2.2.2.2.1]
    exact krx_hasDerivAt_of_eqOn (fun s hs => (hF s hs).2.2.2.2.2.2.2.2.1) h1 ht
  refine ⟨h2, fun h1' => ?_⟩
  have : krx_ε E = E.θ := by simp only [krx_ε, stoneGeary_elasticity, h1']; ring
  rwa [this] at h2

end KRXNecessity

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Acemoglu–Guerrieri: uniqueness of the jump variable near the CGP (Exercise 20.16(5))

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.16(5), MS p. 847. For every
predetermined `(χ₀, κ₀)` near `(χ*, 1)` there is exactly one solution of (20.80) that stays near
the rest point, among **all** initial values `ϕ₀` (`exercise_20_16_5_jump_unique`); it converges.
From the converse of the stable manifold theorem (`stableManifold_jump_coord`, Ch 7).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set Module
open AcemogluGuerrieri Acemoglu.OptimalControl Acemoglu.DifferentialEquations

section AcemogluGuerrieriJumpUnique

variable {E : AcemogluGuerrieri}

/-- Acemoglu, Exercise 20.16(5), MS p. 847, with uniqueness among all nearby paths. Under the
hypotheses of `exercise_20_16_5_nonlinear` there are `r, δ > 0` such that for `|χ₀ - χ*| < δ`,
`|κ₀ - 1| < δ` there are `ϕ₀` and a solution of (20.80) on `[0, ∞)` from `(ϕ₀, χ₀, κ₀)`, converging
to the rest point, staying within `r` of it and positive, and every solution of (20.80) on `[0, ∞)`
with `χ(0) = χ₀`, `κ(0) = κ₀` that stays within `r` of the rest point has `ϕ(0) = ϕ₀` and equals
it. -/
theorem exercise_20_16_5_jump_unique (hv : E.Valid) {n ρ θ a₁ a₂ : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁)))
    (htvc : (1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ χ₀ κ₀ : ℝ, |χ₀ - E.chiStar ρ θ a₁| < δ → |κ₀ - 1| < δ →
      ∃ (ϕ₀ : ℝ) (x : ℝ → Fin 3 → ℝ), x 0 = ![ϕ₀, χ₀, κ₀] ∧
        (∀ t, 0 ≤ t → HasDerivAt x (E.field n ρ θ a₁ a₂ (x t)) t) ∧
        Tendsto x atTop (𝓝 (E.restPoint n ρ θ a₁)) ∧
        (∀ t, 0 ≤ t → ‖x t - E.restPoint n ρ θ a₁‖ < r) ∧ (∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧
        ∀ y : ℝ → Fin 3 → ℝ, y 0 1 = χ₀ → y 0 2 = κ₀ →
          (∀ t, 0 ≤ t → HasDerivAt y (E.field n ρ θ a₁ a₂ (y t)) t) →
          (∀ t, 0 ≤ t → ‖y t - E.restPoint n ρ θ a₁‖ ≤ r) →
          y 0 0 = ϕ₀ ∧ ∀ t, 0 ≤ t → y t = x t := by
  have hε := acemogluGuerrieri_64_ne_one h64
  obtain ⟨-, -, -, -, hχ, hϕ⟩ := exercise_20_16_4 (n := n) (a₂ := a₂) hv hε hθ hP
  have hϕs := hϕ htvc
  have hα21 : 0 < 1 - E.α₂ := by linarith [hv.α₂_lt_one]
  have hα11 : 0 < 1 - E.α₁ := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  set xs := E.restPoint n ρ θ a₁ with hxsdef
  set m := min (E.phiStar n ρ θ a₁) (min (E.chiStar ρ θ a₁) 1)
  have hm : 0 < m := lt_min hϕs (lt_min hχ one_pos)
  have hxm : ∀ i, m ≤ xs i := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hF : HasStrictFDerivAt (E.field n ρ θ a₁ a₂) (fderiv ℝ (E.field n ρ θ a₁ a₂) xs) xs :=
    (acemogluGuerrieri_field_contDiffAt (n := n) (a₂ := a₂) hv hε hP).hasStrictFDerivAt
      one_ne_zero
  have hM := acemogluGuerrieri_jacobian hv hε hθ hP hF.hasFDerivAt
  have h12 : -(E.phiStar n ρ θ a₁ * (1 - E.α₁) * (ρ + θ * (a₁ / (1 - E.α₁))) /
      (θ * E.chiStar ρ θ a₁)) < 0 := by
    rw [neg_lt_zero]; positivity
  have hμ : -((1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁)))) < 0 := by
    have := acemogluGuerrieri_64_pos h64
    have e : (1 - E.ε) * (a₂ - (1 - E.α₂) * (a₁ / (1 - E.α₁))) =
        (1 - E.α₂) * ((1 - E.ε) * (a₂ / (1 - E.α₂) - a₁ / (1 - E.α₁))) := by
      field_simp
    rw [e, neg_lt_zero]
    exact mul_pos hα21 this
  obtain ⟨r, δ, hr, hrm, hδ, H⟩ := stableManifold_jump_coord (E.field n ρ θ a₁ a₂) _ xs hF
    (acemogluGuerrieri_field_restPoint hv hε hθ hP)
    (by rw [hM]; exact acemogluGuerrieri_saddle3_hyperbolic h12 hμ) 0
    (by rw [hM, acemogluGuerrieri_saddle3_stableEigenCount h12 hμ])
    (by rw [hM]; exact acemogluGuerrieri_saddle3_jump_not_mem h12 hμ) hm
  refine ⟨r, δ, hr, hδ, fun χ₀ κ₀ h1 h2 => ?_⟩
  have hj : ∀ w : Fin 3 → ℝ, (∀ j, j ≠ 0 → w j = ![0, χ₀, κ₀] j) ↔ w 1 = χ₀ ∧ w 2 = κ₀ := by
    intro w
    simp [Fin.forall_fin_succ]
  obtain ⟨x, hx0, hx, hxl, hxb, hxu⟩ := H ![0, χ₀, κ₀] (by
    intro j hj0
    fin_cases j
    · exact absurd rfl hj0
    · exact h1
    · exact h2)
  refine ⟨x 0 0, x, ?_, hx, hxl, hxb, fun t ht i => ?_, fun y hy1 hy2 hy hyb => ?_⟩
  · funext j
    fin_cases j
    · simp
    · exact ((hj _).1 hx0).1
    · exact ((hj _).1 hx0).2
  · have h3 := norm_le_pi_norm (x t - xs) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h3
    linarith [hxm i, hxb t ht, neg_abs_le (x t i - xs i)]
  · have h3 := hxu y ((hj _).2 ⟨hy1, hy2⟩) hy hyb
    exact ⟨by rw [h3 0 le_rfl], h3⟩

end AcemogluGuerrieriJumpUnique

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Trajectories of the detrended Ramsey system with a decaying forcing term

Acemoglu, *Introduction to Modern Economic Growth*, §20.1 (Exercise 20.6). Analysis of
`k̇ = F(k) − mk − z − a e^{−gt}`, `ż = z(φ(k) − r)/ε`, `φ = F'`, `g ≥ 0` (`krx_Trajectory`), the
detrended form of every Kongsamut–Rebelo–Xie equilibrium. No Inada condition is used; the steady
state `k*` with `φ(k*) = r` enters as a hypothesis where needed.

* `krx_traj_last_exit`, `krx_traj_trap`, `krx_traj_growth_ge`, `krx_traj_growth_le`: elementary
  crossing and comparison lemmas.
* `krx_traj_low`: a trajectory is eventually above every level `k₁` with `φ(k₁) > r`.
* `krx_traj_high`: at a level `k₂` with `m < φ(k₂) < r`, a trajectory is eventually below `k₂` or
  eventually above it.
* `krx_traj_z_bounded`: `z` is bounded when `k*` exists.
* `krx_traj_golden_false`: if `r ≤ m`, the discounted stock is bounded away from `0`.
* `krx_traj_tendsto`: if `m < r` and the discounted stock has lim inf `0`, then `k → k*`
  (for `a = 0` or `g > 0`).
* `krx_traj_tvc`: if `m < r` and the discounted stock has lim inf `0`, it tends to `0`
  (every `g ≥ 0`).
* `krx_traj_z_tendsto`: `z → F(k*) − mk*` when `k → k*`.
* `krx_traj_unique`: two trajectories from the same `k(0)` that satisfy the transversality condition
  coincide.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology

section DetrendedTrajectory

/-- A positive trajectory of `k̇ = F(k) − mk − z − a e^{−gt}`, `ż = z(φ(k) − r)/ε` on `[0, ∞)`,
with `φ = F' > 0` strictly decreasing, and `F(k) − kφ(k)` positive and increasing. -/
structure krx_Trajectory (F φ : ℝ → ℝ) (m r ε a g : ℝ) (k z : ℝ → ℝ) : Prop where
  ε_pos : 0 < ε
  g_nonneg : 0 ≤ g
  Fd : ∀ x, 0 < x → HasDerivAt F (φ x) x
  φ_pos : ∀ x, 0 < x → 0 < φ x
  φ_anti : StrictAntiOn φ (Ioi 0)
  φ_cont : ContinuousOn φ (Ioi 0)
  wage_pos : ∀ x, 0 < x → 0 < F x - x * φ x
  wage_mono : StrictMonoOn (fun x => F x - x * φ x) (Ioi 0)
  k_pos : ∀ t, 0 ≤ t → 0 < k t
  z_pos : ∀ t, 0 ≤ t → 0 < z t
  kd : ∀ t, 0 ≤ t → HasDerivAt k (F (k t) - m * k t - z t - a * Real.exp (-g * t)) t
  zd : ∀ t, 0 < t → HasDerivAt z (z t * ((φ (k t) - r) / ε)) t

/-- The last time at which a continuous path that ends below `b` is at `b`. -/
theorem krx_traj_last_exit {k : ℝ → ℝ} {b s t : ℝ} (hst : s ≤ t) (hc : ContinuousOn k (Icc s t))
    (hs : b ≤ k s) (ht : k t < b) :
    ∃ u, s ≤ u ∧ u < t ∧ k u = b ∧ ∀ v, u < v → v ≤ t → k v < b := by
  set S := Icc s t ∩ k ⁻¹' Ici b with hS
  have hcl : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨s, ⟨le_rfl, hst⟩, hs⟩
  obtain ⟨u, ⟨⟨hsu, hut⟩, hub⟩, hmax⟩ := hcl.exists_isGreatest hne
  have hub' : b ≤ k u := hub
  have hlt : u < t := lt_of_le_of_ne hut fun h => by rw [h] at hub'; linarith
  have hafter : ∀ v, u < v → v ≤ t → k v < b := fun v hv hvt => by
    by_contra hcon
    have := hmax ⟨⟨hsu.trans hv.le, hvt⟩, not_lt.mp hcon⟩
    linarith
  refine ⟨u, hsu, hlt, le_antisymm ?_ hub', hafter⟩
  by_contra hcon
  have hcon' : b < k u := not_le.mp hcon
  obtain ⟨v, hv, hvb⟩ := intermediate_value_Ioo' hlt.le
    (hc.mono (Icc_subset_Icc hsu le_rfl)) ⟨ht, hcon'⟩
  exact absurd (hafter v hv.1 hv.2.le) (by rw [hvb]; exact lt_irrefl b)

/-- A right local maximum has nonpositive derivative. -/
theorem krx_traj_deriv_nonpos {k : ℝ → ℝ} {v u t : ℝ} (hut : u < t) (hd : HasDerivAt k v u)
    (h : ∀ x, u < x → x ≤ t → k x ≤ k u) : v ≤ 0 := by
  have h1 : Tendsto (slope k u) (𝓝[>] u) (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono u fun x hx => ne_of_gt hx)
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT hut] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [h x hx.1 hx.2]) (by linarith [hx.1])

/-- **Trapping.** If `k(s) ≤ b` and `k` has negative derivative whenever it is at `b` after having
stayed below `b` since `s`, then `k ≤ b` on `[s, ∞)`. -/
theorem krx_traj_trap {k : ℝ → ℝ} {b s : ℝ} (hc : ContinuousOn k (Ici s)) (hs : k s ≤ b)
    (h : ∀ t, s ≤ t → (∀ u, s ≤ u → u ≤ t → k u ≤ b) → k t = b →
      ∃ v < 0, HasDerivAt k v t) : ∀ t, s ≤ t → k t ≤ b := by
  intro T hT
  set S := {t | ∀ u, s ≤ u → u ≤ t → k u ≤ b} with hS
  have hclosed : IsClosed (S ∩ Icc s T) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxI : x ∈ Icc s T := by
      have := closure_mono (inter_subset_right : S ∩ Icc s T ⊆ Icc s T) hx
      rwa [isClosed_Icc.closure_eq] at this
    refine ⟨fun u hsu hux => ?_, hxI⟩
    rcases hux.lt_or_eq with hlt | heq
    · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hx (Ioi u) (Ioi_mem_nhds hlt)
      exact hy2.1 u hsu (le_of_lt hy1)
    · subst heq
      have h1 : Tendsto k (𝓝[S ∩ Icc s T] u) (𝓝 (k u)) :=
        (hc u hsu).mono_left (nhdsWithin_mono u fun y hy => hy.2.1)
      have : (𝓝[S ∩ Icc s T] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
      refine le_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hy.1 y hy.2.1 le_rfl
  have hsub := hclosed.Icc_subset_of_forall_exists_gt (a := s) (b := T)
    (fun u h1 h2 => by rw [le_antisymm h2 h1]; exact hs) (fun x hx y hy => by
      obtain ⟨hxS, hxs, hxT⟩ := hx
      have hxy : x < y := hy
      have hev : ∀ᶠ t in 𝓝[>] x, k t ≤ b := by
        rcases (hxS x hxs le_rfl).lt_or_eq with hlt | heq
        · have h1 : Tendsto k (𝓝[>] x) (𝓝 (k x)) :=
            (hc x hxs).mono_left (nhdsWithin_mono x fun y hy => hxs.trans (le_of_lt hy))
          filter_upwards [h1.eventually_lt_const hlt] with t ht using ht.le
        · obtain ⟨v, hv, hd⟩ := h x hxs hxS heq
          have h1 : Tendsto (slope k x) (𝓝[>] x) (𝓝 v) :=
            (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
              (nhdsWithin_mono x fun y hy => ne_of_gt hy)
          filter_upwards [h1.eventually_lt_const hv, self_mem_nhdsWithin] with t ht htx
          have htx' : x < t := htx
          rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr htx')] at ht
          linarith
      obtain ⟨w, hw, hwS⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
      have hw' : x < w := hw
      refine ⟨min w y, fun u hsu huw => ?_, lt_min hw' hxy, min_le_right _ _⟩
      rcases le_or_gt u x with hux | hux
      · exact hxS u hsu hux
      · exact hwS ⟨hux, huw.trans (min_le_left _ _)⟩)
  exact hsub ⟨hT, le_rfl⟩ T hT le_rfl

/-- Growth at a rate of at least `c`. -/
theorem krx_traj_growth_ge {z w : ℝ → ℝ} {c s t : ℝ} (hst : s ≤ t)
    (hz : ∀ u, s ≤ u → u ≤ t → 0 < z u) (hd : ∀ u, s ≤ u → u ≤ t → HasDerivAt z (z u * w u) u)
    (hw : ∀ u, s ≤ u → u ≤ t → c ≤ w u) : z s * Real.exp (c * (t - s)) ≤ z t := by
  have hd2 : ∀ u, s ≤ u → u ≤ t → HasDerivAt (fun u => z u * Real.exp (-c * (u - s)))
      (z u * (w u - c) * Real.exp (-c * (u - s))) u := fun u h1 h2 => by
    have he : HasDerivAt (fun u => Real.exp (-c * (u - s))) (Real.exp (-c * (u - s)) * (-c)) u := by
      simpa using (((hasDerivAt_id u).sub_const s).const_mul (-c)).exp
    exact ((hd u h1 h2).mul he).congr_deriv (by ring)
  have hmono : MonotoneOn (fun u => z u * Real.exp (-c * (u - s))) (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun u hu => (hd2 u hu.1 hu.2).continuousAt.continuousWithinAt) (fun u hu => ?_)
      fun u hu => ?_
    · rw [interior_Icc] at hu
      exact (hd2 u hu.1.le hu.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [(hd2 u hu.1.le hu.2.le).deriv]
      have := hz u hu.1.le hu.2.le
      have := hw u hu.1.le hu.2.le
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
  have h1 := hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h1
  calc z s * Real.exp (c * (t - s))
      ≤ z t * Real.exp (-c * (t - s)) * Real.exp (c * (t - s)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = z t := by
        rw [mul_assoc, ← Real.exp_add, show -c * (t - s) + c * (t - s) = 0 by ring,
          Real.exp_zero, mul_one]

/-- Growth at a rate of at most `c`. -/
theorem krx_traj_growth_le {z w : ℝ → ℝ} {c s t : ℝ} (hst : s ≤ t)
    (hz : ∀ u, s ≤ u → u ≤ t → 0 < z u) (hd : ∀ u, s ≤ u → u ≤ t → HasDerivAt z (z u * w u) u)
    (hw : ∀ u, s ≤ u → u ≤ t → w u ≤ c) : z t ≤ z s * Real.exp (c * (t - s)) := by
  have h := krx_traj_growth_ge (z := fun u => (z u)⁻¹) (w := fun u => -w u) (c := -c) hst
    (fun u h1 h2 => inv_pos.mpr (hz u h1 h2))
    (fun u h1 h2 => by
      have h0 := (hz u h1 h2).ne'
      exact ((hd u h1 h2).inv h0).congr_deriv (by field_simp))
    (fun u h1 h2 => neg_le_neg (hw u h1 h2))
  have hzt := hz t hst le_rfl
  have hzs := hz s le_rfl hst
  have h2 := mul_le_mul_of_nonneg_left h (mul_pos hzs hzt).le
  have e1 : z s * z t * ((z s)⁻¹ * Real.exp (-c * (t - s))) =
      z t * Real.exp (-c * (t - s)) := by field_simp
  have e2 : z s * z t * (z t)⁻¹ = z s := by field_simp
  rw [e1, e2] at h2
  calc z t = z t * Real.exp (-c * (t - s)) * Real.exp (c * (t - s)) := by
        rw [mul_assoc, ← Real.exp_add, show -c * (t - s) + c * (t - s) = 0 by ring,
          Real.exp_zero, mul_one]
    _ ≤ z s * Real.exp (c * (t - s)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- A path whose derivative is eventually at most `−1` is not eventually positive. -/
theorem krx_traj_not_falling {k v : ℝ → ℝ} {T : ℝ} (hd : ∀ t, T ≤ t → HasDerivAt k (v t) t)
    (hv : ∀ t, T ≤ t → v t ≤ -1) (hpos : ∀ t, T ≤ t → 0 < k t) : False := by
  have hanti : AntitoneOn (fun t => k t + t) (Ici T) := by
    have hd2 : ∀ t, T ≤ t → HasDerivAt (fun t => k t + t) (v t + 1) t := fun t ht =>
      (hd t ht).add (hasDerivAt_id' t)
    refine antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hd2 t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hd2 t (le_of_lt ht)).deriv]
      linarith [hv t (le_of_lt ht)]
  have h0 := hpos T le_rfl
  have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith : T ≤ T + k T))
    (by linarith)
  have h2 := hpos (T + k T) (by linarith)
  simp only at h1
  linarith

/-- `F` is strictly increasing on `(0, ∞)`. -/
theorem krx_traj_F_mono {F φ k z : ℝ → ℝ} {m r ε a g : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) : StrictMonoOn F (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (h.Fd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(h.Fd x hx).deriv]
  exact h.φ_pos x hx

/-- On `(0, b]`, `F(k) − mk − a e^{−gt} ≤ F(b) + |m|b + |a|`. -/
theorem krx_traj_drift_le {F φ k z : ℝ → ℝ} {m r ε a g b : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) {x t : ℝ} (hx : 0 < x) (hxb : x ≤ b) (ht : 0 ≤ t) :
    F x - m * x - a * Real.exp (-g * t) ≤ F b + |m| * b + |a| := by
  have h1 : F x ≤ F b := (krx_traj_F_mono h).monotoneOn hx (hx.trans_le hxb) hxb
  have h2 : -(m * x) ≤ |m| * b := by
    have := neg_abs_le m
    have := abs_nonneg m
    nlinarith
  have h3 : Real.exp (-g * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg h.g_nonneg ht]
  have h4 : -(a * Real.exp (-g * t)) ≤ |a| := by
    have := neg_abs_le a
    have := abs_nonneg a
    nlinarith [Real.exp_pos (-g * t)]
  linarith

/-- The forcing term is eventually small when `g ≠ 0`. -/
theorem krx_traj_forcing {a g : ℝ} (hg : a = 0 ∨ 0 < g) :
    Tendsto (fun t => a * Real.exp (-g * t)) atTop (𝓝 0) := by
  rcases hg with h | h
  · simp [h]
  · simpa using (krx_exp_neg_tendsto h).const_mul a

/-- Algebra of an excursion below a level: `z₀ ≥ ζ − a₀`, growth of `z` at rate `≥ c`. -/
theorem krx_traj_alg_low {ζ a0 g c τ z0 z1 : ℝ} (hc : 0 < c) (hg : 0 ≤ g) (hτ : 0 < τ)
    (hz0 : 0 < z0) (h0 : ζ - a0 ≤ z0) (h1 : z0 * Real.exp (c * τ) ≤ z1)
    (hs : ζ ≤ 0 ∨ g = 0 ∨ a0 * (1 + g / c) < ζ) :
    ζ - a0 * Real.exp (-g * τ) < z1 := by
  have hP : c * τ + 1 ≤ Real.exp (c * τ) := Real.add_one_le_exp _
  have hq0 : 0 < Real.exp (-g * τ) := Real.exp_pos _
  have hq1 : Real.exp (-g * τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hg hτ.le]
  have hq : -g * τ + 1 ≤ Real.exp (-g * τ) := Real.add_one_le_exp _
  set P := Real.exp (c * τ)
  set q := Real.exp (-g * τ)
  have hcτ : 0 < c * τ := mul_pos hc hτ
  have hz01 : z0 < z1 := by nlinarith
  rcases le_or_gt a0 0 with ha | ha
  · nlinarith
  rcases hs with hs | hs | hs
  · nlinarith [mul_pos ha hq0]
  · have : q = 1 := by simp only [q, hs, neg_zero, zero_mul, Real.exp_zero]
    rw [this]; linarith
  · have h2 : a0 * (g * τ) ≤ a0 * (g / c) * (P - 1) := by
      have : g * τ = g / c * (c * τ) := by field_simp
      rw [this, mul_assoc]
      have h3 : g / c * (c * τ) ≤ g / c * (P - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hg hc.le)
      exact mul_le_mul_of_nonneg_left h3 ha.le
    have h3 : a0 * (1 - q) ≤ a0 * (g * τ) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    have h4 : a0 * (1 + g / c) * (P - 1) < ζ * (P - 1) :=
      mul_lt_mul_of_pos_right hs (by linarith)
    have h5 : (ζ - a0) * P ≤ z0 * P := mul_le_mul_of_nonneg_right h0 (by linarith)
    nlinarith

/-- Algebra of an excursion above a level: `z₀ ≤ ζ − a₀`, decay of `z` at rate `≥ c`. -/
theorem krx_traj_alg_high {ζ a0 g c τ z0 z1 : ℝ} (hc : 0 < c) (hg : 0 ≤ g) (hτ : 0 < τ)
    (hz0 : 0 < z0) (h0 : z0 ≤ ζ - a0) (h1 : z1 ≤ z0 * Real.exp (-c * τ))
    (hs : -a0 * (g / c) < ζ) : z1 < ζ - a0 * Real.exp (-g * τ) := by
  have hp0 : 0 < Real.exp (-c * τ) := Real.exp_pos _
  have hP : c * τ + 1 ≤ Real.exp (c * τ) := Real.add_one_le_exp _
  have hPp : Real.exp (c * τ) * Real.exp (-c * τ) = 1 := by
    rw [← Real.exp_add, show c * τ + -c * τ = 0 by ring, Real.exp_zero]
  have hq : Real.exp (-c * τ) * ((c - g) * τ + 1) ≤ Real.exp (-g * τ) := by
    have h2 : Real.exp (-g * τ) = Real.exp (-c * τ) * Real.exp ((c - g) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp0.le
  have hq1 : Real.exp (-g * τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hg hτ.le]
  set P := Real.exp (c * τ)
  set p := Real.exp (-c * τ)
  set q := Real.exp (-g * τ)
  have hcτ : 0 < c * τ := mul_pos hc hτ
  have h1p : p * (c * τ) ≤ 1 - p := by nlinarith
  have hp1 : p < 1 := by nlinarith [mul_pos hp0 hcτ]
  rcases le_or_gt 0 a0 with ha | ha
  · nlinarith
  · have hb : 0 < -a0 := by linarith
    have e : -a0 * (g * τ) = -a0 * (g / c) * (c * τ) := by field_simp
    have h2 : -a0 * (g * τ) < ζ * (c * τ) := by
      rw [e]; exact mul_lt_mul_of_pos_right hs hcτ
    have h3 : p * (-a0 * (g * τ)) < p * (ζ * (c * τ)) := mul_lt_mul_of_pos_left h2 hp0
    have h4 : -a0 * (p - q) ≤ -a0 * (p * (g * τ)) := by
      refine mul_le_mul_of_nonneg_left ?_ hb.le
      nlinarith [mul_pos hp0 hcτ]
    have hζ : 0 < ζ := by
      have : 0 ≤ -a0 * (g / c) := mul_nonneg hb.le (div_nonneg hg hc.le)
      linarith
    have h5 : ζ * (p * (c * τ)) ≤ ζ * (1 - p) := mul_le_mul_of_nonneg_left h1p hζ.le
    have h6 : z0 * p ≤ (ζ - a0) * p := mul_le_mul_of_nonneg_right h0 hp0.le
    nlinarith

/-- A trajectory cannot stay below a level `k₁` with `φ(k₁) > r`: consumption would explode. -/
theorem krx_traj_not_stuck {F φ k z : ℝ → ℝ} {m r ε a g k1 T : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hk1 : 0 < k1) (hr : r < φ k1) (hT : 0 < T)
    (hle : ∀ t, T ≤ t → k t ≤ k1) : False := by
  set c := (φ k1 - r) / ε with hc
  have hcpos : 0 < c := div_pos (by linarith) h.ε_pos
  have hw : ∀ t, T ≤ t → c ≤ (φ (k t) - r) / ε := fun t ht => by
    have := h.φ_anti.antitoneOn (h.k_pos t (hT.le.trans ht)) hk1 (hle t ht)
    exact div_le_div_of_nonneg_right (by linarith) h.ε_pos.le
  set M := F k1 + |m| * k1 + |a| + 1 with hM
  have hzT := h.z_pos T hT.le
  have hlim : Tendsto (fun t => z T * Real.exp (c * (t - T))) atTop atTop := by
    refine Tendsto.const_mul_atTop hzT (Real.tendsto_exp_atTop.comp ?_)
    exact Tendsto.const_mul_atTop hcpos (tendsto_atTop_add_const_right _ _ tendsto_id)
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop M)
  have hTT : ∀ t, max T T1 ≤ t → T ≤ t := fun t ht => (le_max_left _ _).trans ht
  refine krx_traj_not_falling (k := k) (T := max T T1)
    (fun t ht => h.kd t (hT.le.trans (hTT t ht))) (fun t ht => ?_)
    fun t ht => h.k_pos t (hT.le.trans (hTT t ht))
  have h1 := krx_traj_growth_ge (z := z) (w := fun t => (φ (k t) - r) / ε) (c := c)
    (hTT t ht) (fun u h1 _ => h.z_pos u (hT.le.trans h1))
    (fun u h1 _ => h.zd u (hT.trans_le h1)) fun u h1 _ => hw u h1
  have h2 := hT1 t ((le_max_right _ _).trans ht)
  have h0 : 0 ≤ t := hT.le.trans (hTT t ht)
  have h3 := krx_traj_drift_le h (t := t) (h.k_pos t h0) (hle t (hTT t ht)) h0
  linarith

/-- **Lower levels.** If `φ(k₁) > r`, every trajectory is eventually above `k₁` (`g ≥ 0`). -/
theorem krx_traj_low {F φ k z : ℝ → ℝ} {m r ε a g k1 : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hk1 : 0 < k1) (hr : r < φ k1) :
    ∀ᶠ t in atTop, k1 ≤ k t := by
  set c := (φ k1 - r) / ε with hc
  have hcpos : 0 < c := div_pos (by linarith) h.ε_pos
  set ζ := F k1 - m * k1 with hζ
  have hsmall : ∀ᶠ t in atTop, ζ ≤ 0 ∨ g = 0 ∨ a * Real.exp (-g * t) * (1 + g / c) < ζ := by
    rcases le_or_gt ζ 0 with h1 | h1
    · exact Eventually.of_forall fun t => Or.inl h1
    rcases h.g_nonneg.eq_or_lt with h2 | h2
    · exact Eventually.of_forall fun t => Or.inr (Or.inl h2.symm)
    have h3 := (krx_traj_forcing (a := a) (Or.inr h2)).mul_const (1 + g / c)
    rw [zero_mul] at h3
    filter_upwards [h3.eventually_lt_const h1] with t ht using Or.inr (Or.inr ht)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  by_contra hcon
  have hfreq : ∃ᶠ t in atTop, k t < k1 := by
    simpa only [not_eventually, not_le] using hcon
  obtain ⟨b1, hb1, hkb1⟩ := (frequently_atTop.mp hfreq) (max T 1)
  have hb1T : T ≤ b1 := (le_max_left _ _).trans hb1
  have hb10 : 0 < b1 := one_pos.trans_le ((le_max_right _ _).trans hb1)
  by_cases hall : ∀ t, b1 ≤ t → k t ≤ k1
  · exact krx_traj_not_stuck h hk1 hr hb10 hall
  push Not at hall
  obtain ⟨t3, ht3, hkt3⟩ := hall
  obtain ⟨b, hb, hkb⟩ := (frequently_atTop.mp hfreq) t3
  have hkc : ContinuousOn k (Ici 0) := fun t ht => (h.kd t ht).continuousAt.continuousWithinAt
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := krx_traj_last_exit hb
    (hkc.mono fun x hx => (hb10.le.trans ht3).trans hx.1) hkt3.le hkb
  have hu0 : 0 < u := hb10.trans_le (ht3.trans hu1)
  have hd0 : F k1 - m * k1 - z u - a * Real.exp (-g * u) ≤ 0 := by
    have := krx_traj_deriv_nonpos hu2 (h.kd u hu0.le) fun x h1 h2 => by
      rw [hu3]; exact (hu4 x h1 h2).le
    rwa [hu3] at this
  refine krx_traj_not_stuck h hk1 hr (hu0.trans hu2) (krx_traj_trap (s := b) (b := k1)
    (hkc.mono fun x hx => (hu0.trans hu2).le.trans hx) hkb.le fun t ht hhist hkt => ?_)
  have hut : u < t := hu2.trans_le ht
  refine ⟨_, ?_, h.kd t (hu0.trans hut).le⟩
  rw [hkt]
  have hbelow : ∀ v, u ≤ v → v ≤ t → k v ≤ k1 := fun v h1 h2 => by
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3, hu3]
    rcases le_or_gt v b with h4 | h4
    · exact (hu4 v h3 h4).le
    · exact hhist v h4.le h2
  have hgrow := krx_traj_growth_ge (z := z) (w := fun t => (φ (k t) - r) / ε) (c := c)
    hut.le (fun v h1 _ => h.z_pos v (hu0.le.trans h1))
    (fun v h1 _ => h.zd v (hu0.trans_le h1)) fun v h1 h2 => by
      have := h.φ_anti.antitoneOn (h.k_pos v (hu0.le.trans h1)) hk1 (hbelow v h1 h2)
      exact div_le_div_of_nonneg_right (by linarith) h.ε_pos.le
  have halg := krx_traj_alg_low (ζ := ζ) (a0 := a * Real.exp (-g * u)) hcpos h.g_nonneg
    (sub_pos.mpr hut) (h.z_pos u hu0.le) (by linarith) hgrow
    (hT u (hb1T.trans (ht3.trans hu1)))
  have e : a * Real.exp (-g * u) * Real.exp (-g * (t - u)) = a * Real.exp (-g * t) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e] at halg
  linarith

/-- **Upper levels.** If `φ(k₂) < r` and `F(k₂) > mk₂`, every trajectory is eventually below
`k₂` or eventually above it (`g ≥ 0`). -/
theorem krx_traj_high {F φ k z : ℝ → ℝ} {m r ε a g k2 : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hk2 : 0 < k2) (hr : φ k2 < r)
    (hζ : 0 < F k2 - m * k2) :
    (∀ᶠ t in atTop, k t ≤ k2) ∨ ∀ᶠ t in atTop, k2 ≤ k t := by
  set c := (r - φ k2) / ε with hc
  have hcpos : 0 < c := div_pos (by linarith) h.ε_pos
  have hsmall : ∀ᶠ t in atTop, -(a * Real.exp (-g * t)) * (g / c) < F k2 - m * k2 := by
    rcases h.g_nonneg.eq_or_lt with h2 | h2
    · refine Eventually.of_forall fun t => ?_
      rw [← h2]; simpa using hζ
    have h3 := (krx_traj_forcing (a := a) (Or.inr h2)).neg.mul_const (g / c)
    rw [neg_zero, zero_mul] at h3
    exact h3.eventually_lt_const hζ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hf1, hf2⟩ := hcon
  have hf1' : ∃ᶠ t in atTop, k2 < k t := by simpa only [not_eventually, not_le] using hf1
  have hf2' : ∃ᶠ t in atTop, k t < k2 := by simpa only [not_eventually, not_le] using hf2
  obtain ⟨t3, ht3, hkt3⟩ := (frequently_atTop.mp hf2') (max T 1)
  have ht3T : T ≤ t3 := (le_max_left _ _).trans ht3
  have ht30 : 0 < t3 := one_pos.trans_le ((le_max_right _ _).trans ht3)
  obtain ⟨b, hb, hkb⟩ := (frequently_atTop.mp hf1') t3
  have hkc : ContinuousOn (fun t => -k t) (Ici 0) := fun t ht =>
    (h.kd t ht).neg.continuousAt.continuousWithinAt
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := krx_traj_last_exit (k := fun t => -k t) (b := -k2) hb
    (hkc.mono fun x hx => ht30.le.trans hx.1) (neg_le_neg hkt3.le) (neg_lt_neg hkb)
  have hu0 : 0 < u := ht30.trans_le hu1
  have hu3' : k u = k2 := neg_injective hu3
  have hd0 : -(F k2 - m * k2 - z u - a * Real.exp (-g * u)) ≤ 0 := by
    have := krx_traj_deriv_nonpos hu2 (h.kd u hu0.le).neg fun x h1 h2 => by
      have := hu4 x h1 h2
      simp only [Pi.neg_apply, hu3']
      exact this.le
    rwa [hu3'] at this
  have hstay := krx_traj_trap (k := fun t => -k t) (s := b) (b := -k2)
    (hkc.mono fun x hx => (hu0.trans hu2).le.trans hx) (neg_lt_neg hkb).le
    fun t ht hhist hkt => by
      have hut : u < t := hu2.trans_le ht
      refine ⟨_, ?_, (h.kd t (hu0.trans hut).le).neg⟩
      have hkt' : k t = k2 := neg_injective hkt
      rw [hkt']
      have habove : ∀ v, u ≤ v → v ≤ t → k2 ≤ k v := fun v h1 h2 => by
        rcases h1.eq_or_lt with h3 | h3
        · rw [← h3, hu3']
        rcases le_or_gt v b with h4 | h4
        · exact (neg_lt_neg_iff.mp (hu4 v h3 h4)).le
        · exact neg_le_neg_iff.mp (hhist v h4.le h2)
      have hdecay := krx_traj_growth_le (z := z) (w := fun t => (φ (k t) - r) / ε) (c := -c)
        hut.le (fun v h1 _ => h.z_pos v (hu0.le.trans h1))
        (fun v h1 _ => h.zd v (hu0.trans_le h1)) fun v h1 h2 => by
          have := h.φ_anti.antitoneOn hk2 (h.k_pos v (hu0.le.trans h1)) (habove v h1 h2)
          rw [hc, ← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) h.ε_pos.le
      have halg := krx_traj_alg_high (ζ := F k2 - m * k2) (a0 := a * Real.exp (-g * u)) hcpos
        h.g_nonneg (sub_pos.mpr hut) (h.z_pos u hu0.le) (by linarith) hdecay
        (hT u (ht3T.trans hu1))
      have e : a * Real.exp (-g * u) * Real.exp (-g * (t - u)) = a * Real.exp (-g * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [e] at halg
      linarith
  obtain ⟨t4, ht4, hkt4⟩ := (frequently_atTop.mp hf2') b
  have := hstay t4 ht4
  linarith

/-- With a steady state `φ(k*) = r`, consumption `z` is bounded for late `t`. -/
theorem krx_traj_z_bounded {F φ k z : ℝ → ℝ} {m r ε a g ks : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hks : 0 < ks) (hr : φ ks = r) :
    ∃ B, 0 < B ∧ ∀ t, 1 ≤ t → z t ≤ B := by
  set M := F ks + |m| * ks + |a| with hM
  refine ⟨max (z 1) (M + 1), (h.z_pos 1 zero_le_one).trans_le (le_max_left _ _), ?_⟩
  set B := max (z 1) (M + 1) with hB
  by_contra hcon
  push Not at hcon
  obtain ⟨t2, ht2, hzt2⟩ := hcon
  have hzc : ContinuousOn (fun t => -z t) (Icc 1 t2) := fun t ht =>
    (h.zd t (one_pos.trans_le ht.1)).neg.continuousAt.continuousWithinAt
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := krx_traj_last_exit (k := fun t => -z t) (b := -B) ht2 hzc
    (neg_le_neg (le_max_left _ _)) (neg_lt_neg hzt2)
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hzs : z s = B := neg_injective hs3
  have hzspos := h.z_pos s hs0.le
  have hks1 : k s ≤ ks := by
    have h1 := krx_traj_deriv_nonpos hs2 (h.zd s hs0).neg fun x h1 h2 => by
      have := hs4 x h1 h2
      simp only [Pi.neg_apply, hzs]
      exact this.le
    have h2 : 0 ≤ (φ (k s) - r) / ε := by
      by_contra hneg
      have := mul_neg_of_pos_of_neg hzspos (not_le.mp hneg)
      linarith
    have h3 : 0 ≤ φ (k s) - r := by
      by_contra hneg
      have := div_neg_of_neg_of_pos (not_le.mp hneg) h.ε_pos
      linarith
    by_contra hgt
    have := h.φ_anti hks (h.k_pos s hs0.le) (not_le.mp hgt)
    linarith
  have hkc : ContinuousOn k (Ici s) := fun t ht =>
    (h.kd t (hs0.le.trans ht)).continuousAt.continuousWithinAt
  have hzge : ∀ t, s ≤ t → (∀ u, s ≤ u → u ≤ t → k u ≤ ks) → B ≤ z t := fun t ht hh => by
    have := krx_traj_growth_ge (z := z) (w := fun t => (φ (k t) - r) / ε) (c := 0) ht
      (fun v h1 _ => h.z_pos v (hs0.le.trans h1)) (fun v h1 _ => h.zd v (hs0.trans_le h1))
      fun v h1 h2 => by
        have := h.φ_anti.antitoneOn (h.k_pos v (hs0.le.trans h1)) hks (hh v h1 h2)
        exact div_nonneg (by linarith) h.ε_pos.le
    rwa [zero_mul, Real.exp_zero, mul_one, hzs] at this
  have hdrift : ∀ t, s ≤ t → (∀ u, s ≤ u → u ≤ t → k u ≤ ks) →
      F (k t) - m * k t - z t - a * Real.exp (-g * t) ≤ -1 := fun t ht hh => by
    have h1 := hzge t ht hh
    have h2 := krx_traj_drift_le h (h.k_pos t (hs0.le.trans ht)) (hh t ht le_rfl)
      (hs0.le.trans ht)
    have h3 : M + 1 ≤ B := le_max_right _ _
    linarith
  have hstay := krx_traj_trap hkc hks1 fun t ht hh _ =>
    ⟨_, (hdrift t ht hh).trans_lt (by norm_num), h.kd t (hs0.le.trans ht)⟩
  exact krx_traj_not_falling (fun t ht => h.kd t (hs0.le.trans ht))
    (fun t ht => hdrift t ht fun u h1 _ => hstay u h1) fun t ht => h.k_pos t (hs0.le.trans ht)

/-- The discounted stock `e·k` has derivative `e(F(k) − kφ(k) − z − a e^{−gt})`. -/
theorem krx_traj_stock_hasDerivAt {F φ k z e : ℝ → ℝ} {m r ε a g : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => e t * k t)
      (e t * (F (k t) - k t * φ (k t) - z t - a * Real.exp (-g * t))) t :=
  ((hed t ht).mul (h.kd t ht.le)).congr_deriv (by ring)

/-- If `k` is eventually below a level `k₂` with `φ(k₂) > m`, the discounted stock tends to
`0`. -/
theorem krx_traj_tvc_of_below {F φ k z e : ℝ → ℝ} {m r ε a g k2 : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hk2 : 0 < k2)
    (hm : m < φ k2) (hle : ∀ᶠ t in atTop, k t ≤ k2) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hle
  set T := max T0 1 with hT
  have hTpos : 0 < T := one_pos.trans_le (le_max_right _ _)
  set c := φ k2 - m with hc
  have hcpos : 0 < c := by linarith
  have hbound : ∀ t, T ≤ t → e t ≤ e T * Real.exp (-c * (t - T)) := fun t ht =>
    krx_traj_growth_le (w := fun t => m - φ (k t)) ht (fun u h1 _ => he u (hTpos.le.trans h1))
      (fun u h1 _ => hed u (hTpos.trans_le h1)) fun u h1 _ => by
        have := h.φ_anti.antitoneOn (h.k_pos u (hTpos.le.trans h1)) hk2
          (hT0 u ((le_max_left _ _).trans h1))
        linarith
  have hlim : Tendsto (fun t => e T * Real.exp (-c * (t - T)) * k2) atTop (𝓝 0) := by
    have h1 := (krx_exp_neg_tendsto hcpos).const_mul (e T * Real.exp (c * T) * k2)
    rw [mul_zero] at h1
    refine h1.congr fun t => ?_
    rw [show -c * (t - T) = c * T + -c * t by ring, Real.exp_add]; ring
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 0] with t ht using
      (mul_pos (he t ht) (h.k_pos t ht)).le
  · filter_upwards [eventually_ge_atTop T] with t ht
    have ht0 := hTpos.le.trans ht
    exact mul_le_mul (hbound t ht) (hT0 t ((le_max_left _ _).trans ht)) (h.k_pos t ht0).le
      (mul_pos (he T hTpos.le) (Real.exp_pos _)).le

/-- If `k` is eventually above a level `k₂` with `φ(k₂) < r`, then `z → 0`. -/
theorem krx_traj_z_zero {F φ k z : ℝ → ℝ} {m r ε a g k2 : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hk2 : 0 < k2) (hr : φ k2 < r)
    (hge : ∀ᶠ t in atTop, k2 ≤ k t) : Tendsto z atTop (𝓝 0) := by
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hge
  set T := max T0 1 with hT
  have hTpos : 0 < T := one_pos.trans_le (le_max_right _ _)
  set c := (r - φ k2) / ε with hc
  have hcpos : 0 < c := div_pos (by linarith) h.ε_pos
  have hlim : Tendsto (fun t => z T * Real.exp (-c * (t - T))) atTop (𝓝 0) := by
    have h1 := (krx_exp_neg_tendsto hcpos).const_mul (z T * Real.exp (c * T))
    rw [mul_zero] at h1
    refine h1.congr fun t => ?_
    rw [show -c * (t - T) = c * T + -c * t by ring, Real.exp_add]; ring
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 0] with t ht using (h.z_pos t ht).le
  · filter_upwards [eventually_ge_atTop T] with t ht
    refine krx_traj_growth_le (w := fun t => (φ (k t) - r) / ε) ht
      (fun u h1 _ => h.z_pos u (hTpos.le.trans h1)) (fun u h1 _ => h.zd u (hTpos.trans_le h1))
      fun u h1 _ => ?_
    have h2 := hT0 u ((le_max_left _ _).trans h1)
    have := h.φ_anti.antitoneOn hk2 (h.k_pos u (hTpos.le.trans h1)) h2
    rw [hc, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) h.ε_pos.le

/-- If the discounted stock is nondecreasing from some date, its lim inf is positive. -/
theorem krx_traj_liminf_of_mono {F φ k z e : ℝ → ℝ} {m r ε a g T : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hT : 0 < T)
    (hy : ∀ t, T ≤ t → 0 ≤ F (k t) - k t * φ (k t) - z t - a * Real.exp (-g * t)) :
    ∃ η > 0, ∀ᶠ t in atTop, η ≤ e t * k t := by
  refine ⟨e T * k T, mul_pos (he T hT.le) (h.k_pos T hT.le), ?_⟩
  have hmono : MonotoneOn (fun t => e t * k t) (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) (fun t ht =>
      (krx_traj_stock_hasDerivAt h hed (hT.trans_le ht)).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (krx_traj_stock_hasDerivAt h hed
        (hT.trans ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have ht' : T < t := ht
      rw [(krx_traj_stock_hasDerivAt h hed (hT.trans ht')).deriv]
      exact mul_nonneg (he t (hT.trans ht').le).le (hy t ht'.le)
  filter_upwards [eventually_ge_atTop T] with t ht
  exact hmono (mem_Ici.mpr le_rfl) ht ht

/-- **Over-accumulation.** If `k` is eventually above a level `k₂` with `φ(k₂) < r` (and the
forcing term vanishes), the discounted stock is eventually bounded away from `0`. -/
theorem krx_traj_not_above {F φ k z e : ℝ → ℝ} {m r ε a g k2 : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hag : a = 0 ∨ 0 < g) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hk2 : 0 < k2) (hr : φ k2 < r)
    (hge : ∀ᶠ t in atTop, k2 ≤ k t) : ∃ η > 0, ∀ᶠ t in atTop, η ≤ e t * k t := by
  have hz := (krx_traj_z_zero h hk2 hr hge).add (krx_traj_forcing hag)
  rw [add_zero] at hz
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hz.eventually_lt_const (h.wage_pos k2 hk2)).and hge)
  refine krx_traj_liminf_of_mono h he hed (T := max T 1) (one_pos.trans_le (le_max_right _ _))
    fun t ht => ?_
  obtain ⟨h1, h2⟩ := hT t ((le_max_left _ _).trans ht)
  have h3 := h.wage_mono.monotoneOn hk2 (hk2.trans_le h2) h2
  linarith

/-- **Convergence.** Let `φ(k*) = r > m`, with `a = 0` or `g > 0`. A trajectory whose discounted
stock has lim inf `0` converges: `k → k*`. -/
theorem krx_traj_tendsto {F φ k z e : ℝ → ℝ} {m r ε a g ks : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hag : a = 0 ∨ 0 < g) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hks : 0 < ks) (hr : φ ks = r)
    (hmr : m < r) (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) :
    Tendsto k atTop (𝓝 ks) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have h1 : max b (ks / 2) < ks := max_lt hb (half_lt_self hks)
    obtain ⟨k1, hk1, hk1'⟩ := exists_between h1
    have hk10 : 0 < k1 := (half_pos hks).trans_le ((le_max_right _ _).trans hk1.le)
    filter_upwards [krx_traj_low h hk10 (by rw [← hr]; exact h.φ_anti hk10 hks hk1')]
      with t ht
    exact ((le_max_left _ _).trans_lt hk1).trans_le ht
  · intro b hb
    have hcts : ContinuousAt φ ks := h.φ_cont.continuousAt (Ioi_mem_nhds hks)
    have h1 : ∀ᶠ x in 𝓝[>] ks, m < φ x :=
      (hcts.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (by rw [hr]; exact hmr)
    obtain ⟨k2, hk2m, hk2⟩ := (h1.and (Ioo_mem_nhdsGT hb)).exists
    have hk20 : 0 < k2 := hks.trans hk2.1
    have hk2r : φ k2 < r := by rw [← hr]; exact h.φ_anti hks hk20 hk2.1
    have hζ : 0 < F k2 - m * k2 := by
      have := h.wage_pos k2 hk20
      nlinarith
    rcases krx_traj_high h hk20 hk2r hζ with h2 | h2
    · filter_upwards [h2] with t ht using ht.trans_lt hk2.2
    · obtain ⟨η, hη, h3⟩ := krx_traj_not_above h hag he hed hk20 hk2r h2
      obtain ⟨t, h4, h5⟩ := ((hlim η hη).and_eventually h3).exists
      linarith

/-- A nonnegative path that is eventually nonincreasing and has lim inf `0` tends to `0`. -/
theorem krx_traj_antitone_tendsto {q : ℝ → ℝ} {T : ℝ} (hq : ∀ t, T ≤ t → 0 ≤ q t)
    (hanti : AntitoneOn q (Ici T)) (hlim : ∀ η > 0, ∃ᶠ t in atTop, q t < η) :
    Tendsto q atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop T] with t ht using hb.trans_le (hq t ht)
  · obtain ⟨s, hs, hsb⟩ := (frequently_atTop.mp (hlim b hb)) T
    filter_upwards [eventually_ge_atTop s] with t ht
    exact (hanti hs (mem_Ici.mpr (hs.trans ht)) ht).trans_lt hsb

/-- **Transversality for a constant forcing term** (`g = 0`): a trajectory eventually above a
level `k₂` with `φ(k₂) < r`, whose discounted stock has lim inf `0`, satisfies the transversality
condition. The discounted investment `e·k̇` is increasing there, so `k` is eventually monotone. -/
theorem krx_traj_tvc_const {F φ k z e : ℝ → ℝ} {m r ε a k2 : ℝ}
    (h : krx_Trajectory F φ m r ε a 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hk2 : 0 < k2) (hr : φ k2 < r)
    (hge : ∀ᶠ t in atTop, k2 ≤ k t) (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  obtain ⟨T0, hT0'⟩ := eventually_atTop.mp hge
  set T := max T0 1 with hTdef
  have hT : 0 < T := one_pos.trans_le (le_max_right _ _)
  have hT0 : ∀ t, T ≤ t → k2 ≤ k t := fun t ht => hT0' t ((le_max_left _ _).trans ht)
  have hexp : ∀ t : ℝ, a * Real.exp (-0 * t) = a := fun t => by simp
  have hkd : ∀ t, 0 ≤ t → HasDerivAt k (F (k t) - m * k t - z t - a) t := fun t ht => by
    have := h.kd t ht; rwa [hexp] at this
  have hzneg : ∀ t, T ≤ t → z t * ((φ (k t) - r) / ε) < 0 := fun t ht => by
    have h1 := h.φ_anti.antitoneOn hk2 (h.k_pos t (hT.le.trans ht)) (hT0 t ht)
    exact mul_neg_of_pos_of_neg (h.z_pos t (hT.le.trans ht))
      (div_neg_of_neg_of_pos (by linarith) h.ε_pos)
  -- `W = e k̇` is increasing
  set W : ℝ → ℝ := fun t => e t * (F (k t) - m * k t - z t - a) with hW
  have hWd : ∀ t, T ≤ t → HasDerivAt W (-(e t * (z t * ((φ (k t) - r) / ε)))) t := fun t ht => by
    have ht0 := hT.trans_le ht
    have h1 := (h.Fd (k t) (h.k_pos t ht0.le)).comp t (hkd t ht0.le)
    exact ((hed t ht0).mul (((h1.sub ((hkd t ht0.le).const_mul m)).sub (h.zd t ht0)).sub_const
      a)).congr_deriv (by simp only [Function.comp, Pi.sub_apply]; ring)
  have hWmono : MonotoneOn W (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun t ht => (hWd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hWd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have ht' : T ≤ t := le_of_lt ht
      rw [(hWd t ht').deriv]
      have := mul_neg_of_pos_of_neg (he t (hT.le.trans ht')) (hzneg t ht')
      linarith
  have hkc : ∀ S, T ≤ S → ContinuousOn k (Ici S) := fun S hS t ht =>
    (hkd t (hT.le.trans (hS.trans ht))).continuousAt.continuousWithinAt
  by_cases hsign : ∃ S, T ≤ S ∧ 0 ≤ W S
  · -- `k` is nondecreasing from `S`
    obtain ⟨S, hS, hWS⟩ := hsign
    have hS0 : 0 < S := hT.trans_le hS
    have hkmono : MonotoneOn k (Ici S) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici S) (hkc S hS) (fun t ht => ?_)
        fun t ht => ?_
      · rw [interior_Ici] at ht
        exact (hkd t (hS0.trans ht).le).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have ht' : S < t := ht
        rw [(hkd t (hS0.trans ht').le).deriv]
        have h1 : 0 ≤ W t := hWS.trans (hWmono hS (hS.trans ht'.le) ht'.le)
        exact nonneg_of_mul_nonneg_right h1 (he t (hS0.trans ht').le)
    have hzanti : AntitoneOn z (Ici S) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici S)
        (fun t ht => (h.zd t (hS0.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Ici] at ht
        exact (h.zd t (hS0.trans ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have ht' : S < t := ht
        rw [(h.zd t (hS0.trans ht')).deriv]
        exact (hzneg t (hS.trans ht'.le)).le
    have hymono : ∀ s t, S ≤ s → s ≤ t → F (k s) - k s * φ (k s) - z s ≤
        F (k t) - k t * φ (k t) - z t := fun s t hs hst => by
      have h1 := h.wage_mono.monotoneOn (h.k_pos s (hS0.le.trans hs))
        (h.k_pos t (hS0.le.trans (hs.trans hst))) (hkmono hs (hs.trans hst) hst)
      have h2 := hzanti hs (hs.trans hst : S ≤ t) hst
      linarith
    by_cases hy : ∃ s, S ≤ s ∧ 0 ≤ F (k s) - k s * φ (k s) - z s - a
    · obtain ⟨s, hs, hys⟩ := hy
      obtain ⟨η, hη, h3⟩ := krx_traj_liminf_of_mono h he hed (hS0.trans_le hs) fun t ht => by
        rw [hexp]; linarith [hymono s t hs ht]
      obtain ⟨t, h4, h5⟩ := ((hlim η hη).and_eventually h3).exists
      linarith
    · push Not at hy
      refine krx_traj_antitone_tendsto (T := S)
        (fun t ht => (mul_pos (he t (hS0.le.trans ht)) (h.k_pos t (hS0.le.trans ht))).le) ?_ hlim
      refine antitoneOn_of_deriv_nonpos (convex_Ici S) (fun t ht =>
        (krx_traj_stock_hasDerivAt h hed (hS0.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Ici] at ht
        exact (krx_traj_stock_hasDerivAt h hed
          (hS0.trans ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have ht' : S < t := ht
        rw [(krx_traj_stock_hasDerivAt h hed (hS0.trans ht')).deriv, hexp]
        exact mul_nonpos_of_nonneg_of_nonpos (he t (hS0.trans ht').le).le (hy t ht'.le).le
  · -- `k` is decreasing from `T`
    push Not at hsign
    have hkanti : AntitoneOn k (Ici T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici T) (hkc T le_rfl) (fun t ht => ?_)
        fun t ht => ?_
      · rw [interior_Ici] at ht
        exact (hkd t (hT.trans ht).le).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have ht' : T < t := ht
        rw [(hkd t (hT.trans ht').le).deriv]
        exact (neg_of_mul_neg_right (hsign t ht'.le) (he t (hT.trans ht').le).le).le
    by_cases hφ : ∃ s, T ≤ s ∧ m < φ (k s)
    · obtain ⟨s, hs, hms⟩ := hφ
      refine krx_traj_tvc_of_below h he hed (h.k_pos s (hT.le.trans hs)) hms ?_
      filter_upwards [eventually_ge_atTop s] with t ht using hkanti hs (hs.trans ht : T ≤ t) ht
    · push Not at hφ
      exfalso
      have hkT := h.k_pos T hT.le
      obtain ⟨t, h4, h5⟩ := ((hlim (e T * k2) (mul_pos (he T hT.le) hk2)).and_eventually
        (eventually_ge_atTop T)).exists
      have h6 := krx_traj_growth_ge (z := e) (w := fun t => m - φ (k t)) (c := 0) h5
        (fun u h1 _ => he u (hT.le.trans h1)) (fun u h1 _ => hed u (hT.trans_le h1))
        fun u h1 _ => by linarith [hφ u h1]
      rw [zero_mul, Real.exp_zero, mul_one] at h6
      have h7 := mul_le_mul h6 (hT0 t h5) hk2.le (he t (hT.le.trans h5)).le
      linarith

/-- **Transversality.** Let `φ(k*) = r > m` and `g ≥ 0`. If the discounted stock of a trajectory
has lim inf `0`, it tends to `0`. -/
theorem krx_traj_tvc {F φ k z e : ℝ → ℝ} {m r ε a g ks : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) (hks : 0 < ks) (hr : φ ks = r)
    (hmr : m < r) (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hcts : ContinuousAt φ ks := h.φ_cont.continuousAt (Ioi_mem_nhds hks)
  have h1 : ∀ᶠ x in 𝓝[>] ks, m < φ x :=
    (hcts.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (by rw [hr]; exact hmr)
  obtain ⟨k2, hk2m, hk2⟩ := (h1.and (self_mem_nhdsWithin (s := Ioi ks))).exists
  have hk2' : ks < k2 := hk2
  have hk20 : 0 < k2 := hks.trans hk2'
  have hk2r : φ k2 < r := by rw [← hr]; exact h.φ_anti hks hk20 hk2'
  have hζ : 0 < F k2 - m * k2 := by
    have := h.wage_pos k2 hk20
    nlinarith
  rcases krx_traj_high h hk20 hk2r hζ with h2 | h2
  · exact krx_traj_tvc_of_below h he hed hk20 hk2m h2
  rcases h.g_nonneg.eq_or_lt with hg | hg
  · subst hg
    exact krx_traj_tvc_const h he hed hk20 hk2r h2 hlim
  · obtain ⟨η, hη, h3⟩ := krx_traj_not_above h (Or.inr hg) he hed hk20 hk2r h2
    obtain ⟨t, h4, h5⟩ := ((hlim η hη).and_eventually h3).exists
    linarith

/-- **No discounting.** Let `φ(k*) = r ≤ m` and `g ≥ 0`, and `e = A e^{−(r−m)t} z^{−ε}`, `A > 0`.
Then the discounted stock is eventually bounded away from `0`. -/
theorem krx_traj_golden_false {F φ k z e : ℝ → ℝ} {m r ε a g ks A : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hA : 0 < A)
    (hee : ∀ t, 0 ≤ t → e t = A * Real.exp (-(r - m) * t) * z t ^ (-ε)) (hks : 0 < ks)
    (hr : φ ks = r) (hmr : r ≤ m) : ∃ η > 0, ∀ᶠ t in atTop, η ≤ e t * k t := by
  obtain ⟨B, hB, hzB⟩ := krx_traj_z_bounded h hks hr
  have hk1 : 0 < ks / 2 := half_pos hks
  have hlow := krx_traj_low h hk1 (by rw [← hr]; exact h.φ_anti hk1 hks (half_lt_self hks))
  have hBp : 0 < B ^ (-ε) := Real.rpow_pos_of_pos hB _
  refine ⟨A * B ^ (-ε) * (ks / 2), by positivity, ?_⟩
  filter_upwards [hlow, eventually_ge_atTop 1] with t h1 h2
  have ht : 0 ≤ t := zero_le_one.trans h2
  have hzt := h.z_pos t ht
  have h3 : B ^ (-ε) ≤ z t ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos hzt (hzB t h2) (neg_nonpos.mpr h.ε_pos.le)
  have h4 : 1 ≤ Real.exp (-(r - m) * t) := Real.one_le_exp (mul_nonneg (by linarith) ht)
  have h5 : A * B ^ (-ε) ≤ e t := by
    rw [hee t ht]
    have : A ≤ A * Real.exp (-(r - m) * t) := le_mul_of_one_le_right hA.le h4
    exact mul_le_mul this h3 hBp.le (by positivity)
  exact mul_le_mul h5 h1 hk1.le ((by positivity : (0 : ℝ) ≤ A * B ^ (-ε)).trans h5)

/-- If `k → k*` (`φ(k*) = r`) and the forcing term tends to `a∞`, then
`z → F(k*) − mk* − a∞`. -/
theorem krx_traj_z_tendsto {F φ k z : ℝ → ℝ} {m r ε a g ks ainf : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hks : 0 < ks) (hr : φ ks = r)
    (hainf : Tendsto (fun t => a * Real.exp (-g * t)) atTop (𝓝 ainf))
    (hk : Tendsto k atTop (𝓝 ks)) : Tendsto z atTop (𝓝 (F ks - m * ks - ainf)) := by
  obtain ⟨B, hB, hzB⟩ := krx_traj_z_bounded h hks hr
  set G : ℝ → ℝ := fun t => F (k t) - m * k t - a * Real.exp (-g * t) with hG
  have hGlim : Tendsto G atTop (𝓝 (F ks - m * ks - ainf)) :=
    ((((h.Fd ks hks).continuousAt.tendsto.comp hk)).sub (hk.const_mul m)).sub hainf
  have hmvt : ∀ t, ∃ s, 0 ≤ t → t < s ∧ s < t + 1 ∧ G s - z s = k (t + 1) - k t := fun t => by
    by_cases ht : 0 ≤ t
    · obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope k
        (fun s => F (k s) - m * k s - z s - a * Real.exp (-g * s)) (lt_add_one t)
        (fun s hs => (h.kd s (ht.trans hs.1)).continuousAt.continuousWithinAt)
        fun s hs => h.kd s (ht.trans hs.1.le)
      refine ⟨s, fun _ => ⟨hs.1, hs.2, ?_⟩⟩
      rw [add_sub_cancel_left, div_one] at he
      simp only [hG]
      linarith
    · exact ⟨0, fun h => absurd h ht⟩
  choose σ hσ using hmvt
  have hσlim : Tendsto σ atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with t ht using (hσ t ht).1.le
  have hk1 : Tendsto (fun t => k (t + 1) - k t) atTop (𝓝 0) := by
    simpa using (hk.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_id)).sub hk
  have hzσ : Tendsto (fun t => z (σ t)) atTop (𝓝 (F ks - m * ks - ainf)) := by
    have h1 := (hGlim.comp hσlim).sub hk1
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := (hσ t ht).2.2
    simp only [Function.comp]
    linarith
  have hrate : Tendsto (fun t => (φ (k t) - r) / ε) atTop (𝓝 0) := by
    have hcts : ContinuousAt φ ks := h.φ_cont.continuousAt (Ioi_mem_nhds hks)
    have h1 := ((hcts.tendsto.comp hk).sub_const r).div_const ε
    rwa [hr, sub_self, zero_div] at h1
  have hdiff : Tendsto (fun t => z (σ t) - z t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hηB : 0 < η / (2 * B) := by positivity
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hrate) (η / (2 * B)) hηB
    refine ⟨max T 1, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    obtain ⟨h1, h2, -⟩ := hσ t ht0
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := z)
      (f' := fun u => z u * ((φ (k u) - r) / ε)) (C := η / 2) (s := Icc t (σ t))
      (fun u hu => (h.zd u (by linarith [hu.1])).hasDerivWithinAt) (fun u hu => by
        have h4 := hT u (((le_max_left _ _).trans ht).trans hu.1)
        rw [Real.dist_eq, sub_zero] at h4
        have hzu := h.z_pos u (ht0.trans hu.1)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hzu]
        calc z u * |(φ (k u) - r) / ε| ≤ B * (η / (2 * B)) :=
              mul_le_mul (hzB u (ht1.trans hu.1)) h4.le (abs_nonneg _) hB.le
          _ = η / 2 := by field_simp)
      (convex_Icc t (σ t)) (left_mem_Icc.mpr h1.le) (right_mem_Icc.mpr h1.le)
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    refine h3.trans_lt ?_
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h1)]
    nlinarith
  have := hzσ.sub hdiff
  rw [sub_zero] at this
  exact this.congr fun t => by ring

/-- Tangent inequality `F(y) ≤ F(x) + φ(x)(y − x)`. -/
theorem krx_traj_tangent {F φ k z : ℝ → ℝ} {m r ε a g x y : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (hx : 0 < x) (hy : 0 < y) :
    F y ≤ F x + φ x * (y - x) := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F φ hxy
      (fun s hs => (h.Fd s (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
      fun s hs => h.Fd s (hx.trans hs.1)
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
    have := h.φ_anti hx (hx.trans hc.1) hc.1
    nlinarith
  · rw [hxy]; linarith
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F φ hxy
      (fun s hs => (h.Fd s (hy.trans_le hs.1)).continuousAt.continuousWithinAt)
      fun s hs => h.Fd s (hy.trans hs.1)
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
    have := h.φ_anti (hy.trans hc.1) hx hc.2
    nlinarith

/-- The marginal value `p = e^{−(r−m)t}z^{−ε}` obeys `ṗ = p(m − φ(k))`. -/
theorem krx_traj_price_hasDerivAt {F φ k z : ℝ → ℝ} {m r ε a g : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => Real.exp (-(r - m) * t) * z t ^ (-ε))
      (Real.exp (-(r - m) * t) * z t ^ (-ε) * (m - φ (k t))) t := by
  have hz := h.z_pos t ht.le
  have he : HasDerivAt (fun t => Real.exp (-(r - m) * t))
      (Real.exp (-(r - m) * t) * (-(r - m))) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(r - m))).exp
  refine (he.mul ((h.zd t ht).rpow_const (p := -ε) (Or.inl hz.ne'))).congr_deriv ?_
  rw [Real.rpow_sub_one hz.ne']
  have := h.ε_pos
  field_simp
  ring

/-- **Uniqueness.** Two trajectories (same data) from the same `k(0)`, with `z` continuous on
`[0, ∞)`, that both satisfy the transversality condition `e^{−(r−m)t}z^{−ε}k → 0`, coincide. No
restriction on `r − m`, on `k*` or on the forcing term. -/
theorem krx_traj_unique {F φ k z k' z' : ℝ → ℝ} {m r ε a g : ℝ}
    (h : krx_Trajectory F φ m r ε a g k z) (h' : krx_Trajectory F φ m r ε a g k' z')
    (hzc : ContinuousOn z (Ici 0)) (hzc' : ContinuousOn z' (Ici 0)) (h0 : k 0 = k' 0)
    (htvc : Tendsto (fun t => Real.exp (-(r - m) * t) * z t ^ (-ε) * k t) atTop (𝓝 0))
    (htvc' : Tendsto (fun t => Real.exp (-(r - m) * t) * z' t ^ (-ε) * k' t) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → k t = k' t ∧ z t = z' t := by
  set p : ℝ → ℝ := fun t => Real.exp (-(r - m) * t) * z t ^ (-ε) with hp
  set p' : ℝ → ℝ := fun t => Real.exp (-(r - m) * t) * z' t ^ (-ε) with hp'
  have hppos : ∀ t, 0 ≤ t → 0 < p t := fun t ht =>
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (h.z_pos t ht) _)
  have hppos' : ∀ t, 0 ≤ t → 0 < p' t := fun t ht =>
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (h'.z_pos t ht) _)
  have hpc : ContinuousOn p (Ici 0) := (Continuous.continuousOn (by fun_prop)).mul
    (hzc.rpow_const fun t ht => Or.inl (h.z_pos t ht).ne')
  have hpc' : ContinuousOn p' (Ici 0) := (Continuous.continuousOn (by fun_prop)).mul
    (hzc'.rpow_const fun t ht => Or.inl (h'.z_pos t ht).ne')
  have hkc : ContinuousOn k (Ici 0) := fun t ht => (h.kd t ht).continuousAt.continuousWithinAt
  have hkc' : ContinuousOn k' (Ici 0) := fun t ht =>
    (h'.kd t ht).continuousAt.continuousWithinAt
  set S : ℝ → ℝ := fun t => (p t - p' t) * (k' t - k t) with hS
  set v : ℝ → ℝ := fun t => p t * (F (k' t) - F (k t) - φ (k t) * (k' t - k t)) +
    p' t * (F (k t) - F (k' t) - φ (k' t) * (k t - k' t)) + (p t - p' t) * (z t - z' t) with hv
  have hSd : ∀ t, 0 < t → HasDerivAt S (v t) t := fun t ht => by
    have h1 := ((krx_traj_price_hasDerivAt h ht).sub (krx_traj_price_hasDerivAt h' ht)).mul
      ((h'.kd t ht.le).sub (h.kd t ht.le))
    refine h1.congr_deriv ?_
    simp only [hv, hp, hp', Pi.sub_apply]
    ring
  have hthird : ∀ t, 0 ≤ t → (p t - p' t) * (z t - z' t) ≤ 0 ∧
      ((p t - p' t) * (z t - z' t) = 0 → z t = z' t) := fun t ht => by
    have hz := h.z_pos t ht
    have hz' := h'.z_pos t ht
    have hexp := Real.exp_pos (-(r - m) * t)
    have e : p t - p' t = Real.exp (-(r - m) * t) * (z t ^ (-ε) - z' t ^ (-ε)) := by
      simp only [hp, hp']; ring
    have hneg : -ε < 0 := neg_neg_of_pos h.ε_pos
    rcases lt_trichotomy (z t) (z' t) with h1 | h1 | h1
    · have h2 := Real.rpow_lt_rpow_of_neg hz h1 hneg
      have h3 : 0 < p t - p' t := by rw [e]; exact mul_pos hexp (by linarith)
      have h4 := mul_neg_of_pos_of_neg h3 (sub_neg.mpr h1)
      exact ⟨h4.le, fun h5 => absurd h5 h4.ne⟩
    · exact ⟨by rw [h1, sub_self, mul_zero], fun _ => h1⟩
    · have h2 := Real.rpow_lt_rpow_of_neg hz' h1 hneg
      have h3 : p t - p' t < 0 := by
        rw [e]; exact mul_neg_of_pos_of_neg hexp (by linarith)
      have h4 := mul_neg_of_neg_of_pos h3 (sub_pos.mpr h1)
      exact ⟨h4.le, fun h5 => absurd h5 h4.ne⟩
  have hfirst : ∀ t, 0 ≤ t → p t * (F (k' t) - F (k t) - φ (k t) * (k' t - k t)) +
      p' t * (F (k t) - F (k' t) - φ (k' t) * (k t - k' t)) ≤ 0 := fun t ht => by
    have h1 := krx_traj_tangent h (h.k_pos t ht) (h'.k_pos t ht)
    have h2 := krx_traj_tangent h (h'.k_pos t ht) (h.k_pos t ht)
    have h3 := mul_nonpos_of_nonneg_of_nonpos (hppos t ht).le
      (by linarith : F (k' t) - F (k t) - φ (k t) * (k' t - k t) ≤ 0)
    have h4 := mul_nonpos_of_nonneg_of_nonpos (hppos' t ht).le
      (by linarith : F (k t) - F (k' t) - φ (k' t) * (k t - k' t) ≤ 0)
    linarith
  have hanti : AntitoneOn S (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ((hpc.sub hpc').mul (hkc'.sub hkc))
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hSd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have ht' : 0 < t := ht
      rw [(hSd t ht').deriv]
      have := (hthird t ht'.le).1
      have := hfirst t ht'.le
      simp only [hv]
      linarith
  have hS0 : S 0 = 0 := by simp only [hS, h0, sub_self, mul_zero]
  have hSnonneg : ∀ t, 0 ≤ t → 0 ≤ S t := fun t ht => by
    have hlim : Tendsto (fun T => -(p T * k T) - p' T * k' T) atTop (𝓝 0) := by
      have h1 := htvc.neg.sub htvc'
      rwa [neg_zero, sub_zero] at h1
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with T hT
    have hT0 := ht.trans hT
    refine le_trans ?_ (hanti ht hT0 hT)
    have h1 := mul_pos (hppos T hT0) (h'.k_pos T hT0)
    have h2 := mul_pos (hppos' T hT0) (h.k_pos T hT0)
    simp only [hS]
    nlinarith
  have hSzero : ∀ t, 0 ≤ t → S t = 0 := fun t ht =>
    le_antisymm (hS0 ▸ hanti (mem_Ici.mpr le_rfl) ht ht) (hSnonneg t ht)
  have hzeq : ∀ t, 0 < t → z t = z' t := fun t ht => by
    have h1 : HasDerivAt S 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs using hSzero s (le_of_lt hs)
    have h2 := (hSd t ht).unique h1
    refine (hthird t ht.le).2 (le_antisymm (hthird t ht.le).1 ?_)
    have := hfirst t ht.le
    simp only [hv] at h2
    linarith
  have hkeq : ∀ t, 0 < t → k t = k' t := fun t ht => by
    have h1 := h.zd t ht
    have h2 : HasDerivAt z (z' t * ((φ (k' t) - r) / ε)) t :=
      (h'.zd t ht).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds ht] with s hs using hzeq s hs)
    have h3 := h1.unique h2
    rw [hzeq t ht] at h3
    have h4 := mul_left_cancel₀ (h'.z_pos t ht.le).ne' h3
    have h5 : φ (k t) = φ (k' t) := by
      have := h.ε_pos
      field_simp at h4
      linarith
    exact h.φ_anti.injOn (h.k_pos t ht.le) (h'.k_pos t ht.le) h5
  have hz0 : z 0 = z' 0 := by
    have t1 : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) :=
      (hzc 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have t2 : Tendsto z' (𝓝[>] 0) (𝓝 (z' 0)) :=
      (hzc' 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (hzeq s hs).symm
  intro t ht
  rcases ht.eq_or_lt with h1 | h1
  · rw [← h1]; exact ⟨h0, hz0⟩
  · exact ⟨hkeq t h1, hzeq t h1⟩

end DetrendedTrajectory

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Kongsamut–Rebelo–Xie: transversality, convergence and uniqueness for every equilibrium

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 816–820, Exercise 20.6
(MS p. 845). `KRXNecessity` derived the Euler equation and a lim-inf transversality condition from
household optimality. Here general equilibrium closes the gap: `(K/(XL), Z/X)` solves the
detrended Ramsey system of `DetrendedTrajectory`, with the decaying forcing term `Δ/X(t)` when
(20.21) fails.

Hypotheses throughout: the standing assumptions on `f`; `g ≥ 0` or (20.21); and a steady state
`k* > 0`, `B^M f'(k*) = ρ + εg` (`krx_steady_exists`: automatic under Inada conditions when
`ρ + εg > 0`).

* `krx_detrended_resource`, `krx_trajectory_of_equilibrium`, `krx_discounted_stock`: the reduction.
* `krx_maxPrinciple_holds`: **every equilibrium satisfies `krx_MaxPrinciple`**.
* `krx_discounted_capital_tendsto`: discounted per-capita capital tends to `0`.
* `krx_no_equilibrium`: no equilibrium exists when `ρ + εg ≤ n + g`.
* `krx_equilibrium_tendsto`: every equilibrium converges to the constant-growth ratios
  (`g > 0` or (20.21)), also when (20.21) fails and no constant growth path exists.
* `krx_equilibrium_unique`: any two equilibria coincide (`krx_SamePath`).
* `exercise_20_6_unconditional`: the saddle path is the detrended path of every equilibrium.
* `krx_example3_unique`, `krx_example4_unique`: instances.

`KRXNoSteadyState` treats the case without a steady state; `KRXBorderline` shows by example that
some such hypothesis is needed.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth
  RamseyCassKoopmans

section KRXTransversality

/-- The detrended resource constraint: in every equilibrium `k = K/(XL)` obeys
`k̇ = B^M f(k) − (n + g)k − Z/X − Δ/X` at every `t ≥ 0`. -/
theorem krx_detrended_resource {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => P.K t / (krx_X E t * krx_L E t))
      (E.BM * E.f (P.K t / (krx_X E t * krx_L E t)) -
        (E.n + E.g) * (P.K t / (krx_X E t * krx_L E t)) - krx_Z E P t / krx_X E t -
        krx_Δ E / krx_X E t) t := by
  obtain ⟨e1, e2, e3, -, -, -, -, -, -, -⟩ := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h t ht
  have hX := krx_X_pos hE t
  have hL := krx_L_pos hE t
  have hm := h.manufacturing t ht
  rw [e2] at hm
  have ha := h.agriculture t ht
  rw [e1] at ha
  have hs := h.services t ht
  rw [e3] at hs
  have hlab := h.labour t ht
  have hd := hm.div ((krx_X_hasDerivAt E t).mul (krx_L_hasDerivAt E t)) (mul_pos hX hL).ne'
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply]
  set κ := P.K t / (krx_X E t * krx_L E t) with hκ
  have hK : P.K t = κ * (krx_X E t * krx_L E t) := by rw [hκ]; field_simp
  rw [hK]
  have hBA := hE.BA_pos
  have hBS := hE.BS_pos
  have hcA : P.cA t = E.BA * (krx_X E t * P.LA t) * E.f κ / krx_L E t := by
    rw [← ha]; field_simp
  have hcS : P.cS t = E.BS * (krx_X E t * P.LS t) * E.f κ / krx_L E t := by
    rw [← hs]; field_simp
  have hLM : P.LM t = krx_L E t - P.LA t - P.LS t := by linarith
  simp only [krx_Z, stoneGeary_supernumerary, krx_Δ, krx_pA, krx_pS]
  rw [hcA, hcS, hLM]
  field_simp
  ring

/-- Every equilibrium is a trajectory of the detrended system, with `F = B^M f`, `m = n + g`,
`r = ρ + εg`, whenever its forcing term `Δ/X(t)` is written `a e^{−g't}` with `g' ≥ 0`
(`a = Δ/X(0)`, `g' = g` if `g ≥ 0`; `a = 0` under (20.21)). -/
theorem krx_trajectory_of_equilibrium {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P)
    {a g' : ℝ} (hg' : 0 ≤ g') (hδ : ∀ t, krx_Δ E / krx_X E t = a * Real.exp (-g' * t)) :
    krx_Trajectory (fun x => E.BM * E.f x) (fun x => E.BM * deriv E.f x) (E.n + E.g)
      (E.ρ + krx_ε E * E.g) (krx_ε E) a g' (fun t => P.K t / (krx_X E t * krx_L E t))
      (fun t => krx_Z E P t / krx_X E t) := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hBM := hE.BM_pos
  have hX := krx_X_pos hE
  have hanti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  obtain ⟨hw1, hw2⟩ := krx_wage_strictMono hconc hdiff
  obtain ⟨μ, hμ, hμd, -, -⟩ := krx_equilibrium_necessity hE hconc hdiff hfpos hf0 h
  refine ⟨hE.ε_pos, hg', fun x hx => (hdiff x hx).hasDerivAt.const_mul _,
    fun x hx => mul_pos hBM (hfpos x hx),
    fun x hx y hy hxy => mul_lt_mul_of_pos_left (hanti hx hy hxy) hBM,
    continuousOn_const.mul (krx_deriv_continuousOn hconc hdiff), fun x hx => ?_,
    fun x hx y hy hxy => ?_, fun t ht => (hF t ht).2.2.2.2.2.1,
    fun t ht => div_pos (hF t ht).2.2.2.2.2.2.1 (hX t), fun t ht => ?_, fun t ht => ?_⟩
  · have := mul_pos hBM (hf0.trans_lt (hw2 x hx))
    linarith
  · have := mul_lt_mul_of_pos_left (hw1 hx hy hxy) hBM
    simp only at this ⊢
    linarith
  · refine (krx_detrended_resource hE hconc hdiff hfpos hf0 h ht).congr_deriv ?_
    rw [hδ t]
  · have h1 := (equation_20_18 (ηA := E.ηA) (ηM := E.ηM) (ηS := E.ηS)
      (stoneGeary_scale_pos (θ := E.θ) hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
        (krx_pS_pos hE)) hE.ε_pos.ne' (fun s hs => (hF s hs).2.2.2.2.2.2.1) hμ hμd ht).1
    have hrk : P.r t = E.BM * deriv E.f (P.K t / (krx_X E t * krx_L E t)) := by
      rw [h.rM t ht.le, (hF t ht.le).2.1]
    refine (h1.div (krx_X_hasDerivAt E t) (hX t).ne').congr_deriv ?_
    rw [hrk]
    have := hX t
    have : 0 < stoneGeary_elasticity E.θ E.ηA E.ηM E.ηS := hE.ε_pos
    simp only [krx_ε]
    field_simp
    ring

/-- The discounted stock of an equilibrium: there is `e > 0` with `ė = e(n + g − B^M f'(k))`,
`e = A e^{−(ρ + εg − n − g)t}(Z/X)^{−ε}` with `A > 0`, and `e·k` is the household's
transversality expression; its lim inf is `0`. -/
theorem krx_discounted_stock {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P) :
    ∃ A > 0, ∃ e μ : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < e t) ∧
      (∀ t, 0 < t → HasDerivAt e (e t * (E.n + E.g -
        E.BM * deriv E.f (P.K t / (krx_X E t * krx_L E t)))) t) ∧
      (∀ t, 0 ≤ t → e t = A * Real.exp (-(E.ρ + krx_ε E * E.g - (E.n + E.g)) * t) *
        (krx_Z E P t / krx_X E t) ^ (-krx_ε E)) ∧
      (∀ t, 0 ≤ t → μ t = krx_scale E * krx_Z E P t ^ (-krx_ε E)) ∧
      (∀ t, 0 ≤ t → HasDerivAt μ (-(P.r t - E.ρ) * μ t) t) ∧
      (∀ t, e t * (P.K t / (krx_X E t * krx_L E t)) =
        Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t)) ∧
      ∀ η > 0, ∃ᶠ t in atTop, e t * (P.K t / (krx_X E t * krx_L E t)) < η := by
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hX := krx_X_pos hE
  have hL := krx_L_pos hE
  obtain ⟨μ, hμ, hμd, hlim, -⟩ := krx_equilibrium_necessity hE hconc hdiff hfpos hf0 h
  have hscale : 0 < krx_scale E := stoneGeary_scale_pos hE.ηA_pos hE.ηM_pos hE.ηS_pos
    (krx_pA_pos hE) (krx_pS_pos hE)
  have hZ : ∀ t, 0 ≤ t → 0 < krx_Z E P t := fun t ht => (hF t ht).2.2.2.2.2.2.1
  have hek : ∀ t, Real.exp (-(E.ρ - E.n) * t) * μ t * krx_X E t *
      (P.K t / (krx_X E t * krx_L E t)) =
      Real.exp (-(E.ρ - E.n) * t) * μ t * (P.K t / krx_L E t) := fun t => by
    have := hX t
    have := hL t
    field_simp
  refine ⟨krx_scale E * E.X0 ^ (1 - krx_ε E),
    mul_pos hscale (Real.rpow_pos_of_pos hE.X0_pos _),
    fun t => Real.exp (-(E.ρ - E.n) * t) * μ t * krx_X E t, μ, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, hμ, hμd, hek, fun η hη => ?_⟩
  · have : 0 < μ t := by
      rw [hμ t ht]; exact mul_pos hscale (Real.rpow_pos_of_pos (hZ t ht) _)
    exact mul_pos (mul_pos (Real.exp_pos _) this) (hX t)
  · have he : HasDerivAt (fun t => Real.exp (-(E.ρ - E.n) * t))
        (Real.exp (-(E.ρ - E.n) * t) * (-(E.ρ - E.n))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(E.ρ - E.n))).exp
    refine ((he.mul (hμd t ht.le)).mul (krx_X_hasDerivAt E t)).congr_deriv ?_
    rw [h.rM t ht.le, (hF t ht.le).2.1]
    simp only [Pi.mul_apply]
    ring
  · have hXr : krx_X E t ^ (1 - krx_ε E) =
        E.X0 ^ (1 - krx_ε E) * Real.exp ((1 - krx_ε E) * E.g * t) := by
      rw [krx_X, Real.mul_rpow hE.X0_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have hXs : krx_X E t ^ (1 - krx_ε E) = krx_X E t * krx_X E t ^ (-krx_ε E) := by
      rw [sub_eq_add_neg, Real.rpow_add (hX t), Real.rpow_one]
    have hZz : krx_Z E P t ^ (-krx_ε E) =
        (krx_Z E P t / krx_X E t) ^ (-krx_ε E) * krx_X E t ^ (-krx_ε E) := by
      rw [← Real.mul_rpow (div_pos (hZ t ht) (hX t)).le (hX t).le,
        div_mul_cancel₀ _ (hX t).ne']
    have hexp : Real.exp (-(E.ρ + krx_ε E * E.g - (E.n + E.g)) * t) =
        Real.exp (-(E.ρ - E.n) * t) * Real.exp ((1 - krx_ε E) * E.g * t) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only
    rw [hμ t ht, hZz, hexp]
    linear_combination (krx_scale E * Real.exp (-(E.ρ - E.n) * t) *
      (krx_Z E P t / krx_X E t) ^ (-krx_ε E)) * (hXr - hXs)
  · refine (hlim η hη).mono fun t ht => ?_
    rw [hek t]
    exact ht

/-- The forcing term `Δ/X(t)` in the form used by `krx_Trajectory`. -/
theorem krx_forcing_form {E : krx_Economy} (hE : krx_Admissible E)
    (hg : 0 ≤ E.g ∨ krx_Δ E = 0) : ∃ a g', 0 ≤ g' ∧ (0 < E.g ∨ krx_Δ E = 0 → a = 0 ∨ 0 < g') ∧
      ∀ t, krx_Δ E / krx_X E t = a * Real.exp (-g' * t) := by
  by_cases hΔ : krx_Δ E = 0
  · exact ⟨0, 0, le_rfl, fun _ => Or.inl rfl, fun t => by simp [hΔ]⟩
  · have hg0 : 0 ≤ E.g := hg.resolve_right hΔ
    refine ⟨krx_Δ E / E.X0, E.g, hg0, fun h => Or.inr (h.resolve_right hΔ), fun t => ?_⟩
    have := hE.X0_pos
    rw [krx_X, neg_mul, Real.exp_neg]
    field_simp

/-- **No equilibrium without effective discounting.** Standing assumptions on `f`, `g ≥ 0` or
(20.21), and a steady state `B^M f'(k*) = ρ + εg`. If `ρ + εg ≤ n + g` (that is,
`ρ − n ≤ (1 − ε)g`), the economy has no equilibrium. -/
theorem krx_no_equilibrium {E : krx_Economy} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 ≤ E.g ∨ krx_Δ E = 0)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (hd : E.ρ + krx_ε E * E.g ≤ E.n + E.g) : ¬ ∃ P, krx_Equilibrium E P := by
  rintro ⟨P, h⟩
  obtain ⟨a, g', hg', -, hδ⟩ := krx_forcing_form hE hg
  have htr := krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h hg' hδ
  obtain ⟨A, hA, e, μ, he, hed, hee, -, -, -, hlim⟩ :=
    krx_discounted_stock hE hconc hdiff hfpos hf0 h
  obtain ⟨η, hη, h3⟩ := krx_traj_golden_false htr hA hee hk hks hd
  obtain ⟨t, h4, h5⟩ := ((hlim η hη).and_eventually h3).exists
  linarith

/-- **Every equilibrium satisfies the household's maximum-principle conditions, transversality
included** (Acemoglu §20.1, MS pp. 818–819). Standing assumptions on `f` (strictly concave on
`[0, ∞)`, differentiable with `f' > 0` on `(0, ∞)`, `f(0) ≥ 0`), `g ≥ 0` or (20.21), and a steady
state `k* > 0` with `B^M f'(k*) = ρ + εg` (automatic under the Inada conditions when
`ρ + εg > 0`). Condition (20.21) is not needed when `g ≥ 0`. -/
theorem krx_maxPrinciple_holds {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 ≤ E.g ∨ krx_Δ E = 0)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (h : krx_Equilibrium E P) : krx_MaxPrinciple E P := by
  have hd : E.n + E.g < E.ρ + krx_ε E * E.g := by
    by_contra hcon
    exact krx_no_equilibrium hE hconc hdiff hfpos hf0 hg hk hks (not_lt.mp hcon) ⟨P, h⟩
  obtain ⟨a, g', hg', -, hδ⟩ := krx_forcing_form hE hg
  have htr := krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h hg' hδ
  obtain ⟨A, hA, e, μ, he, hed, hee, hμ, hμd, hek, hlim⟩ :=
    krx_discounted_stock hE hconc hdiff hfpos hf0 h
  exact ⟨μ, hμ, hμd, (krx_traj_tvc htr he hed hk hks hd hlim).congr hek⟩

/-- The household's discounted wealth `exp(−∫_0^t (r − n)) K/L` tends to `0` in every equilibrium
(the strict no-Ponzi condition (8.11)): the convergence hypothesis of
`krx_maxPrinciple_of_equilibrium` always holds. Hypotheses of `krx_maxPrinciple_holds`. -/
theorem krx_discounted_capital_tendsto {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 ≤ E.g ∨ krx_Δ E = 0)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (h : krx_Equilibrium E P) :
    Tendsto (fun t => household_discount E.n P.r t * (P.K t / krx_L E t)) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, hμd, htvc⟩ := krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 hg hk hks h
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hRc := krx_nec_rext_continuous (krx_r_continuousOn hE hconc hdiff hfpos hf0 h)
  have hR : ∀ t, 0 ≤ t → krx_nec_rext P.r t = P.r t := fun t ht => krx_nec_rext_eq ht
  have hμ0 : 0 < μ 0 := by
    rw [hμ 0 le_rfl]
    exact mul_pos (stoneGeary_scale_pos hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
      (krx_pS_pos hE)) (Real.rpow_pos_of_pos (hF 0 le_rfl).2.2.2.2.2.2.1 _)
  have h1 := htvc.const_mul (μ 0)⁻¹
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [(household_costate_formula (n := E.n) hRc (fun s hs => by rw [hR s hs]; exact hμd s hs)
    ht).2, krx_nec_discount_congr hR ht]
  field_simp

/-- **Global convergence of every equilibrium** (Acemoglu, Exercise 20.6 and the discussion of
Proposition 20.4, MS pp. 819–820, 845). With the hypotheses of `krx_maxPrinciple_holds` and
`g > 0` or (20.21): in every equilibrium `K/(XL) → k*`, `Z/X → z* = B^M f(k*) − (n + g)k*`,
`r → ρ + εg` and `c^M/X → (η^M/Ση) z*`. So when (20.21) fails and `g > 0` there is no
constant growth path, but every equilibrium still approaches one asymptotically. -/
theorem krx_equilibrium_tendsto {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 < E.g ∨ krx_Δ E = 0)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (h : krx_Equilibrium E P) :
    Tendsto (fun t => P.K t / (krx_X E t * krx_L E t)) atTop (𝓝 kstar) ∧
      Tendsto (fun t => krx_Z E P t / krx_X E t) atTop (𝓝 (krx_zstar E kstar)) ∧
      Tendsto P.r atTop (𝓝 (E.ρ + krx_ε E * E.g)) ∧
      Tendsto (fun t => P.cM t / krx_X E t) atTop
        (𝓝 (E.ηM / (E.ηA + E.ηM + E.ηS) * krx_zstar E kstar)) := by
  have hg0 : 0 ≤ E.g ∨ krx_Δ E = 0 := hg.imp_left le_of_lt
  have hd : E.n + E.g < E.ρ + krx_ε E * E.g := by
    by_contra hcon
    exact krx_no_equilibrium hE hconc hdiff hfpos hf0 hg0 hk hks (not_lt.mp hcon) ⟨P, h⟩
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  obtain ⟨a, g', hg', hag, hδ⟩ := krx_forcing_form hE hg0
  have htr := krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h hg' hδ
  obtain ⟨A, hA, e, μ, he, hed, hee, hμ, hμd, hek, hlim⟩ :=
    krx_discounted_stock hE hconc hdiff hfpos hf0 h
  have h1 := krx_traj_tendsto htr (hag hg) he hed hk hks hd hlim
  have h2 := krx_traj_z_tendsto htr hk hks (krx_traj_forcing (hag hg)) h1
  rw [sub_zero] at h2
  refine ⟨h1, h2, ?_, ?_⟩
  · have hc : ContinuousAt (deriv E.f) kstar :=
      (krx_deriv_continuousOn hconc hdiff).continuousAt (Ioi_mem_nhds hk)
    have h3 := (hc.tendsto.comp h1).const_mul E.BM
    rw [hks] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [h.rM t ht, (hF t ht).2.1]
    rfl
  · refine (h2.const_mul (E.ηM / (E.ηA + E.ηM + E.ηS))).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(hF t ht).2.2.2.2.2.2.2.2.1, stoneGeary_demandM]
    ring

/-- Two paths agree at every date `t ≥ 0` in all fourteen components. -/
def krx_SamePath (P Q : krx_Path) : Prop :=
  ∀ t, 0 ≤ t → P.K t = Q.K t ∧ P.KA t = Q.KA t ∧ P.KM t = Q.KM t ∧ P.KS t = Q.KS t ∧
    P.LA t = Q.LA t ∧ P.LM t = Q.LM t ∧ P.LS t = Q.LS t ∧ P.cA t = Q.cA t ∧
    P.cM t = Q.cM t ∧ P.cS t = Q.cS t ∧ P.pA t = Q.pA t ∧ P.pS t = Q.pS t ∧
    P.r t = Q.r t ∧ P.w t = Q.w t

/-- An equilibrium is determined by its `k = K/(XL)` and `z = Z/X`. -/
theorem krx_samePath_of_detrended {E : krx_Economy} {P Q : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P)
    (h' : krx_Equilibrium E Q)
    (hk : ∀ t, 0 ≤ t → P.K t / (krx_X E t * krx_L E t) = Q.K t / (krx_X E t * krx_L E t))
    (hz : ∀ t, 0 ≤ t → krx_Z E P t / krx_X E t = krx_Z E Q t / krx_X E t) :
    krx_SamePath P Q := by
  intro t ht
  have hX := krx_X_pos hE t
  have hL := krx_L_pos hE t
  have hXL := mul_pos hX hL
  have hK : P.K t = Q.K t := by
    have := hk t ht; rwa [div_left_inj' hXL.ne'] at this
  have hZ : krx_Z E P t = krx_Z E Q t := by
    have := hz t ht; rwa [div_left_inj' hX.ne'] at this
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, a9, a10⟩ :=
    krx_equilibrium_facts hE hconc hdiff hfpos hf0 h t ht
  obtain ⟨b1, b2, b3, b4, b5, -, -, b8, b9, b10⟩ :=
    krx_equilibrium_facts hE hconc hdiff hfpos hf0 h' t ht
  rw [← hK] at b1 b2 b3
  rw [← hZ] at b8 b9 b10
  set κ := P.K t / (krx_X E t * krx_L E t) with hκ
  have hfκ : 0 < E.f κ := by
    have h1 := (krx_wage_strictMono hconc hdiff).2 κ a6
    have h2 := mul_pos a6 (hfpos κ a6)
    linarith
  have hcA : P.cA t = Q.cA t := by rw [a8, b8]
  have hcM : P.cM t = Q.cM t := by rw [a9, b9]
  have hcS : P.cS t = Q.cS t := by rw [a10, b10]
  have hBA := hE.BA_pos
  have hBS := hE.BS_pos
  have hLA : P.LA t = Q.LA t := by
    have e1 := h.agriculture t ht
    have e2 := h'.agriculture t ht
    rw [a1] at e1
    rw [b1, ← hcA, e1] at e2
    have h1 := mul_right_cancel₀ hfκ.ne' e2
    exact mul_left_cancel₀ hX.ne' (mul_left_cancel₀ hBA.ne' h1)
  have hLS : P.LS t = Q.LS t := by
    have e1 := h.services t ht
    have e2 := h'.services t ht
    rw [a3] at e1
    rw [b3, ← hcS, e1] at e2
    have h1 := mul_right_cancel₀ hfκ.ne' e2
    exact mul_left_cancel₀ hX.ne' (mul_left_cancel₀ hBS.ne' h1)
  have hLM : P.LM t = Q.LM t := by
    have e1 := h.labour t ht
    have e2 := h'.labour t ht
    linarith
  have hKj : ∀ {x y l : ℝ}, 0 < l → x / (krx_X E t * l) = κ → y / (krx_X E t * l) = κ →
      x = y := fun {x y l} hl hx hy => by
    have := hx.trans hy.symm
    rwa [div_left_inj' (mul_pos hX hl).ne'] at this
  refine ⟨hK, hKj (h.LA_pos t ht) a1 (by rw [hLA]; exact b1),
    hKj (h.LM_pos t ht) a2 (by rw [hLM]; exact b2),
    hKj (h.LS_pos t ht) a3 (by rw [hLS]; exact b3), hLA, hLM, hLS, hcA, hcM, hcS,
    by rw [a4, b4], by rw [a5, b5], ?_, ?_⟩
  · rw [h.rM t ht, h'.rM t ht, a2, b2]
  · rw [h.wM t ht, h'.wM t ht, a2, b2]

/-- In an equilibrium satisfying `krx_MaxPrinciple`, `Z/X` is continuous on `[0, ∞)` and the
detrended transversality condition `e^{−(ρ + εg − n − g)t}(Z/X)^{−ε}k → 0` holds. -/
theorem krx_detrended_tvc {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (h : krx_Equilibrium E P)
    (hmp : krx_MaxPrinciple E P) :
    ContinuousOn (fun t => krx_Z E P t / krx_X E t) (Ici 0) ∧
      Tendsto (fun t => Real.exp (-(E.ρ + krx_ε E * E.g - (E.n + E.g)) * t) *
        (krx_Z E P t / krx_X E t) ^ (-krx_ε E) * (P.K t / (krx_X E t * krx_L E t))) atTop
        (𝓝 0) := by
  obtain ⟨A, hA, e, μ, he, hed, hee, hμ, hμd, hek, hlim⟩ :=
    krx_discounted_stock hE hconc hdiff hfpos hf0 h
  obtain ⟨μ', hμ', -, htvc⟩ := hmp
  constructor
  · have hc := h.household.1
    have hXc : ContinuousOn (krx_X E) (Ici 0) := fun t _ =>
      (krx_X_hasDerivAt E t).continuousAt.continuousWithinAt
    refine ContinuousOn.div ?_ hXc fun t _ => (krx_X_pos hE t).ne'
    change ContinuousOn (fun t => krx_Z E P t) (Ici 0)
    simp only [krx_Z, stoneGeary_supernumerary]
    exact ((continuousOn_const.mul (hc.cA_cont.sub continuousOn_const)).add hc.cM_cont).add
      (continuousOn_const.mul (hc.cS_cont.add continuousOn_const))
  · have h1 := htvc.const_mul A⁻¹
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hμ' t ht, ← hμ t ht, ← hek t, hee t ht]
    field_simp

/-- **Uniqueness of equilibrium among paths satisfying the maximum principle**, `g ≥ 0` or
(20.21), with no steady-state hypothesis. -/
theorem krx_equilibrium_unique_of_maxPrinciple {E : krx_Economy} {P Q : krx_Path}
    (hE : krx_Admissible E) (hconc : StrictConcaveOn ℝ (Ici 0) E.f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hg : 0 ≤ E.g ∨ krx_Δ E = 0) (h : krx_Equilibrium E P)
    (h' : krx_Equilibrium E Q) (hmp : krx_MaxPrinciple E P) (hmp' : krx_MaxPrinciple E Q) :
    krx_SamePath P Q := by
  obtain ⟨a, g', hg', -, hδ⟩ := krx_forcing_form hE hg
  obtain ⟨c1, l1⟩ := krx_detrended_tvc hE hconc hdiff hfpos hf0 h hmp
  obtain ⟨c2, l2⟩ := krx_detrended_tvc hE hconc hdiff hfpos hf0 h' hmp'
  have huniq := krx_traj_unique (krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h hg' hδ)
    (krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h' hg' hδ) c1 c2
    (by rw [h.init, h'.init]) l1 l2
  exact krx_samePath_of_detrended hE hconc hdiff hfpos hf0 h h' (fun t ht => (huniq t ht).1)
    fun t ht => (huniq t ht).2

/-- **Uniqueness of equilibrium** (Acemoglu, Exercise 20.6, MS p. 845: "the" equilibrium path).
Under the hypotheses of `krx_maxPrinciple_holds`, any two equilibria of the economy coincide at
every `t ≥ 0`, in all quantities and prices. -/
theorem krx_equilibrium_unique {E : krx_Economy} {P Q : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 ≤ E.g ∨ krx_Δ E = 0)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (h : krx_Equilibrium E P) (h' : krx_Equilibrium E Q) : krx_SamePath P Q :=
  krx_equilibrium_unique_of_maxPrinciple hE hconc hdiff hfpos hf0 hg h h'
    (krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 hg hk hks h)
    (krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 hg hk hks h')

/-- A steady state exists under Inada-type conditions: if `ρ + εg` lies strictly between the
limits of `B^M f'` at `∞` and at `0` (here `0` and `∞`), some `k* > 0` has
`B^M f'(k*) = ρ + εg`. -/
theorem krx_steady_exists {E : krx_Economy} (hE : krx_Admissible E)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (h0 : Tendsto (deriv E.f) (𝓝[>] (0 : ℝ)) atTop) (hinf : Tendsto (deriv E.f) atTop (𝓝 0))
    (hr : 0 < E.ρ + krx_ε E * E.g) :
    ∃ kstar, 0 < kstar ∧ E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g := by
  have hBM := hE.BM_pos
  set v := (E.ρ + krx_ε E * E.g) / E.BM with hv
  have hvpos : 0 < v := div_pos hr hBM
  obtain ⟨x, hx, hx0⟩ := ((h0.eventually_ge_atTop v).and self_mem_nhdsWithin).exists
  obtain ⟨y, hy, hy0⟩ := ((hinf.eventually_le_const hvpos).and (eventually_gt_atTop 0)).exists
  have hx0' : (0 : ℝ) < x := hx0
  obtain ⟨c, hc, hcv⟩ := ((convex_Ioi (0 : ℝ)).ordConnected.image_deriv
    fun x hx => hdiff x hx).out ⟨y, hy0, rfl⟩ ⟨x, hx0', rfl⟩ ⟨hy, hx⟩
  exact ⟨c, hc, by rw [hcv, hv]; field_simp⟩

/-- `E.f` inherits the standing assumptions from Cass primitives for `B^M f`. -/
theorem krx_standing_of_cass {E : krx_Economy} (hE : krx_Admissible E) {U : ℝ → ℝ} {d m : ℝ}
    (P : CassPrimitives (fun k => E.BM * E.f k) U d m) :
    StrictConcaveOn ℝ (Ici 0) E.f ∧ (∀ k, 0 < k → DifferentiableAt ℝ E.f k) ∧
      (∀ k, 0 < k → 0 < deriv E.f k) ∧ 0 ≤ E.f 0 := by
  have hBM := hE.BM_pos
  have hfe : E.f = fun x => E.BM⁻¹ * (E.BM * E.f x) := by
    funext x; field_simp
  have hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k := fun k hk => by
    rw [hfe]; exact (P.f_diff k hk).const_mul _
  refine ⟨⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩, hdiff, fun k hk => ?_, ?_⟩
  · have h1 := P.f_conc.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    refine lt_of_mul_lt_mul_left ?_ hBM.le
    linarith
  · have h1 := P.f_prime_pos k hk
    rw [deriv_const_mul_field] at h1
    exact pos_of_mul_pos_right h1 hBM.le
  · have h1 : E.BM * E.f 0 = 0 := P.f_zero
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hBM.ne'
    · exact h2.ge

/-- Acemoglu, Exercise 20.6, MS p. 845, **completed** (hypotheses of `exercise_20_6`: (20.21) and
Cass primitives for `B^M f`). There is a detrended path `(k, c)` from `k(0) = K(0)/(X(0)L(0))`,
converging monotonically to `k*`, such that **every** equilibrium of the economy has
`K/(XL) = k` and `Z/X = c` at all dates and satisfies the maximum principle; and when services
demand and manufacturing employment are positive along `(k, c)`, the induced path is an
equilibrium and every equilibrium coincides with it. -/
theorem exercise_20_6_unconditional {E : krx_Economy} (hE : krx_Admissible E)
    (hΔ : krx_Δ E = 0)
    (P : CassPrimitives (fun k => E.BM * E.f k) (crraUtility (krx_ε E))
      (E.ρ - E.n - (1 - krx_ε E) * E.g) (E.n + E.g + 0))
    (hk0 : 0 < E.K0 / (E.X0 * E.L0)) :
    ∃ k c : ℝ → ℝ, k 0 = E.K0 / (E.X0 * E.L0) ∧ (∀ t, 0 ≤ t → 0 < k t ∧ 0 < c t) ∧
      Tendsto k atTop (𝓝 (cassSteady P)) ∧ Tendsto c atTop (𝓝 (cassSteadyConsumption P)) ∧
      (E.K0 / (E.X0 * E.L0) < cassSteady P → StrictMonoOn k (Ici 0) ∧ StrictMonoOn c (Ici 0)) ∧
      (cassSteady P < E.K0 / (E.X0 * E.L0) → StrictAntiOn k (Ici 0) ∧ StrictAntiOn c (Ici 0)) ∧
      (∀ Q, krx_Equilibrium E Q → krx_MaxPrinciple E Q ∧ ∀ t, 0 ≤ t →
        Q.K t / (krx_X E t * krx_L E t) = k t ∧ krx_Z E Q t / krx_X E t = c t) ∧
      ((∀ t, 0 ≤ t →
          E.γS < E.ηS * (c t * krx_X E t) / ((E.ηA + E.ηM + E.ηS) * krx_pS E) ∧
          (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * c t < E.BM * E.f (k t)) →
        krx_Equilibrium E (krx_detrendedPath E k c) ∧
          ∀ Q, krx_Equilibrium E Q → krx_SamePath Q (krx_detrendedPath E k c)) := by
  have hε := hE.ε_pos
  have hBM := hE.BM_pos
  have hs : 0 < E.ηA + E.ηM + E.ηS := by
    have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos; linarith
  have hε1 : krx_ε E ≠ 1 := by
    have h1 := hE.θ_ne_one
    simp only [krx_ε, stoneGeary_elasticity]
    intro h
    have : (1 - E.θ) * (E.ηA + E.ηM + E.ηS) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 (by linarith)
    · linarith
  obtain ⟨hconc, hdiff, hfpos, hf0⟩ := krx_standing_of_cass hE P
  obtain ⟨k, c, μ, h0, hsol, hkpos, hcd, htvc, hlimk, hlimc, hmono, hanti, -, -⟩ :=
    proposition_8_7 (θ := krx_ε E) (δ := 0) hε hε1 P hk0
  obtain ⟨hcpos, hcc, hkd, hμ, hμd⟩ := hsol
  have hderiv : deriv (fun k => E.BM * E.f k) = fun x => E.BM * deriv E.f x :=
    deriv_const_mul_field' _
  have hkd' : ∀ t, 0 ≤ t → HasDerivAt k (E.BM * E.f (k t) - (E.n + E.g) * k t - c t) t :=
    fun t ht => (hkd t ht).congr_deriv (by ring)
  have hks := cassSteady_spec P
  rw [hderiv] at hks
  have hks2 : E.BM * deriv E.f (cassSteady P) = E.ρ + krx_ε E * E.g := by
    have := hks.2
    simp only at this
    rw [this]; ring
  have hganti : StrictAntiOn (deriv E.f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun k hk => hdiff k hk
  obtain ⟨hw1, hw2⟩ := krx_wage_strictMono hconc hdiff
  have htr : krx_Trajectory (fun x => E.BM * E.f x) (fun x => E.BM * deriv E.f x) (E.n + E.g)
      (E.ρ + krx_ε E * E.g) (krx_ε E) 0 0 k c := by
    refine ⟨hε, le_rfl, fun x hx => (hdiff x hx).hasDerivAt.const_mul _,
      fun x hx => mul_pos hBM (hfpos x hx),
      fun x hx y hy hxy => mul_lt_mul_of_pos_left (hganti hx hy hxy) hBM,
      continuousOn_const.mul (krx_deriv_continuousOn hconc hdiff), fun x hx => ?_,
      fun x hx y hy hxy => ?_, hkpos, hcpos, fun t ht => (hkd' t ht).congr_deriv (by ring),
      fun t ht => (hcd t ht).congr_deriv (by rw [hderiv]; ring)⟩
    · have := mul_pos hBM (hf0.trans_lt (hw2 x hx))
      linarith
    · have := mul_lt_mul_of_pos_left (hw1 hx hy hxy) hBM
      simp only at this ⊢
      linarith
  have htvc2 : Tendsto (fun t => Real.exp (-(E.ρ + krx_ε E * E.g - (E.n + E.g)) * t) *
      c t ^ (-krx_ε E) * k t) atTop (𝓝 0) := by
    refine htvc.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [(continuousHamiltonian_crra_derivs hε1 (hcpos T hT)).1.deriv]
    congr 3
    ring
  have hall : ∀ Q, krx_Equilibrium E Q → krx_MaxPrinciple E Q ∧ ∀ t, 0 ≤ t →
      Q.K t / (krx_X E t * krx_L E t) = k t ∧ krx_Z E Q t / krx_X E t = c t := fun Q hQ => by
    have hmp := krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 (Or.inr hΔ) hks.1 hks2 hQ
    refine ⟨hmp, ?_⟩
    obtain ⟨c1, l1⟩ := krx_detrended_tvc hE hconc hdiff hfpos hf0 hQ hmp
    refine krx_traj_unique (krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 hQ le_rfl
      fun t => by rw [hΔ]; simp) htr c1 hcc ?_ l1 htvc2
    rw [h0, hQ.init]
    simp [krx_X, krx_L]
  refine ⟨k, c, h0, fun t ht => ⟨hkpos t ht, hcpos t ht⟩, hlimk, hlimc, hmono, hanti, hall,
    fun hcond => ?_⟩
  have hfk : ∀ t, 0 ≤ t → 0 < E.f (k t) := fun t ht => by
    have h1 := hw2 (k t) (hkpos t ht)
    have h2 := mul_pos (hkpos t ht) (hfpos (k t) (hkpos t ht))
    linarith
  obtain ⟨heq, -, hkeq⟩ := krx_equilibrium_of_detrended hE (krx_deriv_continuousOn hconc hdiff)
    hkpos hfk (fun t ht => (hkd' t ht).congr_deriv (by rw [hΔ, zero_div, sub_zero])) hcpos hcc
    (fun t ht => by
      rw [hμ t ht, (continuousHamiltonian_crra_derivs hε1 (hcpos t ht)).1.deriv])
    (fun t ht => (hμd t ht).congr_deriv (by rw [hderiv]; ring))
    ((htvc.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [hμ T hT]))) (by rw [h0]; field_simp [hE.X0_pos.ne', hE.L0_pos.ne'])
    (fun t ht => (hcond t ht).1) (fun t ht => by rw [hΔ, zero_div, add_zero]; exact (hcond t ht).2)
  refine ⟨heq, fun Q hQ => krx_samePath_of_detrended hE hconc hdiff hfpos hf0 hQ heq
    (fun t ht => by rw [hkeq t ht]; exact ((hall Q hQ).2 t ht).1) fun t ht => ?_⟩
  rw [((hall Q hQ).2 t ht).2, ((hall _ heq).2 t ht).2]

/-- Instance with (20.21) **failing** (economy 3: `g = 0`, `Δ = 1/20 ≠ 0`): the hypotheses of
`krx_maxPrinciple_holds` and `krx_equilibrium_unique` hold, the economy has an equilibrium, and
every equilibrium satisfies the maximum principle and is the stationary one. -/
theorem krx_example3_unique :
    krx_Δ krx_example3 ≠ 0 ∧
      krx_Equilibrium krx_example3
        (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)) ∧
      ∀ Q, krx_Equilibrium krx_example3 Q → krx_MaxPrinciple krx_example3 Q ∧
        krx_SamePath Q (krx_detrendedPath krx_example3 (fun _ => 1) (fun _ => 19 / 20)) := by
  obtain ⟨hc, hd, -, hfp, h0, -⟩ := krx_sqrt_facts
  have hE := krx_example3_admissible
  have hg : 0 ≤ krx_example3.g ∨ krx_Δ krx_example3 = 0 := Or.inl le_rfl
  have hks : krx_example3.BM * deriv krx_example3.f 1 =
      krx_example3.ρ + krx_ε krx_example3 * krx_example3.g := by
    simp only [krx_example3]
    rw [krx_sqrt_deriv_one]
    norm_num
  refine ⟨by norm_num [krx_Δ, krx_pA, krx_pS, krx_example3], krx_example3_equilibrium.1,
    fun Q hQ => ⟨krx_maxPrinciple_holds hE hc hd hfp h0 hg one_pos hks hQ,
      krx_equilibrium_unique hE hc hd hfp h0 hg one_pos hks hQ krx_example3_equilibrium.1⟩⟩

/-- Instance with `g > 0` (economy 4: `g = 1/8`, `γ^A = γ^S = 0`, `k(0) = 1/2 < k* = 1`): there is
an equilibrium, any two equilibria coincide, and in every equilibrium `K/(XL) → 1`. -/
theorem krx_example4_unique :
    (∃ P, krx_Equilibrium krx_example4 P) ∧
      (∀ P Q, krx_Equilibrium krx_example4 P → krx_Equilibrium krx_example4 Q →
        krx_SamePath P Q) ∧
      ∀ P, krx_Equilibrium krx_example4 P → krx_MaxPrinciple krx_example4 P ∧
        Tendsto (fun t => P.K t / (krx_X krx_example4 t * krx_L krx_example4 t)) atTop (𝓝 1) := by
  obtain ⟨hc, hd, -, hfp, h0, -⟩ := krx_sqrt_facts
  have hE : krx_Admissible krx_example4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [krx_example4, stoneGeary_elasticity]
  have hf : krx_example4.f = Real.sqrt := by
    funext x; simp only [krx_example4]; rw [Real.sqrt_eq_rpow]
  rw [← hf] at hc hd hfp h0
  have hg : 0 < krx_example4.g := by norm_num [krx_example4]
  have hks : krx_example4.BM * deriv krx_example4.f 1 =
      krx_example4.ρ + krx_ε krx_example4 * krx_example4.g := by
    rw [hf, krx_sqrt_deriv_one]
    norm_num [krx_example4, krx_ε, stoneGeary_elasticity]
  obtain ⟨k, c, -, -, heq, -⟩ := exercise_20_6_instance
  exact ⟨⟨_, heq⟩, fun P Q hP hQ =>
    krx_equilibrium_unique hE hc hd hfp h0 (Or.inl hg.le) one_pos hks hP hQ,
    fun P hP => ⟨krx_maxPrinciple_holds hE hc hd hfp h0 (Or.inl hg.le) one_pos hks hP,
      (krx_equilibrium_tendsto hE hc hd hfp h0 (Or.inl hg) one_pos hks hP).1⟩⟩

end KRXTransversality

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Kongsamut–Rebelo–Xie: transversality without a steady state

`KRXTransversality` proves the household's transversality condition along every equilibrium when a
steady state `B^M f'(k*) = ρ + εg` exists. Without Inada conditions `k*` may fail to exist
(`B^M f'` stays above, or below, `ρ + εg`): capital can grow forever, as in an AK economy, or
shrink to `0`. Under (20.21) the transversality condition still holds in every equilibrium provided
`ρ + εg ≠ n + g` (`krx_maxPrinciple_holds_of_discount_ne`). The excluded case is not an artefact:
see `KRXBorderline`.

* `krx_traj_tvc_of_signed`, `krx_traj_tvc_of_price_decay`, `krx_traj_tvc_of_growth`,
  `krx_traj_tvc_of_decline`: four sufficient conditions for `e·k → 0` given lim inf `0`.
* `krx_traj_tvc_above`, `krx_traj_tvc_below`: the cases `φ > r` and `φ < r` everywhere.
* `krx_maxPrinciple_holds_of_discount_ne`: the result for equilibria.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology

section KRXNoSteadyState

/-- Antitone from a differential inequality on `[T, ∞)`. -/
theorem krx_nss_antitone {q v : ℝ → ℝ} {T : ℝ} (hd : ∀ t, T ≤ t → HasDerivAt q (v t) t)
    (hv : ∀ t, T ≤ t → v t ≤ 0) : AntitoneOn q (Ici T) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici T)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Ici] at ht
    exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht
    rw [(hd t (le_of_lt ht)).deriv]
    exact hv t (le_of_lt ht)

/-- Monotone from a differential inequality on `[T, ∞)`. -/
theorem krx_nss_monotone {q v : ℝ → ℝ} {T : ℝ} (hd : ∀ t, T ≤ t → HasDerivAt q (v t) t)
    (hv : ∀ t, T ≤ t → 0 ≤ v t) : MonotoneOn q (Ici T) := by
  have h := krx_nss_antitone (fun t ht => (hd t ht).neg) fun t ht => neg_nonpos.mpr (hv t ht)
  intro s hs t ht hst
  exact neg_le_neg_iff.mp (h hs ht hst)

/-- An antitone path on `[1, ∞)` bounded below converges to a lower bound. -/
theorem krx_nss_limit {q : ℝ → ℝ} {b : ℝ} (h : AntitoneOn q (Ici 1)) (hb : ∀ t, 1 ≤ t → b ≤ q t) :
    ∃ R, Tendsto q atTop (𝓝 R) ∧ b ≤ R ∧ ∀ t, 1 ≤ t → R ≤ q t := by
  set G : ℝ → ℝ := fun t => q (max t 1) with hG
  have hGa : Antitone G := fun s t hst =>
    h (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _)) (max_le_max_right 1 hst)
  have hGb : BddBelow (range G) := ⟨b, by rintro _ ⟨t, rfl⟩; exact hb _ (le_max_right _ _)⟩
  refine ⟨⨅ t, G t, ?_, le_ciInf fun t => hb _ (le_max_right _ _), fun t ht => ?_⟩
  · refine (tendsto_atTop_ciInf hGa hGb).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp only [hG, max_eq_left ht]
  · have := ciInf_le hGb t
    simpa only [hG, max_eq_left ht] using this

/-- If the discounted saving `F(k) − kφ(k) − z` is eventually monotone, lim inf `0` gives the
transversality condition (`a = 0`). -/
theorem krx_traj_tvc_of_signed {F φ k z e : ℝ → ℝ} {m r ε : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) {T : ℝ} (hT : 0 < T)
    (hy : MonotoneOn (fun t => F (k t) - k t * φ (k t) - z t) (Ici T) ∨
      AntitoneOn (fun t => F (k t) - k t * φ (k t) - z t) (Ici T)) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hsign : (∃ S, T ≤ S ∧ ∀ t, S ≤ t → 0 ≤ F (k t) - k t * φ (k t) - z t) ∨
      ∃ S, T ≤ S ∧ ∀ t, S ≤ t → F (k t) - k t * φ (k t) - z t ≤ 0 := by
    rcases hy with hy | hy
    · by_cases hs : ∃ S, T ≤ S ∧ 0 ≤ F (k S) - k S * φ (k S) - z S
      · obtain ⟨S, hS, hS0⟩ := hs
        exact Or.inl ⟨S, hS, fun t ht => hS0.trans (hy hS (hS.trans ht : T ≤ t) ht)⟩
      · push Not at hs
        exact Or.inr ⟨T, le_rfl, fun t ht => (hs t ht).le⟩
    · by_cases hs : ∃ S, T ≤ S ∧ F (k S) - k S * φ (k S) - z S ≤ 0
      · obtain ⟨S, hS, hS0⟩ := hs
        exact Or.inr ⟨S, hS, fun t ht => (hy hS (hS.trans ht : T ≤ t) ht).trans hS0⟩
      · push Not at hs
        exact Or.inl ⟨T, le_rfl, fun t ht => (hs t ht).le⟩
  rcases hsign with ⟨S, hS, hs⟩ | ⟨S, hS, hs⟩
  · obtain ⟨η, hη, h3⟩ := krx_traj_liminf_of_mono h he hed (hT.trans_le hS) fun t ht => by
      have := hs t ht
      simpa using this
    obtain ⟨t, h4, h5⟩ := ((hlim η hη).and_eventually h3).exists
    linarith
  · have hS0 := hT.trans_le hS
    refine krx_traj_antitone_tendsto (T := S)
      (fun t ht => (mul_pos (he t (hS0.le.trans ht)) (h.k_pos t (hS0.le.trans ht))).le)
      (krx_nss_antitone (fun t ht => krx_traj_stock_hasDerivAt h hed (hS0.trans_le ht))
        fun t ht => ?_) hlim
    refine mul_nonpos_of_nonneg_of_nonpos (he t (hS0.le.trans ht)).le ?_
    have := hs t ht
    simpa using this

/-- If discounted consumption `e·z` decays at a rate bounded away from `0`, lim inf `0` gives the
transversality condition: `e·k ≤ e·z/c`. -/
theorem krx_traj_tvc_of_price_decay {F φ k z e : ℝ → ℝ} {m r ε c T : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) (hT : 0 < T) (hc : 0 < c)
    (hdec : ∀ t, T ≤ t → c ≤ φ (k t) - m - (φ (k t) - r) / ε) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hpd : ∀ t, T ≤ t → HasDerivAt (fun t => e t * z t)
      (e t * z t * (-(φ (k t) - m - (φ (k t) - r) / ε))) t := fun t ht =>
    ((hed t (hT.trans_le ht)).mul (h.zd t (hT.trans_le ht))).congr_deriv (by ring)
  have hppos : ∀ t, T ≤ t → 0 < e t * z t := fun t ht =>
    mul_pos (he t (hT.le.trans ht)) (h.z_pos t (hT.le.trans ht))
  have hbound : ∀ t, T ≤ t → e t * z t ≤ e T * z T * Real.exp (-c * (t - T)) := fun t ht =>
    krx_traj_growth_le (z := fun t => e t * z t) ht (fun u h1 _ => hppos u h1)
      (fun u h1 _ => hpd u h1) fun u h1 _ => neg_le_neg (hdec u h1)
  have hmono : MonotoneOn (fun t => e t * k t - e t * z t / c) (Ici T) := by
    refine krx_nss_monotone (fun t ht => (krx_traj_stock_hasDerivAt h hed
      (hT.trans_le ht)).sub ((hpd t ht).div_const c)) fun t ht => ?_
    have h1 := mul_pos (he t (hT.le.trans ht)) (h.wage_pos _ (h.k_pos t (hT.le.trans ht)))
    have h2 : e t * z t ≤ e t * z t * (φ (k t) - m - (φ (k t) - r) / ε) / c := by
      rw [le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (hdec t ht) (hppos t ht).le
    have h3 : e t * z t * -(φ (k t) - m - (φ (k t) - r) / ε) / c =
        -(e t * z t * (φ (k t) - m - (φ (k t) - r) / ε) / c) := by ring
    rw [h3]
    have h4 : e t * (F (k t) - k t * φ (k t) - z t - 0 * Real.exp (-0 * t)) =
        e t * (F (k t) - k t * φ (k t)) - e t * z t := by ring
    rw [h4]
    linarith
  have hle : ∀ t, T ≤ t → e t * k t ≤ e t * z t / c := fun t ht => by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, h1, h2⟩ := ((hlim _ (sub_pos.mpr hcon)).and_eventually
      (eventually_ge_atTop t)).exists
    have h3 := hmono ht (ht.trans h2 : T ≤ s) h2
    have h4 := div_pos (hppos s (ht.trans h2)) hc
    simp only at h3
    linarith
  have hz0 : Tendsto (fun t => e T * z T * Real.exp (-c * (t - T)) / c) atTop (𝓝 0) := by
    have h1 := (krx_exp_neg_tendsto hc).const_mul (e T * z T * Real.exp (c * T) / c)
    rw [mul_zero] at h1
    refine h1.congr fun t => ?_
    rw [show -c * (t - T) = c * T + -c * t by ring, Real.exp_add]; ring
  refine squeeze_zero' ?_ ?_ hz0
  · filter_upwards [eventually_ge_atTop 0] with t ht using (mul_pos (he t ht) (h.k_pos t ht)).le
  · filter_upwards [eventually_ge_atTop T] with t ht
    exact (hle t ht).trans (div_le_div_of_nonneg_right (hbound t ht) hc.le)

/-- If `k̇ ≥ ck` eventually, lim inf `0` gives the transversality condition: with `H = F(k)/k`,
`e·k·e^{H/c}` is nonincreasing. -/
theorem krx_traj_tvc_of_growth {F φ k z e : ℝ → ℝ} {m r ε c T : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) (hT : 0 < T) (hc : 0 < c)
    (hgr : ∀ t, T ≤ t → c * k t ≤ F (k t) - m * k t - z t) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hk : ∀ t, T ≤ t → 0 < k t := fun t ht => h.k_pos t (hT.le.trans ht)
  have hkd : ∀ t, T ≤ t → HasDerivAt k (F (k t) - m * k t - z t) t := fun t ht =>
    (h.kd t (hT.le.trans ht)).congr_deriv (by ring)
  have hHd : ∀ t, T ≤ t → HasDerivAt (fun t => F (k t) / k t)
      (-((F (k t) - k t * φ (k t)) / k t ^ 2 * (F (k t) - m * k t - z t))) t := fun t ht => by
    have h1 := ((h.Fd (k t) (hk t ht)).comp t (hkd t ht)).div (hkd t ht) (hk t ht).ne'
    refine h1.congr_deriv ?_
    have := (hk t ht).ne'
    simp only [Function.comp]
    field_simp
    ring
  have hHanti : AntitoneOn (fun t => F (k t) / k t) (Ici T) := by
    refine krx_nss_antitone hHd fun t ht => neg_nonpos.mpr (mul_nonneg
      (div_nonneg (h.wage_pos _ (hk t ht)).le (sq_nonneg _)) ?_)
    exact (mul_pos hc (hk t ht)).le.trans (hgr t ht)
  have hHpos : ∀ t, T ≤ t → 0 ≤ F (k t) / k t := fun t ht => by
    have h1 := h.wage_pos _ (hk t ht)
    have h2 := mul_pos (hk t ht) (h.φ_pos _ (hk t ht))
    exact div_nonneg (by linarith) (hk t ht).le
  set Q : ℝ → ℝ := fun t => e t * k t * Real.exp (F (k t) / k t / c) with hQ
  have hQanti : AntitoneOn Q (Ici T) := by
    refine krx_nss_antitone (fun t ht => (krx_traj_stock_hasDerivAt h hed
      (hT.trans_le ht)).mul (((hHd t ht).div_const c).exp)) fun t ht => ?_
    have hkt := hk t ht
    have het := he t (hT.le.trans ht)
    have hzt := h.z_pos t (hT.le.trans ht)
    have hw := h.wage_pos _ hkt
    set y := F (k t) - k t * φ (k t) with hy
    set V := F (k t) - m * k t - z t with hV
    have h1 : y ≤ y / k t * V / c := by
      rw [le_div_iff₀ hc, div_mul_eq_mul_div, le_div_iff₀ hkt, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgr t ht) hw.le
    have e1 : e t * (y - z t - 0 * Real.exp (-0 * t)) * Real.exp (F (k t) / k t / c) +
        e t * k t * (Real.exp (F (k t) / k t / c) * (-(y / k t ^ 2 * V) / c)) =
        e t * Real.exp (F (k t) / k t / c) * (y - y / k t * V / c - z t) := by
      field_simp
      ring
    rw [e1]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos het (Real.exp_pos _)).le (by linarith)
  have hqQ : ∀ t, T ≤ t → e t * k t ≤ Q t := fun t ht => by
    have h1 : 1 ≤ Real.exp (F (k t) / k t / c) :=
      Real.one_le_exp (div_nonneg (hHpos t ht) hc.le)
    exact le_mul_of_one_le_right (mul_pos (he t (hT.le.trans ht)) (hk t ht)).le h1
  have hQlim : Tendsto Q atTop (𝓝 0) := by
    refine krx_traj_antitone_tendsto (T := T) (fun t ht => ?_) hQanti fun η hη => ?_
    · exact (mul_pos (mul_pos (he t (hT.le.trans ht)) (hk t ht)) (Real.exp_pos _)).le
    · have hM := Real.exp_pos (F (k T) / k T / c)
      refine ((hlim (η / Real.exp (F (k T) / k T / c)) (div_pos hη hM)).and_eventually
        (eventually_ge_atTop T)).mono fun t ht => ?_
      have h1 : Real.exp (F (k t) / k t / c) ≤ Real.exp (F (k T) / k T / c) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (hHanti (mem_Ici.mpr le_rfl) ht.2 ht.2) hc.le)
      have h2 := (lt_div_iff₀ hM).mp ht.1
      exact (mul_le_mul_of_nonneg_left h1
        (mul_pos (he t (hT.le.trans ht.2)) (hk t ht.2)).le).trans_lt h2
  refine squeeze_zero' ?_ ?_ hQlim
  · filter_upwards [eventually_ge_atTop 0] with t ht using (mul_pos (he t ht) (h.k_pos t ht)).le
  · filter_upwards [eventually_ge_atTop T] with t ht using hqQ t ht

/-- If `k̇ ≤ −ck` eventually, lim inf `0` gives the transversality condition. Here `F₀ ≤ z` is a
constant with `xφ(x) ≤ F(x) − F₀ ≤ Mx` along the path (`F₀ = F(0+)`). -/
theorem krx_traj_tvc_of_decline {F φ k z e : ℝ → ℝ} {m r ε c T F0 M : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) (hT : 0 < T) (hc : 0 < c)
    (hgr : ∀ t, T ≤ t → F (k t) - m * k t - z t ≤ -(c * k t))
    (hF1 : ∀ t, T ≤ t → k t * φ (k t) ≤ F (k t) - F0)
    (hF2 : ∀ t, T ≤ t → F (k t) - F0 ≤ M * k t) (hz : ∀ t, T ≤ t → F0 ≤ z t) :
    Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hk : ∀ t, T ≤ t → 0 < k t := fun t ht => h.k_pos t (hT.le.trans ht)
  have hkd : ∀ t, T ≤ t → HasDerivAt k (F (k t) - m * k t - z t) t := fun t ht =>
    (h.kd t (hT.le.trans ht)).congr_deriv (by ring)
  have hHd : ∀ t, T ≤ t → HasDerivAt (fun t => (F (k t) - F0) / k t)
      (-((F (k t) - F0 - k t * φ (k t)) / k t ^ 2 * (F (k t) - m * k t - z t))) t :=
    fun t ht => by
      have h1 := (((h.Fd (k t) (hk t ht)).comp t (hkd t ht)).sub_const F0).div (hkd t ht)
        (hk t ht).ne'
      refine h1.congr_deriv ?_
      have := (hk t ht).ne'
      simp only [Function.comp]
      field_simp
      ring
  set Q : ℝ → ℝ := fun t => e t * k t * Real.exp (-((F (k t) - F0) / k t / c)) with hQ
  have hqQ : ∀ t, T ≤ t → e t * k t ≤ Q t * Real.exp (M / c) := fun t ht => by
    have h1 : (F (k t) - F0) / k t / c ≤ M / c :=
      div_le_div_of_nonneg_right ((div_le_iff₀ (hk t ht)).mpr (hF2 t ht)) hc.le
    have h2 : 1 ≤ Real.exp (-((F (k t) - F0) / k t / c)) * Real.exp (M / c) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    simp only [hQ]
    rw [mul_assoc]
    exact le_mul_of_one_le_right (mul_pos (he t (hT.le.trans ht)) (hk t ht)).le h2
  have hQq : ∀ t, T ≤ t → Q t ≤ e t * k t := fun t ht => by
    have h0 : 0 ≤ F (k t) - F0 :=
      (mul_pos (hk t ht) (h.φ_pos _ (hk t ht))).le.trans (hF1 t ht)
    refine mul_le_of_le_one_right (mul_pos (he t (hT.le.trans ht)) (hk t ht)).le ?_
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (div_nonneg h0 (hk t ht).le) hc.le)
  have hQanti : AntitoneOn Q (Ici T) := by
    refine krx_nss_antitone (fun t ht => (krx_traj_stock_hasDerivAt h hed
      (hT.trans_le ht)).mul (((hHd t ht).div_const c).neg.exp)) fun t ht => ?_
    have hkt := hk t ht
    have het := he t (hT.le.trans ht)
    have hzt := hz t ht
    have hw : 0 ≤ F (k t) - F0 - k t * φ (k t) := by linarith [hF1 t ht]
    set y := F (k t) - F0 - k t * φ (k t) with hy
    set V := F (k t) - m * k t - z t with hV
    have h1 : y / k t * V / c ≤ -y := by
      rw [div_le_iff₀ hc, div_mul_eq_mul_div, div_le_iff₀ hkt]
      have := mul_le_mul_of_nonneg_left (hgr t ht) hw
      linarith
    have e1 : e t * (F (k t) - k t * φ (k t) - z t - 0 * Real.exp (-0 * t)) *
          Real.exp (-((F (k t) - F0) / k t / c)) +
        e t * k t * (Real.exp (-((F (k t) - F0) / k t / c)) * -(-(y / k t ^ 2 * V) / c)) =
        e t * Real.exp (-((F (k t) - F0) / k t / c)) *
          (y + y / k t * V / c - (z t - F0)) := by
      rw [hy]
      field_simp
      ring
    refine (le_of_eq e1).trans ?_
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos het (Real.exp_pos _)).le (by linarith)
  have hQlim : Tendsto Q atTop (𝓝 0) := by
    refine krx_traj_antitone_tendsto (T := T) (fun t ht => ?_) hQanti fun η hη => ?_
    · exact (mul_pos (mul_pos (he t (hT.le.trans ht)) (hk t ht)) (Real.exp_pos _)).le
    · refine ((hlim η hη).and_eventually (eventually_ge_atTop T)).mono fun t ht => ?_
      exact (hQq t ht.2).trans_lt ht.1
  have h0 := hQlim.mul_const (Real.exp (M / c))
  rw [zero_mul] at h0
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_ge_atTop 0] with t ht using (mul_pos (he t ht) (h.k_pos t ht)).le
  · filter_upwards [eventually_ge_atTop T] with t ht using hqQ t ht

/-- The discounted investment `e·k̇` has derivative `−e·ż` (`a = 0`). -/
theorem krx_nss_investment_hasDerivAt {F φ k z e : ℝ → ℝ} {m r ε : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => e t * (F (k t) - m * k t - z t))
      (-(e t * (z t * ((φ (k t) - r) / ε)))) t := by
  have hkd : HasDerivAt k (F (k t) - m * k t - z t) t :=
    (h.kd t ht.le).congr_deriv (by ring)
  have h1 := (h.Fd (k t) (h.k_pos t ht.le)).comp t hkd
  exact ((hed t ht).mul ((h1.sub (hkd.const_mul m)).sub (h.zd t ht))).congr_deriv
    (by simp only [Function.comp, Pi.sub_apply]; ring)

/-- **The case `φ > r` everywhere** (no steady state; capital may grow without bound). If `r ≠ m`
and the discounted stock has lim inf `0`, it tends to `0`. -/
theorem krx_traj_tvc_above {F φ k z e : ℝ → ℝ} {m r ε : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) (hφ : ∀ x, 0 < x → r < φ x)
    (hrm : r ≠ m) : Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hε := h.ε_pos
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < t := fun t ht => one_pos.trans_le ht
  have hk : ∀ t, 1 ≤ t → 0 < k t := fun t ht => h.k_pos t (hpos t ht).le
  have hz : ∀ t, 1 ≤ t → 0 < z t := fun t ht => h.z_pos t (hpos t ht).le
  have hep : ∀ t, 1 ≤ t → 0 < e t := fun t ht => he t (hpos t ht).le
  have hkd : ∀ t, 1 ≤ t → HasDerivAt k (F (k t) - m * k t - z t) t := fun t ht =>
    (h.kd t (hpos t ht).le).congr_deriv (by ring)
  have hzr : ∀ t, 1 ≤ t → 0 < z t * ((φ (k t) - r) / ε) := fun t ht =>
    mul_pos (hz t ht) (div_pos (sub_pos.mpr (hφ _ (hk t ht))) hε)
  have hWanti : AntitoneOn (fun t => e t * (F (k t) - m * k t - z t)) (Ici 1) :=
    krx_nss_antitone (fun t ht => krx_nss_investment_hasDerivAt h hed (hpos t ht))
      fun t ht => neg_nonpos.mpr (mul_pos (hep t ht) (hzr t ht)).le
  by_cases hsign : ∃ S, 1 ≤ S ∧ e S * (F (k S) - m * k S - z S) ≤ 0
  · obtain ⟨S, hS, hS0⟩ := hsign
    have hkanti : AntitoneOn k (Ici S) := krx_nss_antitone (fun t ht => hkd t (hS.trans ht))
      fun t ht => by
        have h1 := (hWanti hS (hS.trans ht) ht).trans hS0
        exact nonpos_of_mul_nonpos_right h1 (hep t (hS.trans ht))
    have hzmono : MonotoneOn z (Ici S) := krx_nss_monotone
      (fun t ht => h.zd t (hpos t (hS.trans ht))) fun t ht => (hzr t (hS.trans ht)).le
    refine krx_traj_tvc_of_signed h he hed hlim (hpos S hS) (Or.inr fun s hs t ht hst => ?_)
    have h1 := h.wage_mono.monotoneOn (hk t (hS.trans ht)) (hk s (hS.trans hs)) (hkanti hs ht hst)
    have h2 := hzmono hs ht hst
    simp only at h1 ⊢
    linarith
  push Not at hsign
  have hV : ∀ t, 1 ≤ t → 0 < F (k t) - m * k t - z t := fun t ht =>
    pos_of_mul_pos_right (hsign t ht) (hep t ht).le
  have hkmono : MonotoneOn k (Ici 1) := krx_nss_monotone hkd fun t ht => (hV t ht).le
  by_cases hbdd : ∃ K, ∀ t, 1 ≤ t → k t ≤ K
  · obtain ⟨K, hK⟩ := hbdd
    have hK0 : 0 < K := (hk 1 le_rfl).trans_le (hK 1 le_rfl)
    exact (krx_traj_not_stuck h hK0 (hφ K hK0) one_pos hK).elim
  push Not at hbdd
  have hktop : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨S, hS, hSb⟩ := hbdd b
    filter_upwards [eventually_ge_atTop S] with t ht
    exact hSb.le.trans (hkmono hS (hS.trans ht : 1 ≤ t) ht)
  have hφanti : AntitoneOn (fun t => φ (k t)) (Ici 1) := fun s hs t ht hst =>
    h.φ_anti.antitoneOn (hk s hs) (hk t ht) (hkmono hs ht hst)
  obtain ⟨R, hR, hrR, hRle⟩ := krx_nss_limit hφanti fun t ht => (hφ _ (hk t ht)).le
  by_cases hlow : ∃ S, 1 ≤ S ∧ φ (k S) ≤ m
  · exfalso
    obtain ⟨S, hS, hSm⟩ := hlow
    obtain ⟨t, h4, h5⟩ := ((hlim _ (mul_pos (hep S hS) (hk S hS))).and_eventually
      (eventually_ge_atTop S)).exists
    have h6 := krx_traj_growth_ge (z := e) (w := fun t => m - φ (k t)) (c := 0) h5
      (fun u h1 _ => hep u (hS.trans h1)) (fun u h1 _ => hed u (hpos u (hS.trans h1)))
      fun u h1 _ => by
        have := hφanti hS (hS.trans h1 : 1 ≤ u) h1
        simp only at this
        linarith
    rw [zero_mul, Real.exp_zero, mul_one] at h6
    have h7 := mul_le_mul h6 (hkmono hS (hS.trans h5 : 1 ≤ t) h5) (hk S hS).le
      (hep t (hS.trans h5)).le
    linarith
  push Not at hlow
  have hmR : m ≤ R := ge_of_tendsto hR (by
    filter_upwards [eventually_ge_atTop 1] with t ht using (hlow t ht).le)
  set L := R - m - (R - r) / ε with hL
  have hêlim : Tendsto (fun t => φ (k t) - m - (φ (k t) - r) / ε) atTop (𝓝 L) :=
    (hR.sub_const m).sub ((hR.sub_const r).div_const ε)
  by_cases hLpos : 0 < L
  · obtain ⟨T, hT⟩ := eventually_atTop.mp (hêlim.eventually_const_le (half_lt_self hLpos))
    exact krx_traj_tvc_of_price_decay h he hed hlim (T := max T 1)
      (one_pos.trans_le (le_max_right _ _)) (half_pos hLpos)
      fun t ht => hT t ((le_max_left _ _).trans ht)
  -- `z ≤ X k`
  set X := F (k 1) / k 1 + φ (k 1) + |m| with hX
  have hk1 := hk 1 le_rfl
  have hF1 : 0 < F (k 1) := by
    have := h.wage_pos _ hk1
    have := mul_pos hk1 (h.φ_pos _ hk1)
    linarith
  have hXpos : 0 < X := by
    have := div_pos hF1 hk1
    have := h.φ_pos _ hk1
    have := abs_nonneg m
    linarith
  have hzX : ∀ t, 1 ≤ t → z t ≤ X * k t := fun t ht => by
    have h1 := krx_traj_tangent h hk1 (hk t ht)
    have h2 := hV t ht
    have h3 : F (k 1) ≤ F (k 1) / k 1 * k t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk1]
      exact mul_le_mul_of_nonneg_left (hkmono (mem_Ici.mpr le_rfl) ht ht) hF1.le
    have h4 := mul_pos hk1 (h.φ_pos _ hk1)
    have h5 : -(m * k t) ≤ |m| * k t := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs m) (hk t ht).le
    simp only [hX]
    nlinarith
  have hnotle : ∀ S, 1 ≤ S → ¬ ∀ t, S ≤ t → φ (k t) - m - (φ (k t) - r) / ε ≤ 0 := by
    intro S hS hall
    obtain ⟨t, h4, h5⟩ := ((hlim (e S * z S / X) (div_pos (mul_pos (hep S hS) (hz S hS))
      hXpos)).and_eventually (eventually_ge_atTop S)).exists
    have h6 := krx_traj_growth_ge (z := fun t => e t * z t)
      (w := fun t => -(φ (k t) - m - (φ (k t) - r) / ε)) (c := 0) h5
      (fun u h1 _ => mul_pos (hep u (hS.trans h1)) (hz u (hS.trans h1)))
      (fun u h1 _ => ((hed u (hpos u (hS.trans h1))).mul
        (h.zd u (hpos u (hS.trans h1)))).congr_deriv (by ring))
      fun u h1 _ => by linarith [hall u h1]
    rw [zero_mul, Real.exp_zero, mul_one] at h6
    rw [lt_div_iff₀ hXpos] at h4
    have h7 := mul_le_mul_of_nonneg_left (hzX t (hS.trans h5)) (hep t (hS.trans h5)).le
    linarith
  have hform : ∀ t, φ (k t) - m - (φ (k t) - r) / ε = (1 - 1 / ε) * (φ (k t) - R) + L :=
    fun t => by simp only [hL]; ring
  have hcoef : 0 < 1 - 1 / ε := by
    by_contra hcon
    refine hnotle 1 le_rfl fun t ht => ?_
    rw [hform t]
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) (sub_nonneg.mpr (hRle t ht))
    linarith
  have hL0 : L = 0 := by
    refine le_antisymm (not_lt.mp hLpos) ?_
    by_contra hneg
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hêlim.eventually_le_const (not_le.mp hneg))
    exact hnotle (max T 1) (le_max_right _ _) fun t ht => hT t ((le_max_left _ _).trans ht)
  have hmR' : m < R := by
    refine lt_of_le_of_ne hmR fun hcon => hrm ?_
    have h1 : (R - r) / ε = 0 := by rw [hL, ← hcon, sub_self, zero_sub, neg_eq_zero] at hL0
                                    rwa [← hcon]
    rcases div_eq_zero_iff.mp h1 with h2 | h2
    · linarith
    · exact absurd h2 hε.ne'
  set s := (R - m) / 2 with hs
  have hspos : 0 < s := by linarith
  -- `F(k) ≤ (R + s/4) k` eventually
  have hFle : ∀ᶠ t in atTop, F (k t) ≤ (R + s / 4) * k t := by
    obtain ⟨N, hN1, hN⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hR.eventually_le_const (by linarith : R < R + s / 8))).exists
    filter_upwards [hktop.eventually_ge_atTop (F (k N) / (s / 8)), eventually_ge_atTop N]
      with t ht htN
    have h1 := krx_traj_tangent h (hk N hN1) (hk t (hN1.trans htN))
    rw [div_le_iff₀ (by positivity)] at ht
    have h2 := mul_pos (hk N hN1) (h.φ_pos _ (hk N hN1))
    have h3 := mul_le_mul_of_nonneg_right hN (hk t (hN1.trans htN)).le
    nlinarith
  have hêle : ∀ᶠ t in atTop, φ (k t) - m - (φ (k t) - r) / ε ≤ s / 4 :=
    hêlim.eventually_le_const (by rw [hL0]; positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hFle.and hêle)
  by_cases hsmall : ∃ S, ∀ t, S ≤ t → z t ≤ s * k t
  · obtain ⟨S, hS⟩ := hsmall
    refine krx_traj_tvc_of_growth h he hed hlim (T := max S 1)
      (one_pos.trans_le (le_max_right _ _)) hspos fun t ht => ?_
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have h1 := hS t ((le_max_left _ _).trans ht)
    have h2 := h.wage_pos _ (hk t ht1)
    have h3 := mul_le_mul_of_nonneg_left (hRle t ht1) (hk t ht1).le
    have h4 : s * k t = (R - m) * k t - s * k t := by simp only [hs]; ring
    nlinarith
  · exfalso
    push Not at hsmall
    obtain ⟨t1, ht1, hzt1⟩ := hsmall (max T 1)
    have ht1T : T ≤ t1 := (le_max_left _ _).trans ht1
    have ht11 : 1 ≤ t1 := (le_max_right _ _).trans ht1
    have hrate : ∀ t, t1 ≤ t → (φ (k t) - r) / ε ≥ R - m - s / 4 := fun t ht => by
      have h1 := (hT t (ht1T.trans ht)).2
      have h2 := hRle t (ht11.trans ht)
      linarith
    have hstay := krx_traj_trap (k := fun t => s * k t - z t) (b := 0) (s := t1)
      (fun t ht => (((hkd t (ht11.trans ht)).const_mul s).sub
        (h.zd t (hpos t (ht11.trans ht)))).continuousAt.continuousWithinAt)
      (by linarith) fun t ht _ hu => by
        have ht1' := ht11.trans ht
        refine ⟨_, ?_, ((hkd t ht1').const_mul s).sub (h.zd t (hpos t ht1'))⟩
        have hzt : z t = s * k t := by linarith
        rw [hzt]
        have h1 := (hT t (ht1T.trans ht)).1
        have h2 := mul_pos hspos (hk t ht1')
        have h3 := mul_le_mul_of_nonneg_left (hrate t ht).le h2.le
        have h4 := mul_le_mul_of_nonneg_left h1 hspos.le
        have h5 := mul_pos hspos h2
        have h6 : R - m = 2 * s := by simp only [hs]; ring
        have h7 : R = 2 * s + m := by linarith
        rw [h7] at h3 h4
        nlinarith
    set x1 := z t1 / k t1 with hx1
    have hx1pos : 0 < x1 := div_pos (hz t1 ht11) (hk t1 ht11)
    set τ := X / (s / 2 * x1) with hτ
    have hτpos : 0 < τ := by positivity
    have hgrow := krx_traj_growth_ge (z := fun t => z t / k t)
      (w := fun t => (φ (k t) - r) / ε - (F (k t) - m * k t - z t) / k t) (c := s / 2)
      (s := t1) (t := t1 + τ) (by linarith)
      (fun u h1 _ => div_pos (hz u (ht11.trans h1)) (hk u (ht11.trans h1)))
      (fun u h1 _ => ((h.zd u (hpos u (ht11.trans h1))).div (hkd u (ht11.trans h1))
        (hk u (ht11.trans h1)).ne').congr_deriv (by
          have := (hk u (ht11.trans h1)).ne'
          field_simp))
      fun u h1 _ => by
        have hku := hk u (ht11.trans h1)
        have h2 := (hT u (ht1T.trans h1)).1
        have h3 := hstay u h1
        have h4 : (F (k u) - m * k u - z u) / k u ≤ R + s / 4 - m - s := by
          rw [div_le_iff₀ hku]
          nlinarith
        have h5 := hrate u h1
        linarith
    have h1 := hzX (t1 + τ) (by linarith)
    rw [← div_le_iff₀ (hk (t1 + τ) (by linarith))] at h1
    have h2 : s / 2 * (t1 + τ - t1) + 1 ≤ Real.exp (s / 2 * (t1 + τ - t1)) :=
      Real.add_one_le_exp _
    have h3 := mul_le_mul_of_nonneg_left h2 hx1pos.le
    have h4 : x1 * (s / 2 * (t1 + τ - t1) + 1) = X + x1 := by
      rw [add_sub_cancel_left, hτ]; field_simp
    linarith

/-- **The case `φ < r` everywhere** (no steady state; capital may shrink to `0`). If `r ≠ m` and
the discounted stock has lim inf `0`, it tends to `0`. -/
theorem krx_traj_tvc_below {F φ k z e : ℝ → ℝ} {m r ε : ℝ}
    (h : krx_Trajectory F φ m r ε 0 0 k z) (he : ∀ t, 0 ≤ t → 0 < e t)
    (hed : ∀ t, 0 < t → HasDerivAt e (e t * (m - φ (k t))) t)
    (hlim : ∀ η > 0, ∃ᶠ t in atTop, e t * k t < η) (hφ : ∀ x, 0 < x → φ x < r)
    (hrm : r ≠ m) : Tendsto (fun t => e t * k t) atTop (𝓝 0) := by
  have hε := h.ε_pos
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < t := fun t ht => one_pos.trans_le ht
  have hk : ∀ t, 1 ≤ t → 0 < k t := fun t ht => h.k_pos t (hpos t ht).le
  have hz : ∀ t, 1 ≤ t → 0 < z t := fun t ht => h.z_pos t (hpos t ht).le
  have hep : ∀ t, 1 ≤ t → 0 < e t := fun t ht => he t (hpos t ht).le
  have hkd : ∀ t, 1 ≤ t → HasDerivAt k (F (k t) - m * k t - z t) t := fun t ht =>
    (h.kd t (hpos t ht).le).congr_deriv (by ring)
  have hzr : ∀ t, 1 ≤ t → z t * ((φ (k t) - r) / ε) < 0 := fun t ht =>
    mul_neg_of_pos_of_neg (hz t ht) (div_neg_of_neg_of_pos (sub_neg.mpr (hφ _ (hk t ht))) hε)
  have hzanti : AntitoneOn z (Ici 1) := krx_nss_antitone (fun t ht => h.zd t (hpos t ht))
    fun t ht => (hzr t ht).le
  have hWmono : MonotoneOn (fun t => e t * (F (k t) - m * k t - z t)) (Ici 1) :=
    krx_nss_monotone (fun t ht => krx_nss_investment_hasDerivAt h hed (hpos t ht))
      fun t ht => neg_nonneg.mpr (mul_neg_of_pos_of_neg (hep t ht) (hzr t ht)).le
  by_cases hsign : ∃ S, 1 ≤ S ∧ 0 ≤ e S * (F (k S) - m * k S - z S)
  · obtain ⟨S, hS, hS0⟩ := hsign
    have hkmono : MonotoneOn k (Ici S) := krx_nss_monotone (fun t ht => hkd t (hS.trans ht))
      fun t ht => by
        have h1 := hS0.trans (hWmono hS (hS.trans ht) ht)
        exact nonneg_of_mul_nonneg_right h1 (hep t (hS.trans ht))
    refine krx_traj_tvc_of_signed h he hed hlim (hpos S hS) (Or.inl fun s hs t ht hst => ?_)
    have h1 := h.wage_mono.monotoneOn (hk s (hS.trans hs)) (hk t (hS.trans ht)) (hkmono hs ht hst)
    have h2 := hzanti (hS.trans hs) (hS.trans ht) hst
    simp only at h1 ⊢
    linarith
  push Not at hsign
  have hV : ∀ t, 1 ≤ t → F (k t) - m * k t - z t < 0 := fun t ht =>
    neg_of_mul_neg_right (hsign t ht) (hep t ht).le
  have hkanti : AntitoneOn k (Ici 1) := krx_nss_antitone hkd fun t ht => (hV t ht).le
  by_cases hhigh : ∃ S, 1 ≤ S ∧ m < φ (k S)
  · obtain ⟨S, hS, hSm⟩ := hhigh
    refine krx_traj_tvc_of_below h he hed (hk S hS) hSm ?_
    filter_upwards [eventually_ge_atTop S] with t ht using hkanti hS (hS.trans ht : 1 ≤ t) ht
  push Not at hhigh
  obtain ⟨κ, hκ, hκ0, hκle⟩ := krx_nss_limit hkanti fun t ht => (hk t ht).le
  rcases hκ0.lt_or_eq with hκpos | hκz
  · exfalso
    obtain ⟨t, h4, h5⟩ := ((hlim _ (mul_pos (hep 1 le_rfl) hκpos)).and_eventually
      (eventually_ge_atTop 1)).exists
    have h6 := krx_traj_growth_ge (z := e) (w := fun t => m - φ (k t)) (c := 0) h5
      (fun u h1 _ => hep u h1) (fun u h1 _ => hed u (hpos u h1))
      fun u h1 _ => by linarith [hhigh u h1]
    rw [zero_mul, Real.exp_zero, mul_one] at h6
    have h7 := mul_le_mul h6 (hκle t h5) hκpos.le (hep t h5).le
    linarith
  rw [← hκz] at hκ
  have hφmono : AntitoneOn (fun t => -φ (k t)) (Ici 1) := fun s hs t ht hst =>
    neg_le_neg (h.φ_anti.antitoneOn (hk t ht) (hk s hs) (hkanti hs ht hst))
  obtain ⟨R', hR', -, hRle'⟩ := krx_nss_limit hφmono (b := -m) fun t ht => neg_le_neg (hhigh t ht)
  have hR : Tendsto (fun t => φ (k t)) atTop (𝓝 (-R')) := by simpa using hR'.neg
  set R := -R' with hRdef
  have hRle : ∀ t, 1 ≤ t → φ (k t) ≤ R := fun t ht => by linarith [hRle' t ht]
  have hRm : R ≤ m := le_of_tendsto hR (by
    filter_upwards [eventually_ge_atTop 1] with t ht using hhigh t ht)
  have hRr : R ≤ r := le_of_tendsto hR (by
    filter_upwards [eventually_ge_atTop 1] with t ht using (hφ _ (hk t ht)).le)
  rcases hRm.lt_or_eq with hRm' | hRm'
  · -- `k` declines at a rate of at least `m − R`
    have hFanti : AntitoneOn (fun t => F (k t)) (Ici 1) := fun s hs t ht hst =>
      (krx_traj_F_mono h).monotoneOn (hk t ht) (hk s hs) (hkanti hs ht hst)
    obtain ⟨F0, hF0, -, -⟩ := krx_nss_limit hFanti (b := 0) fun t ht => by
      have := h.wage_pos _ (hk t ht)
      have := mul_pos (hk t ht) (h.φ_pos _ (hk t ht))
      linarith
    have hzF : ∀ t, 1 ≤ t → F0 ≤ z t := fun t ht => by
      have h1 : Tendsto (fun s => F (k s) - m * k s) atTop (𝓝 F0) := by
        simpa using hF0.sub (hκ.const_mul m)
      refine le_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop t] with s hs
      have h2 := hV s (ht.trans hs)
      have h3 := hzanti ht (ht.trans hs : 1 ≤ s) hs
      linarith
    have hFu : ∀ t, 1 ≤ t → F (k t) - F0 ≤ R * k t := fun t ht => by
      have h1 : Tendsto (fun s => F (k s) + R * (k t - k s)) atTop (𝓝 (F0 + R * (k t - 0))) :=
        hF0.add ((tendsto_const_nhds.sub hκ).const_mul R)
      have h2 : F (k t) ≤ F0 + R * (k t - 0) := by
        refine ge_of_tendsto h1 ?_
        filter_upwards [eventually_ge_atTop t] with s hs
        have h3 := krx_traj_tangent h (hk s (ht.trans hs)) (hk t ht)
        have h4 := mul_le_mul_of_nonneg_right (hRle s (ht.trans hs))
          (sub_nonneg.mpr (hkanti ht (ht.trans hs : 1 ≤ s) hs))
        linarith
      linarith
    have hFl : ∀ t, 1 ≤ t → k t * φ (k t) ≤ F (k t) - F0 := fun t ht => by
      have h1 : Tendsto (fun s => F (k t) + φ (k t) * (k s - k t)) atTop
          (𝓝 (F (k t) + φ (k t) * (0 - k t))) :=
        tendsto_const_nhds.add ((hκ.sub_const (k t)).const_mul _)
      have h2 := le_of_tendsto_of_tendsto hF0 h1 (by
        filter_upwards [eventually_ge_atTop 1] with s hs
        exact krx_traj_tangent h (hk t ht) (hk s hs))
      linarith
    refine krx_traj_tvc_of_decline h he hed hlim one_pos (sub_pos.mpr hRm') (fun t ht => ?_)
      hFl hFu hzF
    have h1 := hFu t ht
    have h2 := hzF t ht
    linarith
  · -- `R = m < r`: discounted consumption decays
    have hmr : m < r := lt_of_le_of_ne (hRm' ▸ hRr) (Ne.symm hrm)
    have hêlim : Tendsto (fun t => φ (k t) - m - (φ (k t) - r) / ε) atTop
        (𝓝 (R - m - (R - r) / ε)) := (hR.sub_const m).sub ((hR.sub_const r).div_const ε)
    have hLpos : 0 < R - m - (R - r) / ε := by
      rw [hRm', sub_self, zero_sub, ← neg_div, neg_sub]
      exact div_pos (sub_pos.mpr hmr) hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hêlim.eventually_const_le (half_lt_self hLpos))
    exact krx_traj_tvc_of_price_decay h he hed hlim (T := max T 1)
      (one_pos.trans_le (le_max_right _ _)) (half_pos hLpos)
      fun t ht => hT t ((le_max_left _ _).trans ht)

/-- **Transversality without a steady state** (Acemoglu §20.1, MS pp. 818–819). Standing
assumptions on `f`, condition (20.21), any `g`, no Inada condition and no steady state assumed. If
`ρ + εg ≠ n + g` (the book's discounting assumption is `>`), every equilibrium satisfies
the household's maximum-principle conditions, transversality included. -/
theorem krx_maxPrinciple_holds_of_discount_ne {E : krx_Economy} {P : krx_Path}
    (hE : krx_Admissible E) (hconc : StrictConcaveOn ℝ (Ici 0) E.f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hΔ : krx_Δ E = 0) (hd : E.ρ + krx_ε E * E.g ≠ E.n + E.g)
    (h : krx_Equilibrium E P) : krx_MaxPrinciple E P := by
  by_cases hks : ∃ ks, 0 < ks ∧ E.BM * deriv E.f ks = E.ρ + krx_ε E * E.g
  · obtain ⟨ks, hk, hk'⟩ := hks
    exact krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 (Or.inr hΔ) hk hk' h
  push Not at hks
  have htr := krx_trajectory_of_equilibrium hE hconc hdiff hfpos hf0 h (a := 0) (g' := 0) le_rfl
    fun t => by rw [hΔ]; simp
  obtain ⟨A, hA, e, μ, he, hed, hee, hμ, hμd, hek, hlim⟩ :=
    krx_discounted_stock hE hconc hdiff hfpos hf0 h
  refine ⟨μ, hμ, hμd, Tendsto.congr hek ?_⟩
  have hconn : ∀ x y, 0 < x → 0 < y → E.BM * deriv E.f x < E.ρ + krx_ε E * E.g →
      E.ρ + krx_ε E * E.g < E.BM * deriv E.f y → False := fun x y hx hy h1 h2 => by
    obtain ⟨c, hc, hcv⟩ := (isPreconnected_Ioi (a := (0 : ℝ))).intermediate_value hx hy
      (continuousOn_const.mul (krx_deriv_continuousOn hconc hdiff)) ⟨h1.le, h2.le⟩
    exact hks c hc hcv
  rcases lt_or_gt_of_ne (hks 1 one_pos) with h1 | h1
  · exact krx_traj_tvc_below htr he hed hlim (fun x hx => by
      rcases lt_or_gt_of_ne (hks x hx) with h2 | h2
      · exact h2
      · exact (hconn 1 x one_pos hx h1 h2).elim) hd
  · exact krx_traj_tvc_above htr he hed hlim (fun x hx => by
      rcases lt_or_gt_of_ne (hks x hx) with h2 | h2
      · exact (hconn x 1 hx one_pos h2 h1).elim
      · exact h2) hd

/-- Uniqueness of equilibrium under (20.21) and `ρ + εg ≠ n + g`, no steady state assumed. -/
theorem krx_equilibrium_unique_of_discount_ne {E : krx_Economy} {P Q : krx_Path}
    (hE : krx_Admissible E) (hconc : StrictConcaveOn ℝ (Ici 0) E.f)
    (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k) (hfpos : ∀ k, 0 < k → 0 < deriv E.f k)
    (hf0 : 0 ≤ E.f 0) (hΔ : krx_Δ E = 0) (hd : E.ρ + krx_ε E * E.g ≠ E.n + E.g)
    (h : krx_Equilibrium E P) (h' : krx_Equilibrium E Q) : krx_SamePath P Q :=
  krx_equilibrium_unique_of_maxPrinciple hE hconc hdiff hfpos hf0 (Or.inr hΔ) h h'
    (krx_maxPrinciple_holds_of_discount_ne hE hconc hdiff hfpos hf0 hΔ hd h)
    (krx_maxPrinciple_holds_of_discount_ne hE hconc hdiff hfpos hf0 hΔ hd h')

end KRXNoSteadyState

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The borderline economy: technology and capital path

Ingredients of the counterexample in `KRXBorderline`. With `h(τ) = (τ/20) sin(log(1 + τ²))`, the
intensive production function is `f(k) = 2√(k(1 + h(log k)²)) + k`: strictly concave, increasing,
`f(0) = 0`, but `f' > 1` everywhere with `f'(∞) = 1`, so there is no steady state when
`ρ + εg = n + g = 1`.

* `krx_bl_h_hasDerivAt`, `krx_bl_h1_hasDerivAt`, `krx_bl_h1_abs`, `krx_bl_h2_abs`: `h` is slowly
  varying.
* `krx_bl_f_facts`: the standing assumptions on `f`.
* `krx_bl_scalar_ode`: solutions of `τ̇ = 1/W(τ)` by inverting an integral.
* `krx_bl_path`: a path with `k̇ = z = √(k(1 + h(log k)²))` from `k(0) = 1`, `k → ∞`; it solves
  the resource constraint and the Euler equation, and `k/z² = 1/(1 + h(log k)²)`.
* `krx_bl_oscillates`: `k/z²` equals `1` at arbitrarily late dates, and is below every `η > 0` at
  arbitrarily late dates.
* `krx_bl_sojourn`: `log k` changes by a bounded amount on any late interval on which `k/z²` is
  bounded away from `0`.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory

section KRXBorderlineTechnology

/-- `h(τ) = (τ/20) sin(log(1 + τ²))`. -/
noncomputable def krx_bl_h (τ : ℝ) : ℝ := τ / 20 * Real.sin (Real.log (1 + τ ^ 2))

/-- `h'`. -/
noncomputable def krx_bl_h1 (τ : ℝ) : ℝ :=
  (Real.sin (Real.log (1 + τ ^ 2)) +
    2 * τ ^ 2 / (1 + τ ^ 2) * Real.cos (Real.log (1 + τ ^ 2))) / 20

/-- `h''`. -/
noncomputable def krx_bl_h2 (τ : ℝ) : ℝ :=
  (Real.cos (Real.log (1 + τ ^ 2)) * (2 * τ / (1 + τ ^ 2)) +
    (4 * τ / (1 + τ ^ 2) ^ 2 * Real.cos (Real.log (1 + τ ^ 2)) -
      2 * τ ^ 2 / (1 + τ ^ 2) * (Real.sin (Real.log (1 + τ ^ 2)) * (2 * τ / (1 + τ ^ 2))))) / 20

theorem krx_bl_log_hasDerivAt (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => Real.log (1 + τ ^ 2)) (2 * τ / (1 + τ ^ 2)) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) (2 * τ) τ := by
    simpa using (hasDerivAt_pow 2 τ).const_add 1
  exact h1.log (by positivity)

theorem krx_bl_h_hasDerivAt (τ : ℝ) : HasDerivAt krx_bl_h (krx_bl_h1 τ) τ := by
  have h1 := ((hasDerivAt_id' τ).div_const 20).mul (krx_bl_log_hasDerivAt τ).sin
  refine h1.congr_deriv ?_
  unfold krx_bl_h1
  have : (1 + τ ^ 2) ≠ 0 := by positivity
  field_simp

theorem krx_bl_h1_hasDerivAt (τ : ℝ) : HasDerivAt krx_bl_h1 (krx_bl_h2 τ) τ := by
  have h0 : (1 + τ ^ 2) ≠ 0 := by positivity
  have hq : HasDerivAt (fun τ : ℝ => 2 * τ ^ 2 / (1 + τ ^ 2)) (4 * τ / (1 + τ ^ 2) ^ 2) τ := by
    have h1 : HasDerivAt (fun τ : ℝ => 2 * τ ^ 2) (4 * τ) τ := by
      refine ((hasDerivAt_pow 2 τ).const_mul 2).congr_deriv ?_
      norm_num; ring
    have h2 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) (2 * τ) τ := by
      simpa using (hasDerivAt_pow 2 τ).const_add 1
    refine (h1.div h2 h0).congr_deriv ?_
    field_simp
    ring
  refine (((krx_bl_log_hasDerivAt τ).sin.add (hq.mul (krx_bl_log_hasDerivAt τ).cos)).div_const
    20).congr_deriv ?_
  unfold krx_bl_h2
  ring

theorem krx_bl_ratio_bounds (τ : ℝ) : |2 * τ / (1 + τ ^ 2)| ≤ 1 ∧
    0 ≤ 2 * τ ^ 2 / (1 + τ ^ 2) ∧ 2 * τ ^ 2 / (1 + τ ^ 2) ≤ 2 ∧
    |4 * τ / (1 + τ ^ 2) ^ 2| ≤ 2 := by
  have h0 : 0 < 1 + τ ^ 2 := by positivity
  have h1 : |2 * τ / (1 + τ ^ 2)| ≤ 1 := by
    rw [abs_le, le_div_iff₀ h0, div_le_iff₀ h0]
    constructor <;> nlinarith [sq_nonneg (τ - 1), sq_nonneg (τ + 1)]
  refine ⟨h1, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ h0]; nlinarith
  · have e : 4 * τ / (1 + τ ^ 2) ^ 2 = 2 * τ / (1 + τ ^ 2) * (2 / (1 + τ ^ 2)) := by
      field_simp; ring
    have h2 : |2 / (1 + τ ^ 2)| ≤ 2 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ h0]; nlinarith [sq_nonneg τ]
    rw [e, abs_mul]
    calc |2 * τ / (1 + τ ^ 2)| * |2 / (1 + τ ^ 2)| ≤ 1 * 2 :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2

theorem krx_bl_h1_abs (τ : ℝ) : |krx_bl_h1 τ| ≤ 3 / 20 := by
  obtain ⟨-, h2, h3, -⟩ := krx_bl_ratio_bounds τ
  unfold krx_bl_h1
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (abs_add_le _ _).trans ?_
  have h4 := Real.abs_sin_le_one (Real.log (1 + τ ^ 2))
  have h5 := Real.abs_cos_le_one (Real.log (1 + τ ^ 2))
  rw [abs_mul, abs_of_nonneg h2]
  have := mul_le_mul h3 h5 (abs_nonneg _) (by norm_num)
  linarith

theorem krx_bl_h2_abs (τ : ℝ) : |krx_bl_h2 τ| ≤ 1 / 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := krx_bl_ratio_bounds τ
  unfold krx_bl_h2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  have hs := Real.abs_sin_le_one (Real.log (1 + τ ^ 2))
  have hc := Real.abs_cos_le_one (Real.log (1 + τ ^ 2))
  set S := Real.sin (Real.log (1 + τ ^ 2))
  set C := Real.cos (Real.log (1 + τ ^ 2))
  have e1 : |C * (2 * τ / (1 + τ ^ 2))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hc h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have e2 : |4 * τ / (1 + τ ^ 2) ^ 2 * C| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul h4 hc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e3 : |2 * τ ^ 2 / (1 + τ ^ 2) * (S * (2 * τ / (1 + τ ^ 2)))| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg h2]
    have := mul_le_mul hs h1 (abs_nonneg _) zero_le_one
    exact (mul_le_mul h3 this (by positivity) (by norm_num)).trans (by norm_num)
  have e4 := (abs_add_le (C * (2 * τ / (1 + τ ^ 2))) (4 * τ / (1 + τ ^ 2) ^ 2 * C -
    2 * τ ^ 2 / (1 + τ ^ 2) * (S * (2 * τ / (1 + τ ^ 2)))))
  have e5 := abs_sub (4 * τ / (1 + τ ^ 2) ^ 2 * C)
    (2 * τ ^ 2 / (1 + τ ^ 2) * (S * (2 * τ / (1 + τ ^ 2))))
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem krx_bl_h_abs (τ : ℝ) : |krx_bl_h τ| ≤ |τ| := by
  unfold krx_bl_h
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  have h1 := Real.abs_sin_le_one (Real.log (1 + τ ^ 2))
  have h2 := abs_nonneg τ
  have h3 := abs_nonneg (Real.sin (Real.log (1 + τ ^ 2)))
  nlinarith

/-- `√(1 + h²)`, positive. -/
noncomputable def krx_bl_s (τ : ℝ) : ℝ := Real.sqrt (1 + krx_bl_h τ ^ 2)

theorem krx_bl_s_pos (τ : ℝ) : 0 < krx_bl_s τ := Real.sqrt_pos.mpr (by positivity)

theorem krx_bl_s_sq (τ : ℝ) : krx_bl_s τ ^ 2 = 1 + krx_bl_h τ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem krx_bl_s_le (τ : ℝ) : krx_bl_s τ ≤ 1 + |τ| := by
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  have h1 := krx_bl_h_abs τ
  have h2 : krx_bl_h τ ^ 2 ≤ |τ| ^ 2 := by
    rw [← sq_abs (krx_bl_h τ)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [abs_nonneg τ]

theorem krx_bl_s_hasDerivAt (τ : ℝ) :
    HasDerivAt krx_bl_s (krx_bl_h τ * krx_bl_h1 τ / krx_bl_s τ) τ := by
  have h1 : HasDerivAt (fun τ => 1 + krx_bl_h τ ^ 2) (2 * krx_bl_h τ * krx_bl_h1 τ) τ := by
    simpa using ((krx_bl_h_hasDerivAt τ).pow 2).const_add 1
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  have := (krx_bl_s_pos τ).ne'
  change 2 * krx_bl_h τ * krx_bl_h1 τ / (2 * krx_bl_s τ) = _
  field_simp

/-- The net marginal product as a function of `τ = log k`:
`Γ(τ) = e^{−τ/2}(1 + h² + 2hh')/√(1 + h²)`. -/
noncomputable def krx_bl_Γ (τ : ℝ) : ℝ :=
  Real.exp (-(τ / 2)) * ((1 + krx_bl_h τ ^ 2 + 2 * krx_bl_h τ * krx_bl_h1 τ) / krx_bl_s τ)

theorem krx_bl_Γ_pos (τ : ℝ) : 0 < krx_bl_Γ τ := by
  have h1 := abs_le.mp (krx_bl_h1_abs τ)
  have h2 : 0 < 1 + krx_bl_h τ ^ 2 + 2 * krx_bl_h τ * krx_bl_h1 τ := by
    nlinarith [sq_nonneg (krx_bl_h τ + krx_bl_h1 τ)]
  exact mul_pos (Real.exp_pos _) (div_pos h2 (krx_bl_s_pos τ))

theorem krx_bl_Γ_strictAnti : StrictAnti krx_bl_Γ := by
  have hd : ∀ τ, HasDerivAt krx_bl_Γ (Real.exp (-(τ / 2)) / krx_bl_s τ *
      (-(1 + krx_bl_h τ ^ 2) / 2 + (2 * krx_bl_h1 τ ^ 2 + 2 * krx_bl_h τ * krx_bl_h2 τ) -
        (2 * krx_bl_h τ * krx_bl_h1 τ) ^ 2 / (2 * (1 + krx_bl_h τ ^ 2)))) τ := fun τ => by
    have hs := (krx_bl_s_pos τ).ne'
    have he : HasDerivAt (fun τ : ℝ => Real.exp (-(τ / 2))) (Real.exp (-(τ / 2)) * (-(1 / 2))) τ :=
      ((hasDerivAt_id' τ).div_const 2).neg.exp
    have hn : HasDerivAt (fun τ => 1 + krx_bl_h τ ^ 2 + 2 * krx_bl_h τ * krx_bl_h1 τ)
        (2 * krx_bl_h τ * krx_bl_h1 τ + (2 * krx_bl_h1 τ * krx_bl_h1 τ +
          2 * krx_bl_h τ * krx_bl_h2 τ)) τ := by
      refine (((krx_bl_h_hasDerivAt τ).pow 2).const_add 1 |>.add
        (((krx_bl_h_hasDerivAt τ).const_mul 2).mul (krx_bl_h1_hasDerivAt τ))).congr_deriv ?_
      norm_num
    refine (he.mul (hn.div (krx_bl_s_hasDerivAt τ) hs)).congr_deriv ?_
    simp only [Pi.div_apply]
    rw [← krx_bl_s_sq τ]
    have h2 : krx_bl_h τ ^ 2 = krx_bl_s τ ^ 2 - 1 := by rw [krx_bl_s_sq]; ring
    field_simp
    ring
  refine strictAnti_of_deriv_neg fun τ => ?_
  rw [(hd τ).deriv]
  refine mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) (krx_bl_s_pos τ)) ?_
  have h1 := abs_le.mp (krx_bl_h1_abs τ)
  have h2 := abs_le.mp (krx_bl_h2_abs τ)
  have h3 : 0 ≤ (2 * krx_bl_h τ * krx_bl_h1 τ) ^ 2 / (2 * (1 + krx_bl_h τ ^ 2)) := by positivity
  have h4 : krx_bl_h1 τ ^ 2 ≤ 9 / 400 := by nlinarith
  have h5 : 2 * krx_bl_h τ * krx_bl_h2 τ ≤ 1 / 4 * (1 + krx_bl_h τ ^ 2) := by
    rcases le_or_gt 0 (krx_bl_h τ) with h | h
    · nlinarith [sq_nonneg (krx_bl_h τ - 1)]
    · nlinarith [sq_nonneg (krx_bl_h τ + 1)]
  nlinarith [sq_nonneg (krx_bl_h τ)]

/-- The production function `f(k) = 2√k √(1 + h(log k)²) + k`. -/
noncomputable def krx_bl_f (k : ℝ) : ℝ := 2 * (Real.sqrt k * krx_bl_s (Real.log k)) + k

theorem krx_bl_f_hasDerivAt {k : ℝ} (hk : 0 < k) :
    HasDerivAt krx_bl_f (krx_bl_Γ (Real.log k) + 1) k := by
  have h1 := ((Real.hasDerivAt_sqrt hk.ne').mul ((krx_bl_s_hasDerivAt (Real.log k)).comp k
    (Real.hasDerivAt_log hk.ne'))).const_mul 2
  refine (h1.add (hasDerivAt_id' k)).congr_deriv ?_
  have hsk := Real.sqrt_pos.mpr hk
  have hs := krx_bl_s_pos (Real.log k)
  have he : Real.exp (-(Real.log k / 2)) = (Real.sqrt k)⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hk]
    congr 2; ring
  simp only [krx_bl_Γ, he, Function.comp]
  rw [← krx_bl_s_sq]
  have hk2 : k = Real.sqrt k ^ 2 := (Real.sq_sqrt hk.le).symm
  have hkinv : k⁻¹ = (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ := by
    rw [← mul_inv, ← sq, Real.sq_sqrt hk.le]
  rw [hkinv]
  field_simp

/-- The standing assumptions on `f`: strictly concave on `[0, ∞)`, differentiable with `f' > 0`
(indeed `f' > 1`) on `(0, ∞)`, `f(0) = 0`. -/
theorem krx_bl_f_facts : StrictConcaveOn ℝ (Ici 0) krx_bl_f ∧
    (∀ k, 0 < k → DifferentiableAt ℝ krx_bl_f k) ∧ (∀ k, 0 < k → 1 < deriv krx_bl_f k) ∧
    krx_bl_f 0 = 0 := by
  have h0 : krx_bl_f 0 = 0 := by simp [krx_bl_f]
  refine ⟨?_, fun k hk => (krx_bl_f_hasDerivAt hk).differentiableAt, fun k hk => ?_, h0⟩
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) (fun k hk => ?_) ?_
    · have hk0 : (0 : ℝ) ≤ k := hk
      rcases hk0.eq_or_lt with h | h
      · subst h
        have hw : ContinuousWithinAt krx_bl_f (Ioi 0) 0 := by
          change Tendsto krx_bl_f (𝓝[>] 0) (𝓝 (krx_bl_f 0))
          rw [h0]
          have h1 : Tendsto (fun x : ℝ => Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
            have := (Real.continuous_sqrt.tendsto 0).mono_left
              (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            rwa [Real.sqrt_zero] at this
          have h2 := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).abs
          rw [abs_zero] at h2
          have h3 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          have h4 := ((h1.add h2).const_mul 2).add h3
          simp only [add_zero, mul_zero] at h4
          refine squeeze_zero' ?_ ?_ h4
          · filter_upwards [self_mem_nhdsWithin] with x hx
            have hx0 : 0 < x := hx
            have := krx_bl_s_pos (Real.log x)
            unfold krx_bl_f; positivity
          · filter_upwards [self_mem_nhdsWithin] with x hx
            have hx0 : 0 < x := hx
            have hsx := Real.sqrt_pos.mpr hx0
            have h5 := mul_le_mul_of_nonneg_left (krx_bl_s_le (Real.log x)) hsx.le
            have h6 : |Real.log x * x ^ (1 / 2 : ℝ)| = |Real.log x| * Real.sqrt x := by
              rw [abs_mul, ← Real.sqrt_eq_rpow, abs_of_pos hsx]
            rw [h6]
            unfold krx_bl_f
            nlinarith
        exact (continuousWithinAt_Ioi_iff_Ici).mp hw
      · exact (krx_bl_f_hasDerivAt h).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro x hx y hy hxy
      rw [(krx_bl_f_hasDerivAt hx).deriv, (krx_bl_f_hasDerivAt hy).deriv]
      have := krx_bl_Γ_strictAnti (Real.log_lt_log hx hxy)
      linarith
  · rw [(krx_bl_f_hasDerivAt hk).deriv]
    linarith [krx_bl_Γ_pos (Real.log k)]

/-- The scalar equation `τ̇ = 1/W(τ)`, `τ(0) = 0`, for `W` continuous and bounded below by `c > 0`:
a global solution, increasing to `∞`. -/
theorem krx_bl_scalar_ode {W : ℝ → ℝ} {c : ℝ} (hW : Continuous W) (hc : 0 < c)
    (hcW : ∀ s, c ≤ W s) : ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
      ∀ t, HasDerivAt τ (1 / W (τ t)) t := by
  set Θ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, W s with hΘ
  have hd : ∀ x, HasDerivAt Θ (W x) x := fun x => (hW.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hmono : StrictMono Θ := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]; exact hc.trans_le (hcW x)
  have hcont : Continuous Θ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hlin : Monotone fun x => Θ x - c * x := by
    have hd2 : ∀ x, HasDerivAt (fun x => Θ x - c * x) (W x - c * 1) x := fun x =>
      (hd x).sub ((hasDerivAt_id' x).const_mul c)
    refine monotone_of_deriv_nonneg (fun x => (hd2 x).differentiableAt) fun x => ?_
    rw [(hd2 x).deriv]
    linarith [hcW x]
  have h0 : Θ 0 = 0 := by simp [hΘ]
  have htop : Tendsto Θ atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop 0] with x hx
    have := hlin hx
    simp only [h0, mul_zero, sub_zero, id] at this ⊢
    linarith
  have hbot : Tendsto Θ atBot atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hc)
    filter_upwards [eventually_le_atBot 0] with x hx
    have := hlin hx
    simp only [h0, mul_zero, sub_zero, id] at this ⊢
    linarith
  have hsurj : Function.Surjective Θ := hcont.surjective htop hbot
  set I := hmono.orderIsoOfSurjective Θ hsurj with hI
  have hIv : ∀ x, I x = Θ x := fun x => rfl
  refine ⟨I.symm, ?_, I.symm.strictMono, I.symm.tendsto_atTop, fun t => ?_⟩
  · rw [OrderIso.symm_apply_eq, hIv, h0]
  · rw [one_div]
    refine HasDerivAt.of_local_left_inverse I.symm.continuous.continuousAt (hd _)
      (hc.trans_le (hcW _)).ne' (Eventually.of_forall fun y => ?_)
    rw [← hIv]; exact I.apply_symm_apply y

/-- The path `k = e^τ`, `z = e^{τ/2}√(1 + h(τ)²)` with `τ̇ = e^{−τ/2}√(1 + h(τ)²)` for `t ≥ 0`,
`τ(0) = 0`, `τ → ∞`. It satisfies `k̇ = f(k) − k − z` (`= z`), `ż = zΓ(τ)/2`, and
`k/z² = 1/(1 + h(τ)²)`. -/
theorem krx_bl_path : ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
    (∀ t, 0 ≤ t → HasDerivAt τ (Real.exp (-(τ t / 2)) * krx_bl_s (τ t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt (fun t => Real.exp (τ t)) (krx_bl_f (Real.exp (τ t)) -
      Real.exp (τ t) - Real.exp (τ t / 2) * krx_bl_s (τ t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt (fun t => Real.exp (τ t / 2) * krx_bl_s (τ t))
      (Real.exp (τ t / 2) * krx_bl_s (τ t) * (krx_bl_Γ (τ t) / 2)) t) := by
  set W : ℝ → ℝ := fun s => Real.exp (max s 0 / 2) / krx_bl_s (max s 0) with hWdef
  have hsc : Continuous krx_bl_s :=
    continuous_iff_continuousAt.mpr fun x => (krx_bl_s_hasDerivAt x).continuousAt
  have hWc : Continuous W := by
    have hm : Continuous fun s : ℝ => max s 0 := continuous_id.max continuous_const
    exact (Real.continuous_exp.comp (hm.div_const 2)).div (hsc.comp hm)
      fun s => (krx_bl_s_pos _).ne'
  have hWge : ∀ s, 1 / 2 ≤ W s := fun s => by
    simp only [hWdef]
    rw [le_div_iff₀ (krx_bl_s_pos _)]
    have h1 := krx_bl_s_le (max s 0)
    rw [abs_of_nonneg (le_max_right s 0)] at h1
    have h2 := Real.add_one_le_exp (max s 0 / 2)
    linarith
  obtain ⟨τ, h0, hmono, htop, hd⟩ := krx_bl_scalar_ode hWc (by norm_num) hWge
  have hτd : ∀ t, 0 ≤ t → HasDerivAt τ (Real.exp (-(τ t / 2)) * krx_bl_s (τ t)) t :=
    fun t ht => by
      have hτ0 : 0 ≤ τ t := h0 ▸ hmono.monotone ht
      refine (hd t).congr_deriv ?_
      simp only [hWdef, max_eq_left hτ0]
      rw [Real.exp_neg, one_div_div, div_eq_mul_inv, mul_comm]
  have hee : ∀ x : ℝ, Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := fun x => by
    rw [← Real.exp_add]; congr 1; ring
  have hei : ∀ x : ℝ, Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := fun x => Real.exp_neg _
  refine ⟨τ, h0, hmono, htop, hτd, fun t ht => ?_, fun t ht => ?_⟩
  · refine (hτd t ht).exp.congr_deriv ?_
    have hsq : Real.sqrt (Real.exp (τ t)) = Real.exp (τ t / 2) := by
      rw [hee (τ t)]; exact Real.sqrt_mul_self (Real.exp_pos _).le
    unfold krx_bl_f
    rw [Real.log_exp, hsq, hei, hee (τ t)]
    have := (Real.exp_pos (τ t / 2)).ne'
    field_simp
    ring
  · have h1 := ((hτd t ht).div_const 2).exp.mul
      ((krx_bl_s_hasDerivAt (τ t)).comp t (hτd t ht))
    refine h1.congr_deriv ?_
    have h2 := (Real.exp_pos (τ t / 2)).ne'
    have h3 := (krx_bl_s_pos (τ t)).ne'
    unfold krx_bl_Γ
    rw [hei, ← krx_bl_s_sq]
    simp only [Function.comp]
    field_simp

/-- `1/(1 + h²)` returns to `1`, and falls below every `η > 0`, at arbitrarily large `τ`. -/
theorem krx_bl_oscillates : (∃ᶠ τ in atTop, krx_bl_h τ = 0) ∧
    ∀ M : ℝ, ∃ᶠ τ in atTop, M < krx_bl_h τ ^ 2 := by
  have hinv : ∀ v : ℝ, 0 ≤ v → 1 + Real.sqrt (Real.exp v - 1) ^ 2 = Real.exp v := fun v hv => by
    rw [Real.sq_sqrt (by linarith [Real.one_le_exp hv])]; ring
  have hbig : ∀ T v : ℝ, 0 ≤ v → T ^ 2 ≤ v → T ≤ Real.sqrt (Real.exp v - 1) := fun T v hv hT => by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [Real.add_one_le_exp v]
  constructor
  · refine frequently_atTop.mpr fun T => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (T ^ 2)
    have hv : (0 : ℝ) ≤ n * Real.pi := by positivity
    have hvT : T ^ 2 ≤ n * Real.pi := by
      have := Real.pi_gt_three
      have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    refine ⟨Real.sqrt (Real.exp (n * Real.pi) - 1), hbig T _ hv hvT, ?_⟩
    unfold krx_bl_h
    rw [hinv _ hv, Real.log_exp, Real.sin_nat_mul_pi, mul_zero]
  · intro M
    refine frequently_atTop.mpr fun T => ?_
    set T' := max T (20 * (|M| + 1)) with hT'
    obtain ⟨n, hn⟩ := exists_nat_ge (T' ^ 2)
    have hv : (0 : ℝ) ≤ Real.pi / 2 + n * (2 * Real.pi) := by positivity
    have hvT : T' ^ 2 ≤ Real.pi / 2 + n * (2 * Real.pi) := by
      have := Real.pi_gt_three
      have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h1 := hbig T' _ hv hvT
    refine ⟨_, (le_max_left _ _).trans h1, ?_⟩
    unfold krx_bl_h
    rw [hinv _ hv, Real.log_exp, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
    have h2 : |M| + 1 ≤ Real.sqrt (Real.exp (Real.pi / 2 + n * (2 * Real.pi)) - 1) / 20 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith [(le_max_right T (20 * (|M| + 1))).trans h1]
    have h3 := le_abs_self M
    have h4 := abs_nonneg M
    nlinarith

/-- Far out, an interval on which `|h| ≤ M` has length at most `40M`: there `|h'| ≥ 1/20`. -/
theorem krx_bl_sojourn {M : ℝ} (hM : 0 < M) : ∃ T, 0 < T ∧ ∀ a b, T ≤ a → a ≤ b →
    (∀ τ, a ≤ τ → τ ≤ b → |krx_bl_h τ| ≤ M) → b - a ≤ 40 * M := by
  refine ⟨200 * M + 10, by positivity, fun a b ha hab hh => ?_⟩
  by_contra hcon
  push Not at hcon
  have hab' : a < b := by linarith
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope krx_bl_h krx_bl_h1 hab'
    (fun x _ => (krx_bl_h_hasDerivAt x).continuousAt.continuousWithinAt)
    fun x _ => krx_bl_h_hasDerivAt x
  have hcT : 200 * M + 10 ≤ c := ha.trans hc.1.le
  have hc0 : 0 < c := by linarith
  -- upper bound on `|h'(c)|`
  have hup : |krx_bl_h1 c| < 1 / 20 := by
    rw [hce, abs_div, abs_of_pos (sub_pos.mpr hab'), div_lt_iff₀ (sub_pos.mpr hab')]
    have h1 := hh a le_rfl hab
    have h2 := hh b hab le_rfl
    have h3 := abs_sub (krx_bl_h b) (krx_bl_h a)
    linarith
  -- lower bound on `|h'(c)|`
  have hsin : |Real.sin (Real.log (1 + c ^ 2))| ≤ 1 / 10 := by
    have h1 := hh c hc.1.le hc.2.le
    unfold krx_bl_h at h1
    rw [abs_mul, abs_of_pos (by positivity : 0 < c / 20)] at h1
    by_contra h2
    push Not at h2
    have h3 := mul_lt_mul_of_pos_left h2 (by positivity : 0 < c / 20)
    linarith
  have hratio : 19 / 10 ≤ 2 * c ^ 2 / (1 + c ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hcos : 9 / 10 ≤ |Real.cos (Real.log (1 + c ^ 2))| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs]
    have h1 := Real.sin_sq_add_cos_sq (Real.log (1 + c ^ 2))
    have h2 := abs_le.mp hsin
    nlinarith
  unfold krx_bl_h1 at hup
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at hup
  have h1 := abs_sub_abs_le_abs_add (2 * c ^ 2 / (1 + c ^ 2) * Real.cos (Real.log (1 + c ^ 2)))
    (Real.sin (Real.log (1 + c ^ 2)))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2 / (1 + c ^ 2)),
    add_comm _ (Real.sin (Real.log (1 + c ^ 2)))] at h1
  have h2 := mul_le_mul hratio hcos (by norm_num) (by positivity)
  linarith

end KRXBorderlineTechnology

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# An equilibrium that violates the transversality condition

Acemoglu, *Introduction to Modern Economic Growth*, §20.1, MS pp. 818–819. Household optimality
is catching-up optimality with a lim-inf no-Ponzi condition. When `ρ + εg = n + g` (no effective
discounting) and there is no steady state, it does not imply the transversality condition, even in
general equilibrium with (20.21).

* `krx_householdOptimal_of_reduced`: optimality in the one-good problem gives optimality in the
  three-good problem.
* `krx_equilibrium_of_detrended_household`: detrended solutions with an optimal household are
  equilibria (no transversality condition assumed).
* `krx_bl_household_optimal`: a plan whose discounted wealth oscillates between `0` and a positive
  level can be optimal.
* `krx_example5`, `krx_example5_equilibrium`: the economy and its equilibrium.
* `krx_maxPrinciple_general_false`: equilibrium does not imply `krx_MaxPrinciple` in general.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology MeasureTheory AKMM.ContinuousTime Acemoglu.NeoclassicalGrowth

section KRXBorderline

/-- **Converse of `krx_householdOptimal_reduce`.** With constant prices, if `(a, Z)` is optimal in
the one-good problem with reduced utility, the Stone–Geary bundle at `Z` is optimal in the
three-good problem. -/
theorem krx_householdOptimal_of_reduced {θ ρ n ηA ηM ηS γA γS pA pS a0 : ℝ} {r w a Z : ℝ → ℝ}
    (hθ : θ ≠ 1) (hA : 0 < ηA) (hM : 0 < ηM) (hS : 0 < ηS) (hpA : 0 < pA) (hpS : 0 < pS)
    (hopt : HouseholdOptimal ρ n (stoneGeary_reducedUtility θ ηA ηM ηS γA γS pA pS) r
      (fun t => w t - (pA * γA - pS * γS)) a0 a Z) :
    krx_HouseholdOptimal θ ρ n ηA ηM ηS γA γS r w (fun _ => pA) (fun _ => pS) a0 a
      (fun t => stoneGeary_demandA ηA ηM ηS γA pA (Z t))
      (fun t => stoneGeary_demandM ηA ηM ηS (Z t))
      (fun t => stoneGeary_demandS ηA ηM ηS γS pS (Z t)) := by
  have hs : 0 < ηA + ηM + ηS := by linarith
  set Δ := pA * γA - pS * γS with hΔ
  have h0 := hopt.1.init
  have hZ := hopt.1.cpos
  have hZc := hopt.1.ccont
  have ha := hopt.1.budget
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

/-- **Detrended solutions with an optimal household are equilibria**: `krx_equilibrium_of_detrended`
with household optimality of the Stone–Geary plan at `Z = zX` (assets `kX`) assumed in place of the
costate and transversality conditions. -/
theorem krx_equilibrium_of_detrended_household {E : krx_Economy} (hE : krx_Admissible E)
    {k c : ℝ → ℝ} (hk : ∀ t, 0 ≤ t → 0 < k t) (hfk : ∀ t, 0 ≤ t → 0 < E.f (k t))
    (hkd : ∀ t, 0 ≤ t → HasDerivAt k
      (E.BM * E.f (k t) - (E.n + E.g) * k t - c t - krx_Δ E / krx_X E t) t)
    (hc : ∀ t, 0 ≤ t → 0 < c t) (hK0 : E.K0 = k 0 * E.X0 * E.L0)
    (hserv : ∀ t, 0 ≤ t →
      E.γS < E.ηS * (c t * krx_X E t) / ((E.ηA + E.ηM + E.ηS) * krx_pS E))
    (hman : ∀ t, 0 ≤ t → (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * c t + krx_Δ E / krx_X E t <
      E.BM * E.f (k t))
    (hhh : krx_HouseholdOptimal E.θ E.ρ E.n E.ηA E.ηM E.ηS E.γA E.γS
      (krx_detrendedPath E k c).r (krx_detrendedPath E k c).w (fun _ => krx_pA E)
      (fun _ => krx_pS E) (E.K0 / E.L0) (fun t => k t * krx_X E t)
      (krx_detrendedPath E k c).cA (krx_detrendedPath E k c).cM (krx_detrendedPath E k c).cS) :
    krx_Equilibrium E (krx_detrendedPath E k c) ∧
      (∀ t, krx_Z E (krx_detrendedPath E k c) t = c t * krx_X E t) ∧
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
  -- the household
  have haeq : (fun t => P.K t / krx_L E t) = fun t => k t * krx_X E t := by
    funext t
    have := hL t
    simp only [hP, krx_detrendedPath]
    field_simp
  have hZeq : ∀ t, krx_Z E P t = Z t := fun t =>
    stoneGeary_demand_supernumerary hA hM hS hpA hpS
  refine ⟨⟨fun t _ => ?_, hLsum, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, hLA, hLM, hLS,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩, hZeq,
    fun t ht => ?_⟩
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
  · have := hX t
    have := hL t
    simp only [hP, krx_detrendedPath]
    field_simp

/-- Pointwise bound behind the borderline optimality proof: for `Z, Z' > 0` and `κ > 0`, the
first-order gain `(Z' − Z)/Z²` is at most `κ/Z` plus `(1 + κ)/κ` times the concavity loss
`(Z' − Z)²/(Z²Z')`. -/
theorem krx_bl_pointwise {Z Z' κ : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') (hκ : 0 < κ) :
    (Z' - Z) / Z ^ 2 ≤ κ * (1 / Z) + (1 + κ) / κ * ((Z' - Z) ^ 2 / (Z ^ 2 * Z')) := by
  have h : κ * (1 / Z) + (1 + κ) / κ * ((Z' - Z) ^ 2 / (Z ^ 2 * Z')) - (Z' - Z) / Z ^ 2 =
      (κ * κ * Z * Z' + (1 + κ) * (Z' - Z) ^ 2 - κ * (Z' - Z) * Z') / (κ * Z ^ 2 * Z') := by
    field_simp
  have h2 : 0 ≤ κ * κ * Z * Z' + (1 + κ) * (Z' - Z) ^ 2 - κ * (Z' - Z) * Z' := by
    have e : κ * κ * Z * Z' + (1 + κ) * (Z' - Z) ^ 2 - κ * (Z' - Z) * Z' =
        (Z' - Z) * (Z' - Z - κ * Z) + κ * κ * Z * Z' := by ring
    rcases le_or_gt (Z' - Z) (κ * Z) with h3 | h3
    · have h4 : κ * (Z' - Z) * Z' ≤ κ * (κ * Z) * Z' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hκ.le) hZ'.le
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + κ) (sq_nonneg (Z' - Z))]
    · have h4 : 0 < Z' - Z := (mul_pos hκ hZ).trans h3
      have h5 : κ * Z * (Z' - Z) ≤ (Z' - Z) * (Z' - Z) := mul_le_mul_of_nonneg_right h3.le h4.le
      have h6 : 0 ≤ κ * κ * Z * Z' := by positivity
      nlinarith
  have h3 : 0 ≤ κ * (1 / Z) + (1 + κ) / κ * ((Z' - Z) ^ 2 / (Z ^ 2 * Z')) - (Z' - Z) / Z ^ 2 := by
    rw [h]; exact div_nonneg h2 (by positivity)
  linarith

/-- **Optimality without the transversality condition.** One-good household with `ρ = n` and
utility `A(1 − 1/y) + B` (CRRA `2`), continuous interest rate, and a feasible plan `(a, Z)`
satisfying the Euler equation in the form `D(t) = Z(0)²/Z(t)²` (`D` the discount factor). Let
`q = a/Z²`, which is proportional to discounted wealth. Suppose `q ≤ C`; `q` is below every
`η > 0` at arbitrarily late dates; and on late intervals on which `q ≥ η`, a function `J` with
`J̇ ≥ 1/Z` increases by at most `P(η)`. Then the plan is catching-up optimal, whether or not
`q → 0`. (To gain at a date when discounted wealth is high, a rival plan must borrow against it
and repay before wealth is next low; each such round costs a fixed amount of utility by concavity,
so the total loss diverges.) -/
theorem krx_bl_household_optimal {ρ a0 A B C : ℝ} {v r w a Z J J' : ℝ → ℝ} (hA : 0 < A)
    (hv : ∀ y, 0 < y → v y = A * (1 - 1 / y) + B) (hr : Continuous r)
    (hf : HouseholdFeasible ρ r w a0 a Z)
    (hD : ∀ t, 0 ≤ t → household_discount ρ r t = Z 0 ^ 2 / Z t ^ 2)
    (hqC : ∀ t, 0 ≤ t → a t / Z t ^ 2 ≤ C)
    (hlow : ∀ η > 0, ∃ᶠ t in atTop, a t / Z t ^ 2 < η)
    (hJd : ∀ t, 0 ≤ t → HasDerivAt J (J' t) t) (hJ' : ∀ t, 0 ≤ t → 1 / Z t ≤ J' t)
    (hsoj : ∀ η > 0, ∃ T P, 0 < P ∧ ∀ s t, T ≤ s → s ≤ t →
      (∀ u, s ≤ u → u ≤ t → η ≤ a u / Z u ^ 2) → J t - J s ≤ P) :
    HouseholdOptimal ρ ρ v r w a0 a Z := by
  refine ⟨hf, fun a' Z' hf' ε hε => ?_⟩
  have hZ := hf.cpos
  have hZ' := hf'.cpos
  have hZ0 := hZ 0 le_rfl
  set D := household_discount ρ r with hDdef
  have hDd : ∀ t, HasDerivAt D (-(r t - ρ) * D t) t := fun t => by
    have h1 := (household_hasDerivAt_integral (hr.sub continuous_const) t (b := fun s => r s - ρ))
    refine h1.neg.exp.congr_deriv ?_
    change Real.exp (-∫ s in (0 : ℝ)..t, (r s - ρ)) * -(r t - ρ) =
      -(r t - ρ) * Real.exp (-∫ s in (0 : ℝ)..t, (r s - ρ))
    ring
  -- discounted extra spending
  set S : ℝ → ℝ := fun t => D t * (a t - a' t) / Z 0 ^ 2 with hS
  have hSd : ∀ t, 0 ≤ t → HasDerivAt S ((Z' t - Z t) / Z t ^ 2) t := fun t ht => by
    refine (((hDd t).mul ((hf.budget t ht).sub (hf'.budget t ht))).div_const
      (Z 0 ^ 2)).congr_deriv ?_
    have h1 := (hZ t ht).ne'
    simp only [Pi.sub_apply]
    rw [hD t ht]
    field_simp
    ring
  -- objective differences
  have hcv : ∀ {X : ℝ → ℝ}, (∀ t, 0 ≤ t → 0 < X t) → ContinuousOn X (Ici 0) →
      ContinuousOn (fun t => A * (1 - 1 / X t) + B) (Ici 0) := fun hX hXc =>
    (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.div hXc fun t ht => (hX t ht).ne'))).add continuousOn_const
  have hobj : ∀ {X : ℝ → ℝ}, (∀ t, 0 ≤ t → 0 < X t) → ∀ T, 0 ≤ T →
      household_objective ρ ρ v X T = ∫ t in (0 : ℝ)..T, (A * (1 - 1 / X t) + B) :=
    fun hX T hT => by
      unfold household_objective
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hT] at ht
      simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul]
      exact hv _ (hX t ht.1)
  set ℓ : ℝ → ℝ := fun t => (Z' t - Z t) ^ 2 / (Z t ^ 2 * Z' t) with hℓ
  set Λ : ℝ → ℝ := fun T => S T - (∫ t in (0 : ℝ)..T, (1 / Z t - 1 / Z' t)) with hΛ
  have hGc : ContinuousOn (fun t => 1 / Z t - 1 / Z' t) (Ici 0) :=
    (continuousOn_const.div hf.ccont fun t ht => (hZ t ht).ne').sub
      (continuousOn_const.div hf'.ccont fun t ht => (hZ' t ht).ne')
  have hScont : ContinuousOn S (Ici 0) := fun t ht =>
    (hSd t ht).continuousAt.continuousWithinAt
  have hΛd : ∀ t, 0 < t → HasDerivAt Λ (ℓ t) t := fun t ht => by
    have h1 : HasDerivAt (fun T => ∫ t in (0 : ℝ)..T, (1 / Z t - 1 / Z' t))
        (1 / Z t - 1 / Z' t) t := by
      refine intervalIntegral.integral_hasDerivAt_right
        ((hGc.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable) ?_
        (hGc.continuousAt (Ici_mem_nhds ht))
      exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
        (hGc.mono Ioi_subset_Ici_self) t ht
    refine ((hSd t ht.le).sub h1).congr_deriv ?_
    have h2 := (hZ t ht.le).ne'
    have h3 := (hZ' t ht.le).ne'
    simp only [hℓ]
    field_simp
  have hℓ0 : ∀ t, 0 ≤ t → 0 ≤ ℓ t := fun t ht =>
    div_nonneg (sq_nonneg _) (mul_pos (pow_pos (hZ t ht) 2) (hZ' t ht)).le
  have hΛcont : ContinuousOn Λ (Ici 0) := by
    refine hScont.sub fun T hT => ?_
    have hT0 : (0 : ℝ) ≤ T := hT
    have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (f := fun t => 1 / Z t - 1 / Z' t) (a := 0) (b₁ := 0) (b₂ := T + 1)
      ((hGc.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Ici_self)).intervalIntegrable)
      left_mem_uIcc
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ T + 1)] at h1
    refine (h1 T ⟨hT0, by linarith⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio (T + 1), isOpen_Iio, by simp, fun x hx => ⟨hx.2, le_of_lt hx.1⟩⟩
  have hΛmono : MonotoneOn Λ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hΛcont (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hΛd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hΛd t ht).deriv]
      exact hℓ0 t (le_of_lt ht)
  have hΛ0 : Λ 0 = 0 := by simp [hΛ, hS, hf.init, hf'.init]
  have hΛnonneg : ∀ t, 0 ≤ t → 0 ≤ Λ t := fun t ht =>
    hΛ0 ▸ hΛmono (mem_Ici.mpr le_rfl) ht ht
  have hdiff : ∀ T, 0 ≤ T → household_objective ρ ρ v Z' T - household_objective ρ ρ v Z T =
      A * (S T - Λ T) := fun T hT => by
    have hsub : uIcc 0 T ⊆ Ici 0 := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
    rw [hobj hZ' T hT, hobj hZ T hT, ← intervalIntegral.integral_sub
      ((hcv hZ' hf'.ccont).mono hsub).intervalIntegrable
      ((hcv hZ hf.ccont).mono hsub).intervalIntegrable]
    simp only [hΛ, sub_sub_cancel]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  -- no-Ponzi bound on extra spending
  have hSq : ∀ η > 0, ∀ᶠ t in atTop, S t ≤ a t / Z t ^ 2 + η := fun η hη => by
    filter_upwards [hf'.npg (η * Z 0 ^ 2) (by positivity), eventually_ge_atTop 0] with t h1 h2
    have h3 : S t = a t / Z t ^ 2 - D t * a' t / Z 0 ^ 2 := by
      have := (hZ t h2).ne'
      simp only [hS]
      rw [mul_sub, sub_div, hD t h2]
      field_simp
    have h4 : -η ≤ D t * a' t / Z 0 ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  by_contra hcon
  set ε1 := ε / A with hε1
  have hε1pos : 0 < ε1 := div_pos hε hA
  have hfreq : ∃ᶠ T in atTop, ε1 < S T - Λ T := by
    rw [not_eventually] at hcon
    refine (hcon.and_eventually (eventually_ge_atTop 0)).mono fun T hT => ?_
    have h1 := hdiff T hT.2
    have h2 := not_le.mp hT.1
    rw [hε1, div_lt_iff₀ hA]
    linarith
  -- the loss is bounded, hence Cauchy
  have hΛb : ∀ t, 0 ≤ t → Λ t ≤ C + 1 := fun t ht => by
    obtain ⟨T, h1, h2, h3⟩ := (hfreq.and_eventually
      ((hSq 1 one_pos).and (eventually_ge_atTop t))).exists
    have h4 := hΛmono ht (ht.trans h3 : 0 ≤ T) h3
    have h5 := hqC T (ht.trans h3)
    linarith
  have hcauchy : ∀ δ > 0, ∃ T1, 0 ≤ T1 ∧ ∀ s t, T1 ≤ s → s ≤ t → Λ t - Λ s ≤ δ :=
    fun δ hδ => by
      have hbdd : BddAbove (Λ '' Ici 0) := ⟨C + 1, by rintro _ ⟨t, ht, rfl⟩; exact hΛb t ht⟩
      have hne : (Λ '' Ici 0).Nonempty := ⟨_, 0, mem_Ici.mpr le_rfl, rfl⟩
      obtain ⟨_, ⟨T1, hT1, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne
        (sub_lt_self (sSup (Λ '' Ici 0)) hδ)
      refine ⟨T1, hT1, fun s t hs hst => ?_⟩
      have hs0 : (0 : ℝ) ≤ s := le_trans hT1 hs
      have h2 := le_csSup hbdd ⟨t, hs0.trans hst, rfl⟩
      have h3 := hΛmono hT1 hs0 hs
      linarith
  obtain ⟨T2, P, hP, hsojP⟩ := hsoj (ε1 / 4) (by positivity)
  set κ := ε1 / (8 * (P + 1)) with hκ
  have hκpos : 0 < κ := by positivity
  set M := (1 + κ) / κ with hM
  have hMpos : 0 < M := by positivity
  obtain ⟨T1, hT10, hT1⟩ := hcauchy (ε1 / (8 * M)) (by positivity)
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp (hSq (ε1 / 4) (by positivity))
  set T0 := max (max T1 T2) T3 with hT0
  obtain ⟨s0, hs01, hs02⟩ := (frequently_atTop.mp (hlow (ε1 / 4) (by positivity))) T0
  have hs0T1 : T1 ≤ s0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hs01
  have hs0T2 : T2 ≤ s0 := ((le_max_right _ _).trans (le_max_left _ _)).trans hs01
  have hs0T3 : T3 ≤ s0 := (le_max_right _ _).trans hs01
  have hs00 : 0 ≤ s0 := hT10.trans hs0T1
  obtain ⟨T, hTs, hTS⟩ := (frequently_atTop.mp hfreq) s0
  have hT0' := hs00.trans hTs
  have hST : ε1 < S T := by linarith [hΛnonneg T hT0']
  have hSs0 : S s0 < ε1 / 2 := by linarith [hT3 s0 hs0T3]
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := krx_traj_last_exit (k := fun t => -S t) (b := -(ε1 / 2)) hTs
    (hScont.neg.mono fun x hx => hs00.trans hx.1) (neg_le_neg hSs0.le)
    (neg_lt_neg (by linarith))
  have hs3' : S s = ε1 / 2 := neg_injective hs3
  have hs0' : 0 ≤ s := hs00.trans hs1
  have hSge : ∀ u, s ≤ u → u ≤ T → ε1 / 2 ≤ S u := fun u h1 h2 => by
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3, hs3']
    · exact (neg_lt_neg_iff.mp (hs4 u h3 h2)).le
  have hJb := hsojP s T (hs0T2.trans hs1) hs2.le fun u h1 h2 => by
    linarith [hSge u h1 h2, hT3 u (hs0T3.trans (hs1.trans h1))]
  have hΛb2 := hT1 s T (hs0T1.trans hs1) hs2.le
  -- integrate the pointwise bound
  have hcomp : S T - S s ≤ κ * (J T - J s) + M * (Λ T - Λ s) := by
    have hJcont : ContinuousOn J (Icc s T) := fun u hu =>
      (hJd u (hs0'.trans hu.1)).continuousAt.continuousWithinAt
    have hsubI : Icc s T ⊆ Ici 0 := fun u hu => hs0'.trans hu.1
    have hmono : MonotoneOn (fun t => κ * J t + M * Λ t - S t) (Icc s T) := by
      have hdd : ∀ u ∈ Ioo s T, HasDerivAt (fun t => κ * J t + M * Λ t - S t)
          (κ * J' u + M * ℓ u - (Z' u - Z u) / Z u ^ 2) u := fun u hu =>
        have hu0 : 0 < u := hs0'.trans_lt hu.1
        (((hJd u hu0.le).const_mul κ).add ((hΛd u hu0).const_mul M)).sub (hSd u hu0.le)
      refine monotoneOn_of_deriv_nonneg (convex_Icc s T)
        (((continuousOn_const.mul hJcont).add (continuousOn_const.mul (hΛcont.mono hsubI))).sub
          (hScont.mono hsubI)) (fun u hu => ?_) fun u hu => ?_
      · rw [interior_Icc] at hu
        exact (hdd u hu).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hu
        have hu0 : 0 ≤ u := hs0'.trans hu.1.le
        rw [(hdd u hu).deriv]
        have h1 := krx_bl_pointwise (hZ u hu0) (hZ' u hu0) hκpos
        have h2 := mul_le_mul_of_nonneg_left (hJ' u hu0) hκpos.le
        simp only [hM, hℓ]
        linarith
    have := hmono ⟨le_rfl, hs2.le⟩ ⟨hs2.le, le_rfl⟩ hs2.le
    simp only at this
    linarith
  have h1 : κ * (J T - J s) ≤ ε1 / 8 := by
    calc κ * (J T - J s) ≤ κ * (P + 1) := mul_le_mul_of_nonneg_left (by linarith) hκpos.le
      _ = ε1 / 8 := by rw [hκ]; field_simp
  have h2 : M * (Λ T - Λ s) ≤ ε1 / 8 := by
    calc M * (Λ T - Λ s) ≤ M * (ε1 / (8 * M)) := mul_le_mul_of_nonneg_left hΛb2 hMpos.le
      _ = ε1 / 8 := by field_simp
  linarith

/-- Example economy 5: `θ = 2`, `ρ = n = 1`, `g = 0`, `η^j = 1/3`, `γ^A = γ^S = 0`, `B^j = 1`,
`L(0) = X(0) = K(0) = 1`, `f = krx_bl_f`. Here `ρ + εg = n + g = 1 < f'(k)` for every `k`. -/
noncomputable def krx_example5 : krx_Economy where
  θ := 2
  ρ := 1
  n := 1
  g := 0
  ηA := 1 / 3
  ηM := 1 / 3
  ηS := 1 / 3
  γA := 0
  γS := 0
  BA := 1
  BM := 1
  BS := 1
  L0 := 1
  X0 := 1
  K0 := 1
  f := krx_bl_f

theorem krx_example5_admissible : krx_Admissible krx_example5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [krx_example5, stoneGeary_elasticity]

/-- **An equilibrium that violates the transversality condition.** Economy 5 satisfies all the
standing assumptions and (20.21), with `ρ + εg = n + g`. It has a competitive equilibrium in which
the household's transversality expression equals a positive constant at arbitrarily late dates (and
has lim inf `0`), so `krx_MaxPrinciple` fails. -/
theorem krx_example5_equilibrium :
    ∃ P, krx_Equilibrium krx_example5 P ∧ ¬ krx_MaxPrinciple krx_example5 P := by
  have hE := krx_example5_admissible
  obtain ⟨hconc, hdiff, hfp, hf0⟩ := krx_bl_f_facts
  obtain ⟨τ, h0, hmono, htop, hτd, hkd, hzd⟩ := krx_bl_path
  set k : ℝ → ℝ := fun t => Real.exp (τ t) with hk
  set z : ℝ → ℝ := fun t => Real.exp (τ t / 2) * krx_bl_s (τ t) with hz
  have hkpos : ∀ t, 0 < k t := fun t => Real.exp_pos _
  have hzpos : ∀ t, 0 < z t := fun t => mul_pos (Real.exp_pos _) (krx_bl_s_pos _)
  have hX : ∀ t, krx_X krx_example5 t = 1 := fun t => by simp [krx_X, krx_example5]
  have hΔ : krx_Δ krx_example5 = 0 := by simp [krx_Δ, krx_example5]
  have hε : krx_ε krx_example5 = 2 := by norm_num [krx_ε, krx_example5, stoneGeary_elasticity]
  have hz0 : z 0 = 1 := by simp [hz, h0, krx_bl_s, krx_bl_h]
  have hk0 : k 0 = 1 := by simp [hk, h0]
  have hzc : ContinuousOn z (Ici 0) := fun t ht =>
    (hzd t ht).continuousAt.continuousWithinAt
  have hkz : ∀ t, k t / z t ^ 2 = 1 / (1 + krx_bl_h (τ t) ^ 2) := fun t => by
    have h1 : z t ^ 2 = k t * (1 + krx_bl_h (τ t) ^ 2) := by
      simp only [hz, hk]
      rw [mul_pow, krx_bl_s_sq, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [h1]
    have := (hkpos t).ne'
    field_simp
  have hfk : ∀ t, 2 * z t + k t = krx_bl_f (k t) := fun t => by
    simp only [hz, hk]
    unfold krx_bl_f
    rw [Real.log_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 4; ring
  have hτc : ContinuousOn τ (Ici 0) := fun t ht => (hτd t ht).continuousAt.continuousWithinAt
  have hsurj : ∀ T, 0 ≤ T → ∀ x, τ T ≤ x → ∃ t, T ≤ t ∧ τ t = x := fun T hT x hx => by
    obtain ⟨T', h1, h2⟩ := ((htop.eventually_ge_atTop x).and (eventually_ge_atTop T)).exists
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h2 (hτc.mono fun u hu => hT.trans hu.1)
      ⟨hx, h1⟩
    exact ⟨t, ht.1, hte⟩
  have hderiv : ∀ t, deriv krx_bl_f (k t) = krx_bl_Γ (τ t) + 1 := fun t => by
    rw [(krx_bl_f_hasDerivAt (hkpos t)).deriv]
    simp only [hk, Real.log_exp]
  set P := krx_detrendedPath krx_example5 k z with hP
  have hrt : ∀ t, 0 ≤ t → P.r t = krx_bl_Γ (τ t) + 1 := fun t ht => by
    simp only [hP, krx_detrendedPath, max_eq_left ht]
    change (1 : ℝ) * deriv krx_bl_f (k t) = _
    rw [one_mul, hderiv]
  have hrc : Continuous P.r := by
    have hkc : ContinuousOn k (Ici 0) := fun t ht => (hkd t ht).continuousAt.continuousWithinAt
    have h1 : Continuous fun t : ℝ => k (max t 0) :=
      hkc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
    have h2 : Continuous fun t : ℝ => deriv krx_bl_f (k (max t 0)) :=
      (krx_deriv_continuousOn hconc hdiff).comp_continuous h1 fun t => hkpos _
    exact continuous_const.mul h2
  -- Euler: the discount factor is `1/z²`
  have hinv : ∀ t, 0 ≤ t → HasDerivAt (fun t => 1 / z t ^ 2)
      (-(P.r t - 1) * (1 / z t ^ 2)) t := fun t ht => by
    have h1 := ((hzd t ht).pow 2).inv (pow_pos (hzpos t) 2).ne'
    rw [hrt t ht]
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => one_div _)).congr_deriv ?_
    have := (hzpos t).ne'
    change -(((2 : ℕ) : ℝ) * z t ^ (2 - 1) * (z t * (krx_bl_Γ (τ t) / 2))) / (z t ^ 2) ^ 2 = _
    norm_num
    field_simp
  have hDz : ∀ t, 0 ≤ t → household_discount 1 P.r t = z 0 ^ 2 / z t ^ 2 := fun t ht => by
    have h1 := (household_costate_formula (n := 1) hrc hinv ht).2
    simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul, hz0] at h1
    rw [hz0]
    linarith
  -- the one-good household
  have hopt : HouseholdOptimal krx_example5.ρ krx_example5.n
      (stoneGeary_reducedUtility krx_example5.θ krx_example5.ηA krx_example5.ηM krx_example5.ηS
        krx_example5.γA krx_example5.γS (krx_pA krx_example5) (krx_pS krx_example5)) P.r
      (fun t => P.w t - (krx_pA krx_example5 * krx_example5.γA -
        krx_pS krx_example5 * krx_example5.γS)) 1 k z := by
    refine krx_bl_household_optimal (A := krx_scale krx_example5) (C := 1) (J := τ)
      (B := (stoneGeary_kappa krx_example5.ηA krx_example5.ηM krx_example5.ηS
        (krx_pA krx_example5) (krx_pS krx_example5) ^ (1 - krx_example5.θ) - 1) /
          (1 - krx_example5.θ))
      (stoneGeary_scale_pos hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE) (krx_pS_pos hE))
      (fun y hy => ?_) hrc ⟨hk0, fun t _ => hzpos t, hzc, fun t ht => ?_, fun η hη => ?_⟩ hDz
      (fun t _ => ?_) (fun η hη => ?_) hτd (fun t _ => ?_) fun η hη => ?_
    · rw [stoneGeary_reducedUtility_eq hE.θ_ne_one hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE)
        (krx_pS_pos hE) hy]
      have h1 : stoneGeary_elasticity krx_example5.θ krx_example5.ηA krx_example5.ηM
          krx_example5.ηS = 2 := hε
      rw [h1]
      congr 2
      unfold crraUtility
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      ring
    · refine (hkd t ht).congr_deriv ?_
      rw [hrt t ht]
      simp only [hP, krx_detrendedPath]
      change _ = (krx_bl_Γ (τ t) + 1 - 1) * k t + (1 * krx_X krx_example5 t *
        (krx_bl_f (k t) - k t * deriv krx_bl_f (k t)) - (krx_pA krx_example5 * 0 -
          krx_pS krx_example5 * 0)) - z t
      rw [hderiv, hX]
      simp only [hk, hz]
      ring
    · exact Eventually.of_forall fun T =>
        (neg_nonpos.mpr hη.le).trans (mul_pos (Real.exp_pos _) (hkpos T)).le
    · rw [hkz, div_le_one (by positivity)]
      nlinarith [sq_nonneg (krx_bl_h (τ t))]
    · refine frequently_atTop.mpr fun T => ?_
      obtain ⟨x, hx1, hx2⟩ := (frequently_atTop.mp (krx_bl_oscillates.2 (1 / η)))
        (τ (max T 0))
      obtain ⟨t, ht1, ht2⟩ := hsurj (max T 0) (le_max_right _ _) x hx1
      refine ⟨t, (le_max_left _ _).trans ht1, ?_⟩
      rw [hkz, ht2, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hη] at hx2
      linarith
    · have h1 : 1 ≤ krx_bl_s (τ t) ^ 2 := by
        rw [krx_bl_s_sq]; nlinarith [sq_nonneg (krx_bl_h (τ t))]
      have h2 := krx_bl_s_pos (τ t)
      have h3 := Real.exp_pos (τ t / 2)
      simp only [hz]
      rw [Real.exp_neg, div_le_iff₀ (mul_pos h3 h2)]
      have e : (Real.exp (τ t / 2))⁻¹ * krx_bl_s (τ t) * (Real.exp (τ t / 2) * krx_bl_s (τ t)) =
          krx_bl_s (τ t) ^ 2 := by field_simp
      rw [e]
      exact h1
    · have hMpos : 0 < 1 / η + 1 := by positivity
      obtain ⟨T, hT0, hT⟩ := krx_bl_sojourn hMpos
      obtain ⟨T', hT'⟩ := eventually_atTop.mp (htop.eventually_ge_atTop T)
      refine ⟨max T' 0, 40 * (1 / η + 1), by positivity, fun s t hs hst hq => ?_⟩
      have hs0 : 0 ≤ s := (le_max_right _ _).trans hs
      refine hT (τ s) (τ t) (hT' s ((le_max_left _ _).trans hs)) (hmono.monotone hst)
        fun x hx1 hx2 => ?_
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hst
        (hτc.mono fun u hu => hs0.trans hu.1) ⟨hx1, hx2⟩
      have h1 := hq u hu.1 hu.2
      rw [hkz, le_div_iff₀ (by positivity)] at h1
      have h2 : krx_bl_h (τ u) ^ 2 ≤ 1 / η := by
        rw [le_div_iff₀ hη]; nlinarith
      refine abs_le_of_sq_le_sq ?_ hMpos.le
      have h3 : 0 < 1 / η := by positivity
      nlinarith
  -- the equilibrium
  have ek : (fun t => k t * krx_X krx_example5 t) = k := by funext t; rw [hX, mul_one]
  have ez : ∀ t, z t * krx_X krx_example5 t = z t := fun t => by rw [hX, mul_one]
  have hhh := krx_householdOptimal_of_reduced hE.θ_ne_one hE.ηA_pos hE.ηM_pos hE.ηS_pos
    (krx_pA_pos hE) (krx_pS_pos hE) hopt
  obtain ⟨heq, hZ, hkeq⟩ := krx_equilibrium_of_detrended_household hE (k := k) (c := z)
    (fun t _ => hkpos t) (fun t _ => by
      change 0 < krx_bl_f (k t)
      rw [← hfk]; linarith [hzpos t, hkpos t])
    (fun t ht => (hkd t ht).congr_deriv (by
      rw [hΔ, zero_div, sub_zero]
      change krx_bl_f (k t) - k t - z t = 1 * krx_bl_f (k t) - (1 + 0) * k t - z t
      ring))
    (fun t _ => hzpos t) (by rw [hk0]; norm_num [krx_example5])
    (fun t _ => by
      rw [ez]
      have := hzpos t
      simp only [krx_example5, krx_pS]
      positivity)
    (fun t _ => by
      rw [hΔ, zero_div, add_zero]
      change (1 / 3 + 1 / 3) / (1 / 3 + 1 / 3 + 1 / 3) * z t < 1 * krx_bl_f (k t)
      rw [← hfk]
      linarith [hzpos t, hkpos t])
    (by
      rw [ek]
      have e1 : krx_example5.K0 / krx_example5.L0 = 1 := by norm_num [krx_example5]
      rw [e1]
      simp only [krx_detrendedPath, ez]
      exact hhh)
  refine ⟨P, heq, ?_⟩
  rintro ⟨μ, hμ, -, htvc⟩
  have hscale : 0 < krx_scale krx_example5 :=
    stoneGeary_scale_pos hE.ηA_pos hE.ηM_pos hE.ηS_pos (krx_pA_pos hE) (krx_pS_pos hE)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htvc.eventually_lt_const hscale)
  obtain ⟨x, hx1, hx2⟩ := (frequently_atTop.mp krx_bl_oscillates.1) (τ (max T 0))
  obtain ⟨t, ht1, ht2⟩ := hsurj (max T 0) (le_max_right _ _) x hx1
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht1
  have h1 := hT t ((le_max_left _ _).trans ht1)
  have hKL : P.K t / krx_L krx_example5 t = k t := by
    simp only [hP, krx_detrendedPath, hX, mul_one]
    exact mul_div_cancel_right₀ _ (krx_L_pos hE t).ne'
  have hq : k t / z t ^ 2 = 1 := by rw [hkz, ht2, hx2]; norm_num
  have hzz : z t ^ (-krx_ε krx_example5) = 1 / z t ^ 2 := by
    rw [hε, Real.rpow_neg (hzpos t).le, one_div]
    norm_num
  have hρn : Real.exp (-(krx_example5.ρ - krx_example5.n) * t) = 1 := by
    simp [krx_example5]
  rw [hμ t ht0, hZ t, ez, hKL, hzz, hρn] at h1
  have h2 : 1 * (krx_scale krx_example5 * (1 / z t ^ 2)) * k t =
      krx_scale krx_example5 * (k t / z t ^ 2) := by ring
  rw [h2, hq, mul_one] at h1
  exact lt_irrefl _ h1

/-- **`krx_MaxPrinciple` is not implied by equilibrium in general.** The standing assumptions, with
(20.21) and `g ≥ 0` but without a steady state and with `ρ + εg = n + g`, do not give the
transversality condition: the hypotheses `∃ k*` in `krx_maxPrinciple_holds` and
`ρ + εg ≠ n + g` in `krx_maxPrinciple_holds_of_discount_ne` cannot both be dropped. -/
theorem krx_maxPrinciple_general_false :
    ¬ ∀ (E : krx_Economy) (P : krx_Path), krx_Admissible E → StrictConcaveOn ℝ (Ici 0) E.f →
      (∀ k, 0 < k → DifferentiableAt ℝ E.f k) → (∀ k, 0 < k → 0 < deriv E.f k) → 0 ≤ E.f 0 →
      krx_Δ E = 0 → 0 ≤ E.g → krx_Equilibrium E P → krx_MaxPrinciple E P := by
  intro H
  obtain ⟨hconc, hdiff, hfp, hf0⟩ := krx_bl_f_facts
  obtain ⟨P, hP, hnot⟩ := krx_example5_equilibrium
  exact hnot (H krx_example5 P krx_example5_admissible hconc hdiff
    (fun k hk => one_pos.trans (hfp k hk)) hf0.ge (by simp [krx_Δ, krx_example5]) le_rfl hP)

end KRXBorderline

end Acemoglu.StructuralChange

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Kongsamut–Rebelo–Xie: the asymptotic growth path without (20.21) (Exercise 20.9)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 20.9, MS p. 845. With `g > 0`, every
equilibrium approaches the constant-growth ratios whether or not (20.21) holds: the subsistence
terms `γ^A, γ^S` vanish relative to technology `X(t)`.

* `krx_asymptotic_sectors`: limits of sectoral consumption per effective worker and of the
  sectoral employment shares, for any `f` with a steady state.
* `exercise_20_9`: the Cobb–Douglas case, with `k* = (αB^M/(ρ + εg))^{1/(1−α)}`.

These are statements about every equilibrium; existence of an equilibrium with `g > 0` when (20.21)
fails is not proved here.
-/

namespace Acemoglu.StructuralChange

open Set Filter Topology

section KRXAsymptotics

/-- Sectoral limits (`g > 0`, (20.21) not assumed; hypotheses of `krx_equilibrium_tendsto`). In
every equilibrium, with `z* = B^M f(k*) − (n + g)k*` and `s* = z*/(B^M f(k*))`:
`c^A/X → η^A z*/(Ση p^A)`, `c^S/X → η^S z*/(Ση p^S)`, and the employment shares
`L^A/L → (η^A/Ση)s*`, `L^S/L → (η^S/Ση)s*`, `L^M/L → 1 − ((η^A + η^S)/Ση)s*`. -/
theorem krx_asymptotic_sectors {E : krx_Economy} {P : krx_Path} (hE : krx_Admissible E)
    (hconc : StrictConcaveOn ℝ (Ici 0) E.f) (hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k)
    (hfpos : ∀ k, 0 < k → 0 < deriv E.f k) (hf0 : 0 ≤ E.f 0) (hg : 0 < E.g)
    {kstar : ℝ} (hk : 0 < kstar) (hks : E.BM * deriv E.f kstar = E.ρ + krx_ε E * E.g)
    (h : krx_Equilibrium E P) :
    Tendsto (fun t => P.cA t / krx_X E t) atTop
        (𝓝 (E.ηA * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pA E))) ∧
      Tendsto (fun t => P.cS t / krx_X E t) atTop
        (𝓝 (E.ηS * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pS E))) ∧
      Tendsto (fun t => P.LA t / krx_L E t) atTop
        (𝓝 (E.ηA / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) ∧
      Tendsto (fun t => P.LS t / krx_L E t) atTop
        (𝓝 (E.ηS / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) ∧
      Tendsto (fun t => P.LM t / krx_L E t) atTop
        (𝓝 (1 - (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) *
          (krx_zstar E kstar / (E.BM * E.f kstar)))) := by
  obtain ⟨hkl, hzl, -, -⟩ :=
    krx_equilibrium_tendsto hE hconc hdiff hfpos hf0 (Or.inl hg) hk hks h
  have hF := krx_equilibrium_facts hE hconc hdiff hfpos hf0 h
  have hs : 0 < E.ηA + E.ηM + E.ηS := by
    have := hE.ηA_pos; have := hE.ηM_pos; have := hE.ηS_pos; linarith
  have hpA := krx_pA_pos hE
  have hpS := krx_pS_pos hE
  have hBA := hE.BA_pos
  have hBM := hE.BM_pos
  have hBS := hE.BS_pos
  have hfp : ∀ x, 0 < x → 0 < E.f x := fun x hx => by
    have h1 := (krx_wage_strictMono hconc hdiff).2 x hx
    have h2 := mul_pos hx (hfpos x hx)
    linarith
  have hfs := hfp kstar hk
  have hinv : ∀ γ : ℝ, Tendsto (fun t => γ / krx_X E t) atTop (𝓝 0) := fun γ => by
    refine (krx_traj_forcing (a := γ / E.X0) (Or.inr hg)).congr fun t => ?_
    have := hE.X0_pos
    rw [krx_X, neg_mul, Real.exp_neg]
    field_simp
  have hfl : Tendsto (fun t => E.f (P.K t / (krx_X E t * krx_L E t))) atTop (𝓝 (E.f kstar)) :=
    (hdiff kstar hk).continuousAt.tendsto.comp hkl
  have hcA : Tendsto (fun t => P.cA t / krx_X E t) atTop
      (𝓝 (E.ηA * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pA E))) := by
    have h1 := (hinv E.γA).add (hzl.const_mul (E.ηA / ((E.ηA + E.ηM + E.ηS) * krx_pA E)))
    rw [zero_add, div_mul_eq_mul_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(hF t ht).2.2.2.2.2.2.2.1, stoneGeary_demandA]
    ring
  have hcS : Tendsto (fun t => P.cS t / krx_X E t) atTop
      (𝓝 (E.ηS * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pS E))) := by
    have h1 := (hzl.const_mul (E.ηS / ((E.ηA + E.ηM + E.ηS) * krx_pS E))).sub (hinv E.γS)
    rw [sub_zero, div_mul_eq_mul_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [(hF t ht).2.2.2.2.2.2.2.2.2, stoneGeary_demandS]
    ring
  have hLA : Tendsto (fun t => P.LA t / krx_L E t) atTop
      (𝓝 (E.ηA / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) := by
    have h1 := hcA.div (hfl.const_mul E.BA) (mul_pos hBA hfs).ne'
    have e : E.ηA * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pA E) / (E.BA * E.f kstar) =
        E.ηA / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)) := by
      rw [krx_pA]; field_simp
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h2 := h.agriculture t ht
    rw [(hF t ht).1] at h2
    have h3 := hfp _ (hF t ht).2.2.2.2.2.1
    have h4 := krx_X_pos hE t
    have h5 := krx_L_pos hE t
    simp only [Pi.div_apply]
    rw [div_div, div_eq_div_iff (by positivity) h5.ne', h2]
    ring
  have hLS : Tendsto (fun t => P.LS t / krx_L E t) atTop
      (𝓝 (E.ηS / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) := by
    have h1 := hcS.div (hfl.const_mul E.BS) (mul_pos hBS hfs).ne'
    have e : E.ηS * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pS E) / (E.BS * E.f kstar) =
        E.ηS / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)) := by
      rw [krx_pS]; field_simp
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h2 := h.services t ht
    rw [(hF t ht).2.2.1] at h2
    have h3 := hfp _ (hF t ht).2.2.2.2.2.1
    have h4 := krx_X_pos hE t
    have h5 := krx_L_pos hE t
    simp only [Pi.div_apply]
    rw [div_div, div_eq_div_iff (by positivity) h5.ne', h2]
    ring
  refine ⟨hcA, hcS, hLA, hLS, ?_⟩
  have h1 := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℝ))).sub (hLA.add hLS)
  have e : (1 : ℝ) - (E.ηA / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)) +
      E.ηS / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar))) =
      1 - (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)) := by
    ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h2 := h.labour t ht
  have h3 := (krx_L_pos hE t).ne'
  rw [← add_div, eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]
  linarith

/-- Acemoglu, Exercise 20.9, MS p. 845. Cobb–Douglas `f(k) = k^α`, `g > 0`, `ρ + εg > 0`; (20.21) is
**not** assumed. With `k* = (αB^M/(ρ + εg))^{1/(1−α)}` and `z* = B^M k*^α − (n + g)k*`, every
equilibrium satisfies the maximum principle, any two equilibria coincide, and as `t → ∞`:
`K/(XL) → k*`, `r → ρ + εg`, `c^M/X → (η^M/Ση)z*`, and sectoral consumption and employment shares
have the limits of `krx_asymptotic_sectors`. So the economy converges to the constant growth
ratios although (Prop 20.4) no constant growth path exists when (20.21) fails. -/
theorem exercise_20_9 {E : krx_Economy} (hE : krx_Admissible E) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hf : E.f = fun k => k ^ α) (hg : 0 < E.g)
    (hr : 0 < E.ρ + krx_ε E * E.g) :
    ∃ kstar, kstar = (α * E.BM / (E.ρ + krx_ε E * E.g)) ^ (1 / (1 - α)) ∧ 0 < kstar ∧
      (∀ P Q, krx_Equilibrium E P → krx_Equilibrium E Q → krx_SamePath P Q) ∧
      ∀ P, krx_Equilibrium E P → krx_MaxPrinciple E P ∧
        Tendsto (fun t => P.K t / (krx_X E t * krx_L E t)) atTop (𝓝 kstar) ∧
        Tendsto P.r atTop (𝓝 (E.ρ + krx_ε E * E.g)) ∧
        Tendsto (fun t => P.cM t / krx_X E t) atTop
          (𝓝 (E.ηM / (E.ηA + E.ηM + E.ηS) * krx_zstar E kstar)) ∧
        Tendsto (fun t => P.cA t / krx_X E t) atTop
          (𝓝 (E.ηA * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pA E))) ∧
        Tendsto (fun t => P.cS t / krx_X E t) atTop
          (𝓝 (E.ηS * krx_zstar E kstar / ((E.ηA + E.ηM + E.ηS) * krx_pS E))) ∧
        Tendsto (fun t => P.LA t / krx_L E t) atTop
          (𝓝 (E.ηA / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) ∧
        Tendsto (fun t => P.LS t / krx_L E t) atTop
          (𝓝 (E.ηS / (E.ηA + E.ηM + E.ηS) * (krx_zstar E kstar / (E.BM * E.f kstar)))) ∧
        Tendsto (fun t => P.LM t / krx_L E t) atTop
          (𝓝 (1 - (E.ηA + E.ηS) / (E.ηA + E.ηM + E.ηS) *
            (krx_zstar E kstar / (E.BM * E.f kstar)))) := by
  have hBM := hE.BM_pos
  have hd : ∀ k, 0 < k → HasDerivAt E.f (α * k ^ (α - 1)) k := fun k hk => by
    rw [hf]; exact Real.hasDerivAt_rpow_const (Or.inl hk.ne')
  have hconc : StrictConcaveOn ℝ (Ici 0) E.f := by
    rw [hf]; exact Real.strictConcaveOn_rpow hα0 hα1
  have hdiff : ∀ k, 0 < k → DifferentiableAt ℝ E.f k := fun k hk => (hd k hk).differentiableAt
  have hfpos : ∀ k, 0 < k → 0 < deriv E.f k := fun k hk => by
    rw [(hd k hk).deriv]; exact mul_pos hα0 (Real.rpow_pos_of_pos hk _)
  have hf0 : 0 ≤ E.f 0 := by rw [hf]; simp [Real.zero_rpow hα0.ne']
  set R := E.ρ + krx_ε E * E.g with hR
  have hq : 0 < α * E.BM / R := by positivity
  have hk : 0 < (α * E.BM / R) ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hq _
  have hks : E.BM * deriv E.f ((α * E.BM / R) ^ (1 / (1 - α))) = R := by
    rw [(hd _ hk).deriv, ← Real.rpow_mul hq.le]
    have h1 : 1 / (1 - α) * (α - 1) = -1 := by
      have : 1 - α ≠ 0 := by linarith
      field_simp
      ring
    rw [h1, Real.rpow_neg_one]
    field_simp
  refine ⟨_, rfl, hk, fun P Q hP hQ =>
    krx_equilibrium_unique hE hconc hdiff hfpos hf0 (Or.inl hg.le) hk hks hP hQ, fun P hP => ?_⟩
  obtain ⟨h1, -, h2, h3⟩ :=
    krx_equilibrium_tendsto hE hconc hdiff hfpos hf0 (Or.inl hg) hk hks hP
  exact ⟨krx_maxPrinciple_holds hE hconc hdiff hfpos hf0 (Or.inl hg.le) hk hks hP, h1, h2, h3,
    krx_asymptotic_sectors hE hconc hdiff hfpos hf0 hg hk hks hP⟩

end KRXAsymptotics

end Acemoglu.StructuralChange

set_option linter.style.longLine false
#print axioms Acemoglu.StructuralChange.stoneGeary_aggregator
#print axioms Acemoglu.StructuralChange.stoneGeary_supernumerary
#print axioms Acemoglu.StructuralChange.stoneGeary_demandA
#print axioms Acemoglu.StructuralChange.stoneGeary_demandM
#print axioms Acemoglu.StructuralChange.stoneGeary_demandS
#print axioms Acemoglu.StructuralChange.stoneGeary_kappa
#print axioms Acemoglu.StructuralChange.stoneGeary_demand_supernumerary
#print axioms Acemoglu.StructuralChange.stoneGeary_demand_expenditure
#print axioms Acemoglu.StructuralChange.stoneGeary_demand_pos
#print axioms Acemoglu.StructuralChange.equation_20_10
#print axioms Acemoglu.StructuralChange.equation_20_11
#print axioms Acemoglu.StructuralChange.stoneGeary_foc_unique
#print axioms Acemoglu.StructuralChange.stoneGeary_aggregator_eq_exp
#print axioms Acemoglu.StructuralChange.stoneGeary_aggregator_pos
#print axioms Acemoglu.StructuralChange.stoneGeary_log_sum_le
#print axioms Acemoglu.StructuralChange.stoneGeary_aggregator_demand_exp
#print axioms Acemoglu.StructuralChange.stoneGeary_aggregator_le
#print axioms Acemoglu.StructuralChange.stoneGeary_aggregator_lt
#print axioms Acemoglu.StructuralChange.stoneGeary_aggregator_demand
#print axioms Acemoglu.StructuralChange.stoneGeary_kappa_pos
#print axioms Acemoglu.StructuralChange.stoneGeary_shareA
#print axioms Acemoglu.StructuralChange.stoneGeary_shareS
#print axioms Acemoglu.StructuralChange.stoneGeary_shareM
#print axioms Acemoglu.StructuralChange.stoneGeary_shares
#print axioms Acemoglu.StructuralChange.exercise_20_1
#print axioms Acemoglu.StructuralChange.exercise_20_1_services
#print axioms Acemoglu.StructuralChange.exercise_20_1_manufacturing
#print axioms Acemoglu.StructuralChange.krx_marginal_products
#print axioms Acemoglu.StructuralChange.krx_wage_strictMono
#print axioms Acemoglu.StructuralChange.proposition_20_1
#print axioms Acemoglu.StructuralChange.exercise_20_2
#print axioms Acemoglu.StructuralChange.krx_output_value
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible.mk
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible.init
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible.cA_pos
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible.cM_pos
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible.cS_pos
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible.cA_cont
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible.cM_cont
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible.cS_cont
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible.budget
#print axioms Acemoglu.StructuralChange.krx_HouseholdFeasible.npg
#print axioms Acemoglu.StructuralChange.krx_objective
#print axioms Acemoglu.StructuralChange.krx_HouseholdOptimal
#print axioms Acemoglu.StructuralChange.stoneGeary_reducedUtility
#print axioms Acemoglu.StructuralChange.stoneGeary_elasticity
#print axioms Acemoglu.StructuralChange.stoneGeary_scale
#print axioms Acemoglu.StructuralChange.stoneGeary_scale_pos
#print axioms Acemoglu.StructuralChange.stoneGeary_reducedUtility_eq
#print axioms Acemoglu.StructuralChange.krx_crra_strictConcave
#print axioms Acemoglu.StructuralChange.krx_crra_strictMono
#print axioms Acemoglu.StructuralChange.stoneGeary_reducedUtility_hasDerivAt
#print axioms Acemoglu.StructuralChange.stoneGeary_reducedUtility_concave
#print axioms Acemoglu.StructuralChange.krx_integrand_continuousOn
#print axioms Acemoglu.StructuralChange.stoneGeary_demand_continuousOn
#print axioms Acemoglu.StructuralChange.krx_household_sufficiency
#print axioms Acemoglu.StructuralChange.proposition_20_2_intratemporal
#print axioms Acemoglu.StructuralChange.equation_20_18
#print axioms Acemoglu.StructuralChange.equation_20_18_iff_printed
#print axioms Acemoglu.StructuralChange.krx_Economy
#print axioms Acemoglu.StructuralChange.krx_Economy.mk
#print axioms Acemoglu.StructuralChange.krx_Economy.θ
#print axioms Acemoglu.StructuralChange.krx_Economy.ρ
#print axioms Acemoglu.StructuralChange.krx_Economy.n
#print axioms Acemoglu.StructuralChange.krx_Economy.g
#print axioms Acemoglu.StructuralChange.krx_Economy.ηA
#print axioms Acemoglu.StructuralChange.krx_Economy.ηM
#print axioms Acemoglu.StructuralChange.krx_Economy.ηS
#print axioms Acemoglu.StructuralChange.krx_Economy.γA
#print axioms Acemoglu.StructuralChange.krx_Economy.γS
#print axioms Acemoglu.StructuralChange.krx_Economy.BA
#print axioms Acemoglu.StructuralChange.krx_Economy.BM
#print axioms Acemoglu.StructuralChange.krx_Economy.BS
#print axioms Acemoglu.StructuralChange.krx_Economy.L0
#print axioms Acemoglu.StructuralChange.krx_Economy.X0
#print axioms Acemoglu.StructuralChange.krx_Economy.K0
#print axioms Acemoglu.StructuralChange.krx_Economy.f
#print axioms Acemoglu.StructuralChange.krx_Admissible
#print axioms Acemoglu.StructuralChange.krx_Admissible.mk
#print axioms Acemoglu.StructuralChange.krx_Admissible.ηA_pos
#print axioms Acemoglu.StructuralChange.krx_Admissible.ηM_pos
#print axioms Acemoglu.StructuralChange.krx_Admissible.ηS_pos
#print axioms Acemoglu.StructuralChange.krx_Admissible.γA_nonneg
#print axioms Acemoglu.StructuralChange.krx_Admissible.γS_nonneg
#print axioms Acemoglu.StructuralChange.krx_Admissible.BA_pos
#print axioms Acemoglu.StructuralChange.krx_Admissible.BM_pos
#print axioms Acemoglu.StructuralChange.krx_Admissible.BS_pos
#print axioms Acemoglu.StructuralChange.krx_Admissible.L0_pos
#print axioms Acemoglu.StructuralChange.krx_Admissible.X0_pos
#print axioms Acemoglu.StructuralChange.krx_Admissible.θ_ne_one
#print axioms Acemoglu.StructuralChange.krx_Admissible.ε_pos
#print axioms Acemoglu.StructuralChange.krx_X
#print axioms Acemoglu.StructuralChange.krx_L
#print axioms Acemoglu.StructuralChange.krx_pA
#print axioms Acemoglu.StructuralChange.krx_pS
#print axioms Acemoglu.StructuralChange.krx_Δ
#print axioms Acemoglu.StructuralChange.krx_ε
#print axioms Acemoglu.StructuralChange.krx_scale
#print axioms Acemoglu.StructuralChange.krx_Path
#print axioms Acemoglu.StructuralChange.krx_Path.mk
#print axioms Acemoglu.StructuralChange.krx_Path.K
#print axioms Acemoglu.StructuralChange.krx_Path.KA
#print axioms Acemoglu.StructuralChange.krx_Path.KM
#print axioms Acemoglu.StructuralChange.krx_Path.KS
#print axioms Acemoglu.StructuralChange.krx_Path.LA
#print axioms Acemoglu.StructuralChange.krx_Path.LM
#print axioms Acemoglu.StructuralChange.krx_Path.LS
#print axioms Acemoglu.StructuralChange.krx_Path.cA
#print axioms Acemoglu.StructuralChange.krx_Path.cM
#print axioms Acemoglu.StructuralChange.krx_Path.cS
#print axioms Acemoglu.StructuralChange.krx_Path.pA
#print axioms Acemoglu.StructuralChange.krx_Path.pS
#print axioms Acemoglu.StructuralChange.krx_Path.r
#print axioms Acemoglu.StructuralChange.krx_Path.w
#print axioms Acemoglu.StructuralChange.krx_Equilibrium
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.mk
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.capital
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.labour
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.KA_pos
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.KM_pos
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.KS_pos
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.LA_pos
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.LM_pos
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.LS_pos
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.rA
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.rM
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.rS
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.wA
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.wM
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.wS
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.init
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.manufacturing
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.agriculture
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.services
#print axioms Acemoglu.StructuralChange.krx_Equilibrium.household
#print axioms Acemoglu.StructuralChange.krx_Z
#print axioms Acemoglu.StructuralChange.krx_MaxPrinciple
#print axioms Acemoglu.StructuralChange.krx_X_pos
#print axioms Acemoglu.StructuralChange.krx_L_pos
#print axioms Acemoglu.StructuralChange.krx_X_hasDerivAt
#print axioms Acemoglu.StructuralChange.krx_L_hasDerivAt
#print axioms Acemoglu.StructuralChange.krx_pA_pos
#print axioms Acemoglu.StructuralChange.krx_pS_pos
#print axioms Acemoglu.StructuralChange.krx_Δ_eq_zero_iff
#print axioms Acemoglu.StructuralChange.krx_detrendedPath
#print axioms Acemoglu.StructuralChange.krx_equilibrium_of_detrended
#print axioms Acemoglu.StructuralChange.equation_20_14
#print axioms Acemoglu.StructuralChange.krx_c
#print axioms Acemoglu.StructuralChange.krx_CGP
#print axioms Acemoglu.StructuralChange.krx_BGP
#print axioms Acemoglu.StructuralChange.krx_zstar
#print axioms Acemoglu.StructuralChange.krx_exp_neg_tendsto
#print axioms Acemoglu.StructuralChange.krx_cgp_exists
#print axioms Acemoglu.StructuralChange.krx_three_exp
#print axioms Acemoglu.StructuralChange.krx_two_exp
#print axioms Acemoglu.StructuralChange.krx_equilibrium_facts
#print axioms Acemoglu.StructuralChange.krx_cgp_necessary
#print axioms Acemoglu.StructuralChange.krx_hasDerivAt_of_eqOn
#print axioms Acemoglu.StructuralChange.proposition_20_4
#print axioms Acemoglu.StructuralChange.exercise_20_5
#print axioms Acemoglu.StructuralChange.equation_20_22
#print axioms Acemoglu.StructuralChange.krx_cgp_employment
#print axioms Acemoglu.StructuralChange.krx_cgp_capital_share
#print axioms Acemoglu.StructuralChange.proposition_20_3
#print axioms Acemoglu.StructuralChange.exercise_20_4_1
#print axioms Acemoglu.StructuralChange.krx_sqrt_facts
#print axioms Acemoglu.StructuralChange.krx_sqrt_deriv_one
#print axioms Acemoglu.StructuralChange.krx_example1
#print axioms Acemoglu.StructuralChange.krx_example1_admissible
#print axioms Acemoglu.StructuralChange.krx_example1_cgp
#print axioms Acemoglu.StructuralChange.krx_employment_printed_false
#print axioms Acemoglu.StructuralChange.krx_example2
#print axioms Acemoglu.StructuralChange.krx_example2_admissible
#print axioms Acemoglu.StructuralChange.equation_20_18_printed_false
#print axioms Acemoglu.StructuralChange.proposition_20_2_tvc
#print axioms Acemoglu.StructuralChange.proposition_20_2_tvc_printed_false
#print axioms Acemoglu.StructuralChange.krx_example3
#print axioms Acemoglu.StructuralChange.krx_example3_admissible
#print axioms Acemoglu.StructuralChange.krx_example3_X
#print axioms Acemoglu.StructuralChange.krx_example3_equilibrium
#print axioms Acemoglu.StructuralChange.krx_example3_constant
#print axioms Acemoglu.StructuralChange.proposition_20_3_printed_false
#print axioms Acemoglu.StructuralChange.proposition_20_4_only_if_printed_false
#print axioms Acemoglu.StructuralChange.krx_example1'
#print axioms Acemoglu.StructuralChange.proposition_20_4_if_printed_false
#print axioms Acemoglu.StructuralChange.proposition_20_2
#print axioms Acemoglu.StructuralChange.exercise_20_3
#print axioms Acemoglu.StructuralChange.exercise_20_6
#print axioms Acemoglu.StructuralChange.exercise_20_4_2
#print axioms Acemoglu.StructuralChange.krx_example4
#print axioms Acemoglu.StructuralChange.exercise_20_6_instance
#print axioms Acemoglu.StructuralChange.krx_cobbDouglas_marginal
#print axioms Acemoglu.StructuralChange.exercise_20_7_1
#print axioms Acemoglu.StructuralChange.exercise_20_7_2
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.mk
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.labour
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.LA_pos
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.LM_pos
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.wM
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.wA
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.rent
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.agri
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.manuf
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.subsist
#print axioms Acemoglu.StructuralChange.krxLand_Equilibrium.foc
#print axioms Acemoglu.StructuralChange.krxLand_phi
#print axioms Acemoglu.StructuralChange.krxLand_kappa
#print axioms Acemoglu.StructuralChange.exercise_20_8_1
#print axioms Acemoglu.StructuralChange.exercise_20_8_1_exists
#print axioms Acemoglu.StructuralChange.krxLand_phi_strictMono
#print axioms Acemoglu.StructuralChange.exercise_20_8_1_unique
#print axioms Acemoglu.StructuralChange.exercise_20_8_2
#print axioms Acemoglu.StructuralChange.exercise_20_8_3
#print axioms Acemoglu.StructuralChange.exercise_20_10_1
#print axioms Acemoglu.StructuralChange.exercise_20_10_aggregate
#print axioms Acemoglu.StructuralChange.exercise_20_10_2_crs
#print axioms Acemoglu.StructuralChange.supplySide_partial_homogeneous
#print axioms Acemoglu.StructuralChange.supplySide_partial_homogeneous₂
#print axioms Acemoglu.StructuralChange.supplySide_relative_price
#print axioms Acemoglu.StructuralChange.supplySide_kdot_zero
#print axioms Acemoglu.StructuralChange.supplySide_sector
#print axioms Acemoglu.StructuralChange.supplySide_pair
#print axioms Acemoglu.StructuralChange.proposition_20_5
#print axioms Acemoglu.StructuralChange.supplySide_rybczynski
#print axioms Acemoglu.StructuralChange.proposition_20_6
#print axioms Acemoglu.StructuralChange.proposition_20_6_printed
#print axioms Acemoglu.StructuralChange.supplySide_rational_g
#print axioms Acemoglu.StructuralChange.supplySide_ex_deriv_div
#print axioms Acemoglu.StructuralChange.supplySide_ex_deriv_mul
#print axioms Acemoglu.StructuralChange.proposition_20_6_printed_false
#print axioms Acemoglu.StructuralChange.supplySide_harmonic_partial
#print axioms Acemoglu.StructuralChange.supplySide_example_prices
#print axioms Acemoglu.StructuralChange.exercise_20_11
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.mk
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.α₁
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.α₂
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.γ
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.ε
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Valid
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Valid.mk
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Valid.α₁_pos
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Valid.α₁_lt_α₂
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Valid.α₂_lt_one
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Valid.γ_pos
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Valid.γ_lt_one
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Valid.ε_pos
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.logistic
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.β
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.c
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.d
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.B
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.lam
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Y₁
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Y₂
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.cesOutput
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.StaticEqm
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.h
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.h'
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.ψ
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.ψ'
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.target
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.D
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.wageRental
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.Ω
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.sigmaK
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_example_valid
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_logistic_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_one_sub_logistic
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_logistic_lt_one
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_logistic_strictMono
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_logistic_odds
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_logistic_logit
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_hasDerivAt_log_logistic
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_hasDerivAt_log_one_sub_logistic
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_c_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_c_lt_one
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_d_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_B_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_lam_logistic
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_lam_gt
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_lam_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_lam_lt_one
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_D_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_hasDerivAt_h
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_hasDerivAt_ψ
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_ψ'_eq
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_ψ'_ge
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_ψ'_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_ψ_strictMono
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_ψ_surjective
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.psiIso
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.uStar
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.kappa
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_ψ_uStar
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_log_ratio
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_staticEqm_iff
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_static_exists_unique
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_kappa_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_kappa_lt_one
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_hasDerivAt_symm
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_hasDerivAt_log_kappa_lam
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_β_mul_ε
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_log_kappa_deriv
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_target_K
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_target_L
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_target_A₁
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_target_A₂
#print axioms Acemoglu.StructuralChange.equation_20_48
#print axioms Acemoglu.StructuralChange.equation_20_49
#print axioms Acemoglu.StructuralChange.proposition_20_7
#print axioms Acemoglu.StructuralChange.exercise_20_13
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_eq_of_log_eq
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_S_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_cesOutput_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_cesOutput_rpow
#print axioms Acemoglu.StructuralChange.equation_20_41
#print axioms Acemoglu.StructuralChange.equation_20_41_numeraire
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_mpl
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_mpk
#print axioms Acemoglu.StructuralChange.exercise_20_12
#print axioms Acemoglu.StructuralChange.equation_20_46_47
#print axioms Acemoglu.StructuralChange.equation_20_50
#print axioms Acemoglu.StructuralChange.equation_20_51
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_log_wageRental
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_wageRental_deriv
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_sigmaK_deriv
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_hasDerivAt_log_exp
#print axioms Acemoglu.StructuralChange.equation_20_52
#print axioms Acemoglu.StructuralChange.equation_20_53
#print axioms Acemoglu.StructuralChange.equation_20_53_printed_false
#print axioms Acemoglu.StructuralChange.equation_20_54
#print axioms Acemoglu.StructuralChange.equation_20_55
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_Ω_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_sigmaK_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_sigmaK_lt_one
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_Ω_identity
#print axioms Acemoglu.StructuralChange.equation_20_56
#print axioms Acemoglu.StructuralChange.equation_20_57
#print axioms Acemoglu.StructuralChange.equation_20_57_printed_false
#print axioms Acemoglu.StructuralChange.proposition_20_8
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_tendsto_atTop_of_deriv
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_tendsto_atBot_of_deriv
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_deriv_limit_eq_zero
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_deriv_limit_eq_zero_of_tendsto
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_hasDerivAt_log_path
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_growth_eq_of_ratio_bounded
#print axioms Acemoglu.StructuralChange.equation_20_60
#print axioms Acemoglu.StructuralChange.equation_20_61
#print axioms Acemoglu.StructuralChange.proposition_20_9
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.weight
#print axioms Acemoglu.StructuralChange.equation_20_62
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_weight_tendsto
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_weighted_tendsto_eq
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_weight_mem
#print axioms Acemoglu.StructuralChange.proposition_20_10
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_β_pos_iff
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_β_neg_iff
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_kappa_tendsto
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_lam_tendsto_one
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_lam_tendsto_zero
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_sigmaK_bounds
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_sigmaK_tendsto
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_sigmaK_tendsto_zero
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_dominant_rates
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieriAsymptotic
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieriAsymptotic.mk
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieriAsymptotic.h36₁
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieriAsymptotic.h36₂
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieriAsymptotic.h60
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieriAsymptotic.h61
#print axioms Acemoglu.StructuralChange.equation_20_64
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_64_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_64_ne_one
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_sector1_cgp
#print axioms Acemoglu.StructuralChange.equation_20_65
#print axioms Acemoglu.StructuralChange.equation_20_66
#print axioms Acemoglu.StructuralChange.equation_20_67
#print axioms Acemoglu.StructuralChange.equation_20_68
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_case_ii_instance
#print axioms Acemoglu.StructuralChange.equation_20_67_printed_false
#print axioms Acemoglu.StructuralChange.equation_20_70
#print axioms Acemoglu.StructuralChange.equation_20_70_printed_false
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_sector2_dominance_impossible
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_balanced_impossible
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_hasDerivAt_log_discount
#print axioms Acemoglu.StructuralChange.equation_20_69
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_tvc_rate_le
#print axioms Acemoglu.StructuralChange.equation_20_69_equality_fails
#print axioms Acemoglu.StructuralChange.equation_20_63
#print axioms Acemoglu.StructuralChange.equation_20_63_strict
#print axioms Acemoglu.StructuralChange.equation_20_63_insufficient
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_r_tendsto
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_r_star_printed_false
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_cd_growth
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_sum_growth
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_rate_eq_of_ratio_tendsto
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_kappa_tendsto'
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_lim_eq
#print axioms Acemoglu.StructuralChange.proposition_20_11
#print axioms Acemoglu.StructuralChange.exercise_20_14_1
#print axioms Acemoglu.StructuralChange.exercise_20_14_2
#print axioms Acemoglu.StructuralChange.exercise_20_15
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_sector2_growth_below_n
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.eta
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.phiDot
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.chiGrowth
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.chiDot
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.kappaDot
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.chiStar
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.phiStar
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_lam_one
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_eta_one
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_eta_one_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_gamma_eta
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_chiStar_pos
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_chiStar_rpow
#print axioms Acemoglu.StructuralChange.exercise_20_16_4
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_hasDerivAt_vanish
#print axioms Acemoglu.StructuralChange.exercise_20_16_5_partials
#print axioms Acemoglu.StructuralChange.exercise_20_16_5_eigen
#print axioms Acemoglu.StructuralChange.exercise_20_16_5
#print axioms Acemoglu.StructuralChange.exercise_20_16_1_kappa
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_exp_tendsto_zero
#print axioms Acemoglu.StructuralChange.exercise_20_16_5_linear
#print axioms Acemoglu.StructuralChange.stableManifoldLocal_lp
#print axioms Acemoglu.StructuralChange.stableManifoldLocal
#print axioms Acemoglu.StructuralChange.stableManifoldLocal_finrank
#print axioms Acemoglu.StructuralChange.stableManifoldLocal_disjoint
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.field
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.restPoint
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_field_restPoint
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_field_contDiffAt
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_jacobian
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_saddle3_hyperbolic
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_saddle3_stableEigenCount
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_saddle3_jump_not_mem
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_cutoff
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_extend
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_graph
#print axioms Acemoglu.StructuralChange.exercise_20_16_5_nonlinear
#print axioms Acemoglu.StructuralChange.exercise_20_16_5_nonlinear_hypotheses
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.interestRate
#print axioms Acemoglu.StructuralChange.AcemogluGuerrieri.outputCapital
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_phiDot_eq
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_chiGrowth_eq
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_interestRate_star
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_outputCapital_star
#print axioms Acemoglu.StructuralChange.acemogluGuerrieri_tendsto_atBot_of_deriv_pos
#print axioms Acemoglu.StructuralChange.proposition_20_11_local_existence
#print axioms Acemoglu.StructuralChange.MatsuyamaTechnology
#print axioms Acemoglu.StructuralChange.MatsuyamaTechnology.mk
#print axioms Acemoglu.StructuralChange.MatsuyamaTechnology.F_contDiff
#print axioms Acemoglu.StructuralChange.MatsuyamaTechnology.G_contDiff
#print axioms Acemoglu.StructuralChange.MatsuyamaTechnology.F_concave
#print axioms Acemoglu.StructuralChange.MatsuyamaTechnology.G_concave
#print axioms Acemoglu.StructuralChange.MatsuyamaTechnology.F_zero
#print axioms Acemoglu.StructuralChange.MatsuyamaTechnology.G_zero
#print axioms Acemoglu.StructuralChange.MatsuyamaTechnology.F_deriv_pos
#print axioms Acemoglu.StructuralChange.MatsuyamaTechnology.G_deriv_pos
#print axioms Acemoglu.StructuralChange.matsuyama_F_differentiable
#print axioms Acemoglu.StructuralChange.matsuyama_G_differentiable
#print axioms Acemoglu.StructuralChange.matsuyama_F_deriv_anti
#print axioms Acemoglu.StructuralChange.matsuyama_G_deriv_anti
#print axioms Acemoglu.StructuralChange.matsuyama_F_strictMono
#print axioms Acemoglu.StructuralChange.matsuyama_G_strictMono
#print axioms Acemoglu.StructuralChange.matsuyama_F_pos
#print axioms Acemoglu.StructuralChange.matsuyama_F_nonneg
#print axioms Acemoglu.StructuralChange.matsuyama_G_pos
#print axioms Acemoglu.StructuralChange.matsuyama_one_sub_mem
#print axioms Acemoglu.StructuralChange.matsuyama_example_hasDerivAt
#print axioms Acemoglu.StructuralChange.matsuyama_example_deriv
#print axioms Acemoglu.StructuralChange.matsuyama_example_technology
#print axioms Acemoglu.StructuralChange.MatsuyamaHouseholdChoice
#print axioms Acemoglu.StructuralChange.matsuyama_utility_exp
#print axioms Acemoglu.StructuralChange.matsuyama_log_le
#print axioms Acemoglu.StructuralChange.equation_20_77
#print axioms Acemoglu.StructuralChange.matsuyama_printed_indirect_utility
#print axioms Acemoglu.StructuralChange.matsuyama_printed_indirect_convex
#print axioms Acemoglu.StructuralChange.matsuyama_income_elasticities
#print axioms Acemoglu.StructuralChange.matsuyamaPhi
#print axioms Acemoglu.StructuralChange.matsuyama_phi_rewrite
#print axioms Acemoglu.StructuralChange.matsuyama_F_div_deriv_strictMono
#print axioms Acemoglu.StructuralChange.matsuyama_phi_strictAnti
#print axioms Acemoglu.StructuralChange.matsuyama_phi_zero
#print axioms Acemoglu.StructuralChange.matsuyama_phi_one_neg
#print axioms Acemoglu.StructuralChange.matsuyama_phi_continuousOn
#print axioms Acemoglu.StructuralChange.matsuyama_phi_eq_unique
#print axioms Acemoglu.StructuralChange.matsuyamaNstar
#print axioms Acemoglu.StructuralChange.matsuyama_ratio_bounds
#print axioms Acemoglu.StructuralChange.matsuyama_nstar_spec
#print axioms Acemoglu.StructuralChange.matsuyama_nstar_unique
#print axioms Acemoglu.StructuralChange.equation_20_79
#print axioms Acemoglu.StructuralChange.matsuyama_nstar_strictMono
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium.mk
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium.init
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium.learning
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium.interior
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium.price_pos
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium.wageA
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium.wageM
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium.household
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium.clearA
#print axioms Acemoglu.StructuralChange.MatsuyamaEquilibrium.clearM
#print axioms Acemoglu.StructuralChange.equation_20_75
#print axioms Acemoglu.StructuralChange.matsuyama_eqm_foc
#print axioms Acemoglu.StructuralChange.equation_20_78
#print axioms Acemoglu.StructuralChange.matsuyamaGrowth
#print axioms Acemoglu.StructuralChange.matsuyamaPrice0
#print axioms Acemoglu.StructuralChange.matsuyama_equilibrium_path
#print axioms Acemoglu.StructuralChange.matsuyama_equilibrium_exists
#print axioms Acemoglu.StructuralChange.proposition_20_12
#print axioms Acemoglu.StructuralChange.proposition_20_12_instance
#print axioms Acemoglu.StructuralChange.exercise_20_18_1
#print axioms Acemoglu.StructuralChange.exercise_20_18_2
#print axioms Acemoglu.StructuralChange.exercise_20_18_3
#print axioms Acemoglu.StructuralChange.matsuyama_agri_expenditure_printed_false
#print axioms Acemoglu.StructuralChange.matsuyamaR
#print axioms Acemoglu.StructuralChange.matsuyamaMRT
#print axioms Acemoglu.StructuralChange.matsuyama_R_pos
#print axioms Acemoglu.StructuralChange.matsuyama_R_strictMono
#print axioms Acemoglu.StructuralChange.exercise_20_20_1
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic.mk
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic.interior
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic.interiorF
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic.price_pos
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic.wage
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic.wageF
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic.household
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic.householdF
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic.clearA
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldStatic.clearM
#print axioms Acemoglu.StructuralChange.matsuyama_world_price
#print axioms Acemoglu.StructuralChange.exercise_20_20_2_equation
#print axioms Acemoglu.StructuralChange.matsuyama_world_clearing
#print axioms Acemoglu.StructuralChange.matsuyama_world_n_lt_nF
#print axioms Acemoglu.StructuralChange.matsuyama_world_opposite
#print axioms Acemoglu.StructuralChange.exercise_20_20_2
#print axioms Acemoglu.StructuralChange.exercise_20_20_2_of_le
#print axioms Acemoglu.StructuralChange.matsuyamaExampleF
#print axioms Acemoglu.StructuralChange.matsuyama_example_world_static
#print axioms Acemoglu.StructuralChange.exercise_20_20_2_printed_false
#print axioms Acemoglu.StructuralChange.matsuyama_barrier
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldPath
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldPath.mk
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldPath.init
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldPath.initF
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldPath.learning
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldPath.learningF
#print axioms Acemoglu.StructuralChange.MatsuyamaWorldPath.static
#print axioms Acemoglu.StructuralChange.exercise_20_20_3
#print axioms Acemoglu.StructuralChange.exercise_20_20_3_below_closed
#print axioms Acemoglu.StructuralChange.exercise_20_20_3_instance
#print axioms Acemoglu.StructuralChange.matsuyamaVarPsi
#print axioms Acemoglu.StructuralChange.matsuyama_variety_psi_strictAnti
#print axioms Acemoglu.StructuralChange.matsuyama_variety_threshold
#print axioms Acemoglu.StructuralChange.matsuyamaVarNhat
#print axioms Acemoglu.StructuralChange.matsuyama_variety_nhat_spec
#print axioms Acemoglu.StructuralChange.matsuyama_variety_g_eq
#print axioms Acemoglu.StructuralChange.matsuyama_variety_identity
#print axioms Acemoglu.StructuralChange.MatsuyamaVarietyEquilibrium
#print axioms Acemoglu.StructuralChange.MatsuyamaVarietyEquilibrium.mk
#print axioms Acemoglu.StructuralChange.MatsuyamaVarietyEquilibrium.interior
#print axioms Acemoglu.StructuralChange.MatsuyamaVarietyEquilibrium.manufacturing
#print axioms Acemoglu.StructuralChange.MatsuyamaVarietyEquilibrium.price_pos
#print axioms Acemoglu.StructuralChange.MatsuyamaVarietyEquilibrium.wage
#print axioms Acemoglu.StructuralChange.MatsuyamaVarietyEquilibrium.household
#print axioms Acemoglu.StructuralChange.MatsuyamaVarietyEquilibrium.clearA
#print axioms Acemoglu.StructuralChange.matsuyama_variety_marginal_product
#print axioms Acemoglu.StructuralChange.matsuyama_variety_psi_eq
#print axioms Acemoglu.StructuralChange.exercise_20_19
#print axioms Acemoglu.StructuralChange.matsuyama_variety_nhat_strictMono
#print axioms Acemoglu.StructuralChange.matsuyama_variety_growth_strictMono
#print axioms Acemoglu.StructuralChange.exercise_20_19_instance
#print axioms Acemoglu.StructuralChange.ServicesManufFOC
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.mk
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.A_pos
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.r_pos
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.w_pos
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.pS_pos
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.pM_pos
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.kS_pos
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.kM_pos
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.rS
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.wS
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.rM
#print axioms Acemoglu.StructuralChange.ServicesManufFOC.wM
#print axioms Acemoglu.StructuralChange.servicesManuf_rpow_split
#print axioms Acemoglu.StructuralChange.servicesManuf_k_eq
#print axioms Acemoglu.StructuralChange.servicesManuf_pA_eq
#print axioms Acemoglu.StructuralChange.servicesManufRelPrice
#print axioms Acemoglu.StructuralChange.servicesManufRelPriceConst
#print axioms Acemoglu.StructuralChange.servicesManuf_relative_price
#print axioms Acemoglu.StructuralChange.servicesManuf_relPrice_eq
#print axioms Acemoglu.StructuralChange.servicesManuf_relPriceConst_pos
#print axioms Acemoglu.StructuralChange.servicesManuf_relPrice_strictMono
#print axioms Acemoglu.StructuralChange.servicesManuf_sector_exists
#print axioms Acemoglu.StructuralChange.servicesManuf_foc_exists
#print axioms Acemoglu.StructuralChange.exercise_20_17_relative_price
#print axioms Acemoglu.StructuralChange.exercise_20_17_instance
#print axioms Acemoglu.StructuralChange.ServicesManufChoice
#print axioms Acemoglu.StructuralChange.servicesManuf_util_pow
#print axioms Acemoglu.StructuralChange.servicesManuf_demand
#print axioms Acemoglu.StructuralChange.servicesManuf_labour_share
#print axioms Acemoglu.StructuralChange.exercise_20_17_employment_ratio
#print axioms Acemoglu.StructuralChange.servicesManuf_employment_gammaS_zero
#print axioms Acemoglu.StructuralChange.exercise_20_17_employment
#print axioms Acemoglu.StructuralChange.exercise_20_17_consumption
#print axioms Acemoglu.StructuralChange.krx_nec_tent
#print axioms Acemoglu.StructuralChange.krx_nec_tent_continuous
#print axioms Acemoglu.StructuralChange.krx_nec_tent_nonneg
#print axioms Acemoglu.StructuralChange.krx_nec_tent_center
#print axioms Acemoglu.StructuralChange.krx_nec_tent_eq_zero
#print axioms Acemoglu.StructuralChange.krx_nec_tent_pos
#print axioms Acemoglu.StructuralChange.krx_nec_tent_integral_pos
#print axioms Acemoglu.StructuralChange.krx_nec_rext
#print axioms Acemoglu.StructuralChange.krx_nec_rext_continuous
#print axioms Acemoglu.StructuralChange.krx_nec_rext_eq
#print axioms Acemoglu.StructuralChange.krx_nec_discount_congr
#print axioms Acemoglu.StructuralChange.krx_nec_feasible_congr
#print axioms Acemoglu.StructuralChange.krx_nec_optimal_congr
#print axioms Acemoglu.StructuralChange.krx_nec_perturb
#print axioms Acemoglu.StructuralChange.krx_nec_integrand_continuousOn
#print axioms Acemoglu.StructuralChange.krx_nec_objective_split
#print axioms Acemoglu.StructuralChange.krx_nec_foc
#print axioms Acemoglu.StructuralChange.krx_nec_ratio_not_lt
#print axioms Acemoglu.StructuralChange.krx_nec_euler
#print axioms Acemoglu.StructuralChange.krx_nec_tvc_liminf
#print axioms Acemoglu.StructuralChange.krx_household_necessity
#print axioms Acemoglu.StructuralChange.krx_householdOptimal_reduce
#print axioms Acemoglu.StructuralChange.krx_deriv_continuousOn
#print axioms Acemoglu.StructuralChange.krx_r_continuousOn
#print axioms Acemoglu.StructuralChange.krx_equilibrium_necessity
#print axioms Acemoglu.StructuralChange.krx_maxPrinciple_of_equilibrium
#print axioms Acemoglu.StructuralChange.krx_maxPrinciple_iff_converges
#print axioms Acemoglu.StructuralChange.krx_maxPrinciple_of_cgp
#print axioms Acemoglu.StructuralChange.krx_cgp_necessary_unconditional
#print axioms Acemoglu.StructuralChange.proposition_20_4_unconditional
#print axioms Acemoglu.StructuralChange.exercise_20_5_unconditional
#print axioms Acemoglu.StructuralChange.equation_20_22_unconditional
#print axioms Acemoglu.StructuralChange.krx_cgp_employment_unconditional
#print axioms Acemoglu.StructuralChange.krx_cgp_capital_share_unconditional
#print axioms Acemoglu.StructuralChange.proposition_20_3_unconditional
#print axioms Acemoglu.StructuralChange.exercise_20_4_1_unconditional
#print axioms Acemoglu.StructuralChange.proposition_20_2_unconditional
#print axioms Acemoglu.StructuralChange.exercise_20_16_5_jump_unique
#print axioms Acemoglu.StructuralChange.krx_Trajectory
#print axioms Acemoglu.StructuralChange.krx_Trajectory.mk
#print axioms Acemoglu.StructuralChange.krx_Trajectory.ε_pos
#print axioms Acemoglu.StructuralChange.krx_Trajectory.g_nonneg
#print axioms Acemoglu.StructuralChange.krx_Trajectory.Fd
#print axioms Acemoglu.StructuralChange.krx_Trajectory.φ_pos
#print axioms Acemoglu.StructuralChange.krx_Trajectory.φ_anti
#print axioms Acemoglu.StructuralChange.krx_Trajectory.φ_cont
#print axioms Acemoglu.StructuralChange.krx_Trajectory.wage_pos
#print axioms Acemoglu.StructuralChange.krx_Trajectory.wage_mono
#print axioms Acemoglu.StructuralChange.krx_Trajectory.k_pos
#print axioms Acemoglu.StructuralChange.krx_Trajectory.z_pos
#print axioms Acemoglu.StructuralChange.krx_Trajectory.kd
#print axioms Acemoglu.StructuralChange.krx_Trajectory.zd
#print axioms Acemoglu.StructuralChange.krx_traj_last_exit
#print axioms Acemoglu.StructuralChange.krx_traj_deriv_nonpos
#print axioms Acemoglu.StructuralChange.krx_traj_trap
#print axioms Acemoglu.StructuralChange.krx_traj_growth_ge
#print axioms Acemoglu.StructuralChange.krx_traj_growth_le
#print axioms Acemoglu.StructuralChange.krx_traj_not_falling
#print axioms Acemoglu.StructuralChange.krx_traj_F_mono
#print axioms Acemoglu.StructuralChange.krx_traj_drift_le
#print axioms Acemoglu.StructuralChange.krx_traj_forcing
#print axioms Acemoglu.StructuralChange.krx_traj_alg_low
#print axioms Acemoglu.StructuralChange.krx_traj_alg_high
#print axioms Acemoglu.StructuralChange.krx_traj_not_stuck
#print axioms Acemoglu.StructuralChange.krx_traj_low
#print axioms Acemoglu.StructuralChange.krx_traj_high
#print axioms Acemoglu.StructuralChange.krx_traj_z_bounded
#print axioms Acemoglu.StructuralChange.krx_traj_stock_hasDerivAt
#print axioms Acemoglu.StructuralChange.krx_traj_tvc_of_below
#print axioms Acemoglu.StructuralChange.krx_traj_z_zero
#print axioms Acemoglu.StructuralChange.krx_traj_liminf_of_mono
#print axioms Acemoglu.StructuralChange.krx_traj_not_above
#print axioms Acemoglu.StructuralChange.krx_traj_tendsto
#print axioms Acemoglu.StructuralChange.krx_traj_antitone_tendsto
#print axioms Acemoglu.StructuralChange.krx_traj_tvc_const
#print axioms Acemoglu.StructuralChange.krx_traj_tvc
#print axioms Acemoglu.StructuralChange.krx_traj_golden_false
#print axioms Acemoglu.StructuralChange.krx_traj_z_tendsto
#print axioms Acemoglu.StructuralChange.krx_traj_tangent
#print axioms Acemoglu.StructuralChange.krx_traj_price_hasDerivAt
#print axioms Acemoglu.StructuralChange.krx_traj_unique
#print axioms Acemoglu.StructuralChange.krx_detrended_resource
#print axioms Acemoglu.StructuralChange.krx_trajectory_of_equilibrium
#print axioms Acemoglu.StructuralChange.krx_discounted_stock
#print axioms Acemoglu.StructuralChange.krx_forcing_form
#print axioms Acemoglu.StructuralChange.krx_no_equilibrium
#print axioms Acemoglu.StructuralChange.krx_maxPrinciple_holds
#print axioms Acemoglu.StructuralChange.krx_discounted_capital_tendsto
#print axioms Acemoglu.StructuralChange.krx_equilibrium_tendsto
#print axioms Acemoglu.StructuralChange.krx_SamePath
#print axioms Acemoglu.StructuralChange.krx_samePath_of_detrended
#print axioms Acemoglu.StructuralChange.krx_detrended_tvc
#print axioms Acemoglu.StructuralChange.krx_equilibrium_unique_of_maxPrinciple
#print axioms Acemoglu.StructuralChange.krx_equilibrium_unique
#print axioms Acemoglu.StructuralChange.krx_steady_exists
#print axioms Acemoglu.StructuralChange.krx_standing_of_cass
#print axioms Acemoglu.StructuralChange.exercise_20_6_unconditional
#print axioms Acemoglu.StructuralChange.krx_example3_unique
#print axioms Acemoglu.StructuralChange.krx_example4_unique
#print axioms Acemoglu.StructuralChange.krx_nss_antitone
#print axioms Acemoglu.StructuralChange.krx_nss_monotone
#print axioms Acemoglu.StructuralChange.krx_nss_limit
#print axioms Acemoglu.StructuralChange.krx_traj_tvc_of_signed
#print axioms Acemoglu.StructuralChange.krx_traj_tvc_of_price_decay
#print axioms Acemoglu.StructuralChange.krx_traj_tvc_of_growth
#print axioms Acemoglu.StructuralChange.krx_traj_tvc_of_decline
#print axioms Acemoglu.StructuralChange.krx_nss_investment_hasDerivAt
#print axioms Acemoglu.StructuralChange.krx_traj_tvc_above
#print axioms Acemoglu.StructuralChange.krx_traj_tvc_below
#print axioms Acemoglu.StructuralChange.krx_maxPrinciple_holds_of_discount_ne
#print axioms Acemoglu.StructuralChange.krx_equilibrium_unique_of_discount_ne
#print axioms Acemoglu.StructuralChange.krx_bl_h
#print axioms Acemoglu.StructuralChange.krx_bl_h1
#print axioms Acemoglu.StructuralChange.krx_bl_h2
#print axioms Acemoglu.StructuralChange.krx_bl_log_hasDerivAt
#print axioms Acemoglu.StructuralChange.krx_bl_h_hasDerivAt
#print axioms Acemoglu.StructuralChange.krx_bl_h1_hasDerivAt
#print axioms Acemoglu.StructuralChange.krx_bl_ratio_bounds
#print axioms Acemoglu.StructuralChange.krx_bl_h1_abs
#print axioms Acemoglu.StructuralChange.krx_bl_h2_abs
#print axioms Acemoglu.StructuralChange.krx_bl_h_abs
#print axioms Acemoglu.StructuralChange.krx_bl_s
#print axioms Acemoglu.StructuralChange.krx_bl_s_pos
#print axioms Acemoglu.StructuralChange.krx_bl_s_sq
#print axioms Acemoglu.StructuralChange.krx_bl_s_le
#print axioms Acemoglu.StructuralChange.krx_bl_s_hasDerivAt
#print axioms Acemoglu.StructuralChange.krx_bl_Γ
#print axioms Acemoglu.StructuralChange.krx_bl_Γ_pos
#print axioms Acemoglu.StructuralChange.krx_bl_Γ_strictAnti
#print axioms Acemoglu.StructuralChange.krx_bl_f
#print axioms Acemoglu.StructuralChange.krx_bl_f_hasDerivAt
#print axioms Acemoglu.StructuralChange.krx_bl_f_facts
#print axioms Acemoglu.StructuralChange.krx_bl_scalar_ode
#print axioms Acemoglu.StructuralChange.krx_bl_path
#print axioms Acemoglu.StructuralChange.krx_bl_oscillates
#print axioms Acemoglu.StructuralChange.krx_bl_sojourn
#print axioms Acemoglu.StructuralChange.krx_householdOptimal_of_reduced
#print axioms Acemoglu.StructuralChange.krx_equilibrium_of_detrended_household
#print axioms Acemoglu.StructuralChange.krx_bl_pointwise
#print axioms Acemoglu.StructuralChange.krx_bl_household_optimal
#print axioms Acemoglu.StructuralChange.krx_example5
#print axioms Acemoglu.StructuralChange.krx_example5_admissible
#print axioms Acemoglu.StructuralChange.krx_example5_equilibrium
#print axioms Acemoglu.StructuralChange.krx_maxPrinciple_general_false
#print axioms Acemoglu.StructuralChange.krx_asymptotic_sectors
#print axioms Acemoglu.StructuralChange.exercise_20_9
