/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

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
