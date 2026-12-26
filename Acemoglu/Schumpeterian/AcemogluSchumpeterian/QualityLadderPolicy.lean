/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.QualityLadderEquilibrium

/-! # The baseline quality-ladder model: a tax on R&D

Acemoglu, §14.1.5 (MS pp. 515–517). A tax `τ > −1` on R&D spending raises the cost of a unit of
research to `1 + τ`.

* Free entry becomes `ηλV/q = 1 + τ`, i.e. `V(q) = (1+τ)q/(λη)` (`qualityLadder_tax_free_entry`),
  strictly increasing in `τ`: incumbents gain from the tax (`qualityLadder_tax_value_mono`).
* With (14.17), the effective discount rate falls: `r*(τ) + z*(τ) = ληβL/(1+τ)`
  (`qualityLadder_tax_discount`), strictly decreasing in `τ`.
* The growth rate is `g*(τ) = ((1+τ)⁻¹ληβL − ρ)/(θ + (λ−1)⁻¹)` (`qualityLadder_tax_growth`,
  from AKMM `eq_13_66` with `η/(1+τ)` in place of `η`), strictly decreasing in `τ`
  (`qualityLadder_tax_growth_anti`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set

section QualityLadderPolicy

/-- Acemoglu, §14.1.5, MS p. 516: the growth rate under an R&D tax `τ`. -/
noncomputable def qualityLadder_g_tax (β lam η L ρ θ τ : ℝ) : ℝ :=
  ((1 + τ)⁻¹ * (lam * η * β * L) - ρ) / (θ + 1 / (lam - 1))

/-- Acemoglu, §14.1.5, MS p. 516: **free entry with an R&D tax**. Research spending `Z ≥ 0`
costs `(1+τ)Z`; the objective `(ηZ/q)λV − (1+τ)Z` has a positive optimum iff `ηλV/q = 1 + τ`,
and then `V = (1+τ)q/(λη)`. -/
theorem qualityLadder_tax_free_entry {η lam V q Z τ : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (hq : 0 < q) (hZ : 0 < Z) :
    ((∀ Z', 0 ≤ Z' → η * Z' / q * lam * V - (1 + τ) * Z' ≤ η * Z / q * lam * V - (1 + τ) * Z) ↔
      η / q * lam * V = 1 + τ) ∧
    (η / q * lam * V = 1 + τ → V = (1 + τ) * q / (lam * η)) := by
  have key : ∀ Z', η * Z' / q * lam * V - (1 + τ) * Z' = Z' * (η / q * lam * V - (1 + τ)) :=
    fun Z' => by ring
  refine ⟨?_, fun h => ?_⟩
  · simp only [key]
    constructor
    · intro h
      have h0 := h 0 le_rfl
      have h2 := h (2 * Z) (by linarith)
      rw [zero_mul] at h0
      nlinarith
    · intro h Z' _
      rw [h]; simp
  · field_simp
    field_simp at h
    linarith

/-- Acemoglu, §14.1.5, MS p. 516: **the tax raises the value of incumbents**: for `q > 0`,
`V(q) = (1+τ)q/(λη)` is strictly increasing in `τ`. -/
theorem qualityLadder_tax_value_mono {η lam q : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hq : 0 < q) :
    StrictMono (fun τ : ℝ => (1 + τ) * q / (lam * η)) := by
  intro a b hab
  have : 0 < lam * η := mul_pos hlam hη
  apply div_lt_div_of_pos_right _ this
  nlinarith

/-- Acemoglu, §14.1.5, MS p. 516: **the effective discount rate falls**. If `V(q) = βqL/(r + z)`
(14.17) and `V(q) = (1+τ)q/(λη)`, then `r + z = ληβL/(1+τ)`, which is strictly decreasing in
`τ > −1`. -/
theorem qualityLadder_tax_discount {β L η lam q τ rs zs : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (hq : 0 < q) (hτ : -1 < τ) (hrz : 0 < rs + zs)
    (h : β * q * L / (rs + zs) = (1 + τ) * q / (lam * η)) (hK : 0 < lam * η * β * L) :
    rs + zs = lam * η * β * L / (1 + τ) ∧
      StrictAntiOn (fun τ' : ℝ => lam * η * β * L / (1 + τ')) (Ioi (-1)) := by
  have h1τ : 0 < 1 + τ := by linarith
  refine ⟨?_, fun a ha b hb hab => ?_⟩
  · rw [eq_div_iff h1τ.ne']
    field_simp at h
    linarith
  · simp only [mem_Ioi] at ha hb
    exact div_lt_div_of_pos_left hK (by linarith) (by linarith)

/-- Acemoglu, §14.1.5, MS p. 516: **the growth rate under an R&D tax**. If
`r + z = ληβL/(1+τ)`, `r = θg + ρ` and `g = (λ−1)z` (`λ > 1`, `θ > 0`, `τ > −1`), then
`g = ((1+τ)⁻¹ληβL − ρ)/(θ + (λ−1)⁻¹)` (AKMM `eq_13_66` with R&D productivity `η/(1+τ)`). -/
theorem qualityLadder_tax_growth {β lam η L ρ θ τ rs zs gs : ℝ} (hlam : 1 < lam) (hθ : 0 < θ)
    (hτ : -1 < τ) (h18 : rs + zs = lam * η * β * L / (1 + τ)) (h19 : rs = θ * gs + ρ)
    (h20 : gs = (lam - 1) * zs) : gs = qualityLadder_g_tax β lam η L ρ θ τ := by
  have h1τ : 0 < 1 + τ := by linarith
  have h18' : rs + zs = lam * (η / (1 + τ)) * (β * L) := by rw [h18]; field_simp
  have h := (AKMM.Growth.eq_13_66 hlam hθ h18' h19 h20).1
  rw [h]
  unfold qualityLadder_g_tax
  congr 1
  field_simp

/-- Acemoglu, §14.1.5, MS p. 516: **the growth rate is strictly decreasing in the tax**: with
`ληβL > 0`, `λ > 1`, `θ > 0`, `τ ↦ g*(τ)` is strictly decreasing on `(−1, ∞)`. -/
theorem qualityLadder_tax_growth_anti {β lam η L ρ θ : ℝ} (hlam : 1 < lam) (hθ : 0 < θ)
    (hK : 0 < lam * η * β * L) :
    StrictAntiOn (fun τ => qualityLadder_g_tax β lam η L ρ θ τ) (Ioi (-1)) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have hl : 0 < lam - 1 := by linarith
  have hd : 0 < θ + 1 / (lam - 1) := by positivity
  unfold qualityLadder_g_tax
  apply div_lt_div_of_pos_right _ hd
  have : (1 + b)⁻¹ < (1 + a)⁻¹ := inv_strictAntiOn (by simp only [mem_Ioi]; linarith)
    (by simp only [mem_Ioi]; linarith) (by linarith)
  nlinarith

/-- With no tax, `g*(0)` is the laissez-faire rate (14.21). -/
theorem qualityLadder_g_tax_zero (β lam η L ρ θ : ℝ) :
    qualityLadder_g_tax β lam η L ρ θ 0 = qualityLadder_g β lam η L ρ θ := by
  unfold qualityLadder_g_tax qualityLadder_g
  simp

end QualityLadderPolicy

end Acemoglu.Schumpeterian
