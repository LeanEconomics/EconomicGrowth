/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalInstitutions.PersistenceEquilibrium

/-!
# Comparative statics of the persistence model: Proposition 23.13 (Acemoglu, pp. 1080–1082)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.5.1, MS pp. 1080–1082, and
Exercises 23.19–23.20 (MS p. 1094).

With `φ^E_N = φ^E_D = φ` the equilibrium index `x* = φMθ*_N` solves (23.61)
`φ f[x*](ΔR + βη/(φM)) = 1` on the decreasing branch of `f`, and `θ*_D = (x* + η)/(φM)` (23.62),
`p* = F[x*]` (`equation_23_61`, `equation_23_62`, from `proposition_23_10`).

* The decreasing-branch solution of `c f(x) = 1` is strictly increasing in `c`
  (`institutionsPersist_branch_lt`); with `c = φΔR + βη/M` this gives all of Proposition 23.13:
  `proposition_23_13_deltaR`, `proposition_23_13_beta`, `proposition_23_13_eta`,
  `proposition_23_13_M` (direct effect, `ΔR` fixed), `proposition_23_13_phi` (for `p*`).
  Exercise 23.19: `exercise_23_19` (the four monotonicity claims for `p*` at once, via `c`).
* The text's corollaries `∂p*/∂λ < 0`, `∂p*/∂δ < 0` with `ΔR` of (23.38)
  (`institutionsPersist_p_anti_lambda`, `institutionsPersist_p_anti_delta`), and the total
  effect of `M` including `ΔR = (1 − λ)(1 − δ)AL/M` (`institutionsPersist_p_anti_M_total`).
* Exercise 23.20 (partial): with `φ^E_N > φ^E_D`, the elite's investments and both
  probabilities are strictly increasing in the equilibrium continuation benefit
  `B = ΔR + βΔV^E` (`exercise_23_20_partial`); how `B` itself moves with `ΔR`, `β`, `M` is a
  fixed-point question not formalised.
-/

namespace Acemoglu.PoliticalInstitutions

open Set

section Branch

/-- On the decreasing branch of `f`, the solution of `c f(x) = 1` is strictly increasing in
`c > 0`. -/
theorem institutionsPersist_branch_lt {f : ℝ → ℝ} {ωs x₁ x₂ c₁ c₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (h₁ : ωs ≤ x₁) (h₂ : ωs ≤ x₂) (hc₁ : 0 < c₁)
    (hc : c₁ < c₂) (hf₁ : c₁ * f x₁ = 1) (hf₂ : c₂ * f x₂ = 1) : x₁ < x₂ := by
  by_contra hle
  have hle := not_lt.1 hle
  have hf : f x₁ ≤ f x₂ := hanti.antitoneOn (mem_Ici.2 h₂) (mem_Ici.2 h₁) hle
  have hfpos : 0 < f x₂ := by
    by_contra hneg
    have : c₂ * f x₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hneg)
    linarith
  have : c₁ * f x₁ < c₂ * f x₂ := by
    calc c₁ * f x₁ ≤ c₁ * f x₂ := mul_le_mul_of_nonneg_left hf hc₁.le
      _ < c₂ * f x₂ := mul_lt_mul_of_pos_right hc hfpos
  linarith

/-- The equilibrium index of Proposition 23.10: `x` lies on the decreasing branch and solves
(23.61), `φ f[x](ΔR + βη/(φM)) = 1`. -/
def institutionsPersist_IsEqmIndex (f : ℝ → ℝ) (ωs ΔR β η φ M x : ℝ) : Prop :=
  ωs ≤ x ∧ φ * f x * (ΔR + β * (η / (φ * M))) = 1

/-- Acemoglu, (23.61), MS p. 1081: in the symmetric MPE of Proposition 23.10,
`x* = φMθ*_N` is an equilibrium index. -/
theorem equation_23_61 (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    institutionsPersist_IsEqmIndex E.f ωs (E.Re - E.Rc) E.β E.η E.φEN E.M
      (E.φEN * E.M * θEN) := by
  have hφD : 0 < E.φED := hφ ▸ hφN
  obtain ⟨-, -, -, -, hdv⟩ :=
    proposition_23_10 E h hshape hφ hωη hη hM hφN hβ hR hΔV hcondN hcondD
  obtain ⟨-, -, hfoc, -, hbr, -⟩ :=
    institutionsPersist_mpe_foc E h hshape hωη hη hM hφN hφD hβ hR hΔV hcondN hcondD
  rw [hdv] at hfoc
  exact ⟨hbr, hfoc⟩

/-- Acemoglu, (23.62), MS p. 1081: `φMθ*_D − η` is the same equilibrium index. -/
theorem equation_23_62 (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    institutionsPersist_IsEqmIndex E.f ωs (E.Re - E.Rc) E.β E.η E.φEN E.M
      (E.φEN * E.M * θED - E.η) := by
  have hφD : 0 < E.φED := hφ ▸ hφN
  obtain ⟨-, -, -, -, hdv⟩ :=
    proposition_23_10 E h hshape hφ hωη hη hM hφN hβ hR hΔV hcondN hcondD
  obtain ⟨-, -, -, hfoc, -, hbr⟩ :=
    institutionsPersist_mpe_foc E h hshape hωη hη hM hφN hφD hβ hR hΔV hcondN hcondD
  rw [hdv, ← hφ] at hfoc
  rw [← hφ] at hbr
  exact ⟨hbr, hfoc⟩

/-- The equilibrium index is strictly increasing in `c = φΔR + βη/M`. -/
theorem institutionsPersist_index_lt {f : ℝ → ℝ} {ωs ΔR₁ β₁ η₁ φ₁ M₁ ΔR₂ β₂ η₂ φ₂ M₂ x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs))
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR₁ β₁ η₁ φ₁ M₁ x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR₂ β₂ η₂ φ₂ M₂ x₂)
    (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hpos : 0 < φ₁ * ΔR₁ + β₁ * η₁ / M₁)
    (hc : φ₁ * ΔR₁ + β₁ * η₁ / M₁ < φ₂ * ΔR₂ + β₂ * η₂ / M₂) : x₁ < x₂ := by
  obtain ⟨hb₁, hf₁⟩ := h₁
  obtain ⟨hb₂, hf₂⟩ := h₂
  have e₁ : φ₁ * f x₁ * (ΔR₁ + β₁ * (η₁ / (φ₁ * M₁))) = (φ₁ * ΔR₁ + β₁ * η₁ / M₁) * f x₁ := by
    field_simp
  have e₂ : φ₂ * f x₂ * (ΔR₂ + β₂ * (η₂ / (φ₂ * M₂))) = (φ₂ * ΔR₂ + β₂ * η₂ / M₂) * f x₂ := by
    field_simp
  rw [e₁] at hf₁
  rw [e₂] at hf₂
  exact institutionsPersist_branch_lt hanti hb₁ hb₂ hpos hc hf₁ hf₂

end Branch

section Proposition13

/-- Acemoglu, Proposition 23.13 (`ΔR`), MS p. 1081: `θ*_N`, `θ*_D` and `p*` are strictly
increasing in `ΔR` (equilibrium indices `x = φMθ*_N` of (23.61)). -/
theorem proposition_23_13_deltaR {F f : ℝ → ℝ} {ωlo ωs ΔR₁ ΔR₂ β η φ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₁ : ωlo < x₁)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR₁ β η φ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR₂ β η φ M x₂)
    (hφ : 0 < φ) (hM : 0 < M) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hR : 0 < ΔR₁) (hlt : ΔR₁ < ΔR₂) :
    x₁ / (φ * M) < x₂ / (φ * M) ∧ (x₁ + η) / (φ * M) < (x₂ + η) / (φ * M) ∧ F x₁ < F x₂ := by
  have hlt' : x₁ < x₂ := institutionsPersist_index_lt hanti h₁ h₂ hφ hφ hM hM
    (by positivity) (by have := mul_lt_mul_of_pos_left hlt hφ; linarith)
  have hφM : 0 < φ * M := by positivity
  exact ⟨div_lt_div_of_pos_right hlt' hφM, div_lt_div_of_pos_right (by linarith) hφM,
    hF hx₁ (lt_trans hx₁ hlt') hlt'⟩

/-- Acemoglu, Proposition 23.13 (`β`), MS p. 1081: `θ*_N`, `θ*_D`, `p*` strictly increase
in `β`. -/
theorem proposition_23_13_beta {F f : ℝ → ℝ} {ωlo ωs ΔR β₁ β₂ η φ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₁ : ωlo < x₁)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR β₁ η φ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR β₂ η φ M x₂)
    (hφ : 0 < φ) (hM : 0 < M) (hβ : 0 ≤ β₁) (hη : 0 < η) (hR : 0 < ΔR) (hlt : β₁ < β₂) :
    x₁ / (φ * M) < x₂ / (φ * M) ∧ (x₁ + η) / (φ * M) < (x₂ + η) / (φ * M) ∧ F x₁ < F x₂ := by
  have hlt' : x₁ < x₂ := institutionsPersist_index_lt hanti h₁ h₂ hφ hφ hM hM
    (by positivity) (by
      have : β₁ * η / M < β₂ * η / M :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hη) hM
      linarith)
  have hφM : 0 < φ * M := by positivity
  exact ⟨div_lt_div_of_pos_right hlt' hφM, div_lt_div_of_pos_right (by linarith) hφM,
    hF hx₁ (lt_trans hx₁ hlt') hlt'⟩

/-- Acemoglu, Proposition 23.13 (`η`), MS p. 1081: `θ*_N`, `θ*_D`, `p*` strictly increase
in the citizens' de jure advantage `η` (for `β > 0`). -/
theorem proposition_23_13_eta {F f : ℝ → ℝ} {ωlo ωs ΔR β η₁ η₂ φ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₁ : ωlo < x₁)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR β η₁ φ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR β η₂ φ M x₂)
    (hφ : 0 < φ) (hM : 0 < M) (hβ : 0 < β) (hη : 0 ≤ η₁) (hR : 0 < ΔR) (hlt : η₁ < η₂) :
    x₁ / (φ * M) < x₂ / (φ * M) ∧ (x₁ + η₁) / (φ * M) < (x₂ + η₂) / (φ * M) ∧ F x₁ < F x₂ := by
  have hlt' : x₁ < x₂ := institutionsPersist_index_lt hanti h₁ h₂ hφ hφ hM hM
    (by positivity) (by
      have : β * η₁ / M < β * η₂ / M :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hβ) hM
      linarith)
  have hφM : 0 < φ * M := by positivity
  exact ⟨div_lt_div_of_pos_right hlt' hφM, div_lt_div_of_pos_right (by linarith) hφM,
    hF hx₁ (lt_trans hx₁ hlt') hlt'⟩

/-- Acemoglu, Proposition 23.13 (`M`), MS p. 1081: `θ*_N`, `θ*_D`, `p*` strictly decrease in
the number of elites `M` (direct effect, `ΔR` held fixed; needs `β η > 0`). -/
theorem proposition_23_13_M {F f : ℝ → ℝ} {ωlo ωs ΔR β η φ M₁ M₂ x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₂ : ωlo < x₂)
    (hx₂0 : 0 ≤ x₂)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR β η φ M₁ x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR β η φ M₂ x₂)
    (hφ : 0 < φ) (hM : 0 < M₁) (hβ : 0 < β) (hη : 0 < η) (hR : 0 < ΔR) (hlt : M₁ < M₂) :
    x₂ / (φ * M₂) < x₁ / (φ * M₁) ∧ (x₂ + η) / (φ * M₂) < (x₁ + η) / (φ * M₁) ∧
      F x₂ < F x₁ := by
  have hM₂ : 0 < M₂ := lt_trans hM hlt
  have hlt' : x₂ < x₁ := institutionsPersist_index_lt hanti h₂ h₁ hφ hφ hM₂ hM
    (by positivity) (by
      have : β * η / M₂ < β * η / M₁ := div_lt_div_of_pos_left (by positivity) hM hlt
      linarith)
  have hφM₁ : 0 < φ * M₁ := by positivity
  have hφM : φ * M₁ < φ * M₂ := mul_lt_mul_of_pos_left hlt hφ
  refine ⟨?_, ?_, hF hx₂ (lt_trans hx₂ hlt') hlt'⟩
  · calc x₂ / (φ * M₂) ≤ x₂ / (φ * M₁) := div_le_div_of_nonneg_left hx₂0 hφM₁ hφM.le
      _ < x₁ / (φ * M₁) := div_lt_div_of_pos_right hlt' hφM₁
  · calc (x₂ + η) / (φ * M₂) ≤ (x₂ + η) / (φ * M₁) :=
          div_le_div_of_nonneg_left (by linarith) hφM₁ hφM.le
      _ < (x₁ + η) / (φ * M₁) := div_lt_div_of_pos_right (by linarith) hφM₁

/-- Acemoglu, Proposition 23.13 (`φ^E`), MS p. 1081: `p*` is strictly increasing in `φ^E`. -/
theorem proposition_23_13_phi {F f : ℝ → ℝ} {ωlo ωs ΔR β η φ₁ φ₂ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₁ : ωlo < x₁)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR β η φ₁ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR β η φ₂ M x₂)
    (hφ : 0 < φ₁) (hM : 0 < M) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hR : 0 < ΔR) (hlt : φ₁ < φ₂) :
    F x₁ < F x₂ := by
  have hlt' : x₁ < x₂ := institutionsPersist_index_lt hanti h₁ h₂ hφ (lt_trans hφ hlt) hM hM
    (by positivity) (by have := mul_lt_mul_of_pos_right hlt hR; linarith)
  exact hF hx₁ (lt_trans hx₁ hlt') hlt'

/-- Acemoglu, Exercise 23.19, MS p. 1094 (Proposition 23.13 for `p*`): `p* = F[x*]` is a
strictly increasing function of `c = φΔR + βη/M` alone; hence it increases with `ΔR`, `β`,
`η`, `φ` and decreases with `M` (`proposition_23_13_*` give the investments as well). -/
theorem exercise_23_19 {F f : ℝ → ℝ} {ωlo ωs ΔR₁ β₁ η₁ φ₁ M₁ ΔR₂ β₂ η₂ φ₂ M₂ x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₁ : ωlo < x₁)
    (h₁ : institutionsPersist_IsEqmIndex f ωs ΔR₁ β₁ η₁ φ₁ M₁ x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs ΔR₂ β₂ η₂ φ₂ M₂ x₂)
    (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hpos : 0 < φ₁ * ΔR₁ + β₁ * η₁ / M₁)
    (hc : φ₁ * ΔR₁ + β₁ * η₁ / M₁ < φ₂ * ΔR₂ + β₂ * η₂ / M₂) : F x₁ < F x₂ := by
  have := institutionsPersist_index_lt hanti h₁ h₂ hφ₁ hφ₂ hM₁ hM₂ hpos hc
  exact hF hx₁ (lt_trans hx₁ this) this

/-- Acemoglu, MS p. 1081: with `ΔR = (1 − λ)(1 − δ)AL/M` (23.38), `∂p*/∂λ < 0`. -/
theorem institutionsPersist_p_anti_lambda {F f : ℝ → ℝ} {ωlo ωs lam₁ lam₂ δ A L β η φ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₂ : ωlo < x₂)
    (h₁ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam₁ δ A L M - deFacto_Rc) β η φ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam₂ δ A L M - deFacto_Rc) β η φ M x₂)
    (hφ : 0 < φ) (hM : 0 < M) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hlam : lam₂ < 1) (hδ : δ < 1)
    (hA : 0 < A) (hL : 0 < L) (hlt : lam₁ < lam₂) : F x₂ < F x₁ := by
  have hR₂ := (equation_23_38 hlam hδ hA hL hM).2
  have hlt' : deFacto_Re lam₂ δ A L M - deFacto_Rc < deFacto_Re lam₁ δ A L M - deFacto_Rc := by
    simp only [deFacto_Re, deFacto_Rc, sub_zero]
    have h2 : 0 < 1 - δ := by linarith
    apply div_lt_div_of_pos_right _ hM
    have : 0 < (1 - δ) * A * L := by positivity
    nlinarith
  exact proposition_23_13_deltaR hanti hF hx₂ h₂ h₁ hφ hM hβ hη hR₂ hlt' |>.2.2

/-- Acemoglu, MS p. 1081: with `ΔR` of (23.38), `∂p*/∂δ < 0`. -/
theorem institutionsPersist_p_anti_delta {F f : ℝ → ℝ} {ωlo ωs lam δ₁ δ₂ A L β η φ M x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₂ : ωlo < x₂)
    (h₁ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam δ₁ A L M - deFacto_Rc) β η φ M x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam δ₂ A L M - deFacto_Rc) β η φ M x₂)
    (hφ : 0 < φ) (hM : 0 < M) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hlam : lam < 1) (hδ : δ₂ < 1)
    (hA : 0 < A) (hL : 0 < L) (hlt : δ₁ < δ₂) : F x₂ < F x₁ := by
  have hR₂ := (equation_23_38 hlam hδ hA hL hM).2
  have hlt' : deFacto_Re lam δ₂ A L M - deFacto_Rc < deFacto_Re lam δ₁ A L M - deFacto_Rc := by
    simp only [deFacto_Re, deFacto_Rc, sub_zero]
    have h2 : 0 < 1 - lam := by linarith
    apply div_lt_div_of_pos_right _ hM
    have : 0 < (1 - lam) * A * L := by positivity
    nlinarith
  exact proposition_23_13_deltaR hanti hF hx₂ h₂ h₁ hφ hM hβ hη hR₂ hlt' |>.2.2

/-- Acemoglu, MS p. 1081: the total effect of `M` (direct, and through `ΔR = (1 − λ)(1 − δ)AL/M`)
on `p*` is negative. -/
theorem institutionsPersist_p_anti_M_total {F f : ℝ → ℝ}
    {ωlo ωs lam δ A L β η φ M₁ M₂ x₁ x₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo)) (hx₂ : ωlo < x₂)
    (h₁ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam δ A L M₁ - deFacto_Rc) β η φ M₁ x₁)
    (h₂ : institutionsPersist_IsEqmIndex f ωs (deFacto_Re lam δ A L M₂ - deFacto_Rc) β η φ M₂ x₂)
    (hφ : 0 < φ) (hM : 0 < M₁) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hlam : lam < 1) (hδ : δ < 1)
    (hA : 0 < A) (hL : 0 < L) (hlt : M₁ < M₂) : F x₂ < F x₁ := by
  have hM₂ : 0 < M₂ := lt_trans hM hlt
  have h1 : 0 < 1 - lam := by linarith
  have h2 : 0 < 1 - δ := by linarith
  have hK : 0 < (1 - lam) * (1 - δ) * A * L := by positivity
  have hlt' : x₂ < x₁ := by
    apply institutionsPersist_index_lt hanti h₂ h₁ hφ hφ hM₂ hM
    · simp only [deFacto_Re, deFacto_Rc, sub_zero]; positivity
    · simp only [deFacto_Re, deFacto_Rc, sub_zero]
      have e : ∀ m : ℝ, 0 < m → φ * ((1 - lam) * (1 - δ) * A * L / m) + β * η / m =
          (φ * ((1 - lam) * (1 - δ) * A * L) + β * η) / m := fun m hm => by field_simp
      rw [e M₂ hM₂, e M₁ hM]
      exact div_lt_div_of_pos_left (by positivity) hM hlt
  exact hF hx₂ (lt_trans hx₂ hlt') hlt'

end Proposition13

section Exercise20

/-- Acemoglu, Exercise 23.20 (partial), MS p. 1094: with `φ^E_N > φ^E_D` the FOCs (23.54)–(23.55)
read `φ^E_s f[x_s] B = 1` with the common continuation benefit `B = ΔR + βΔV^E`; both indices,
the investments `θ^E_N = x_N/(φ^E_N M)`, `θ^E_D = (x_D + η)/(φ^E_D M)` and both probabilities
`p_s = F[x_s]` are strictly increasing in `B`. (That the equilibrium `B` increases with `ΔR`
and `β` and decreases with `M` is a fixed-point statement that is not formalised.) -/
theorem exercise_23_20_partial {F f : ℝ → ℝ} {ωlo ωs φN φD η M B₁ B₂ xN₁ xN₂ xD₁ xD₂ : ℝ}
    (hanti : StrictAntiOn f (Ici ωs)) (hF : StrictMonoOn F (Ioi ωlo))
    (hxN : ωlo < xN₁) (hxD : ωlo < xD₁)
    (hbN₁ : ωs ≤ xN₁) (hbN₂ : ωs ≤ xN₂) (hbD₁ : ωs ≤ xD₁) (hbD₂ : ωs ≤ xD₂)
    (hN₁ : φN * f xN₁ * B₁ = 1) (hN₂ : φN * f xN₂ * B₂ = 1)
    (hD₁ : φD * f xD₁ * B₁ = 1) (hD₂ : φD * f xD₂ * B₂ = 1)
    (hφN : 0 < φN) (hφD : 0 < φD) (hM : 0 < M) (hB : 0 < B₁) (hlt : B₁ < B₂) :
    xN₁ / (φN * M) < xN₂ / (φN * M) ∧ (xD₁ + η) / (φD * M) < (xD₂ + η) / (φD * M) ∧
      F xN₁ < F xN₂ ∧ F xD₁ < F xD₂ := by
  have hN : xN₁ < xN₂ := institutionsPersist_branch_lt hanti hbN₁ hbN₂ (by positivity)
    (mul_lt_mul_of_pos_left hlt hφN) (by linarith) (by linarith)
  have hD : xD₁ < xD₂ := institutionsPersist_branch_lt hanti hbD₁ hbD₂ (by positivity)
    (mul_lt_mul_of_pos_left hlt hφD) (by linarith) (by linarith)
  exact ⟨div_lt_div_of_pos_right hN (by positivity),
    div_lt_div_of_pos_right (by linarith) (by positivity),
    hF hxN (lt_trans hxN hN) hN, hF hxD (lt_trans hxD hD) hD⟩

end Exercise20

end Acemoglu.PoliticalInstitutions
