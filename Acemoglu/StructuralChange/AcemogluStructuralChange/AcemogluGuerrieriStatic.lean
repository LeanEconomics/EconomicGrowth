/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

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
