/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.ProbabilisticVoting

/-!
# Lobbying (Acemoglu, Section 22.6.7.2)

Acemoglu, *Introduction to Modern Economic Growth*, Section 22.6.7.2 (pp. 992–995): the
Grossman–Helpman menu-auction model of lobbying.

Organized lobbies `g : ι` (finite; the unorganized groups enter only through aggregate welfare
`W`) with population shares `λ g > 0` and utilities `U g` offer contribution schedules
`γ g : P → ℝ`, `γ g ≥ 0`; the politician then picks `p` to maximise (22.47)
`V(p) = ∑ λ g γ g (p) + a W(p)`. A politician strategy `σ` maps schedule profiles to policies.

* `probVoting_IsLobbyingSPNE`: subgame perfect Nash equilibrium (the politician is optimal after
  every profile of schedules; no lobby gains by changing its schedule).
* Proposition 22.20 (stated as "if"): `proposition_22_20`, sufficiency of conditions (2)–(4)
  for every subgame-optimal politician strategy that picks `p*` on path (the upper bound in
  condition (1) is not needed). The book's proof sketch argues necessity:
  `proposition_22_20_necessary` proves conditions (2) and (3) in every SPNE (with the book's
  deviation `γ̃`); necessity of (4) is not formalised. `proposition_22_20_nonvacuous`: a
  concrete SPNE satisfying (1)–(4).
* (22.49): `equation_22_49` (with differentiable schedules at an interior `p*`,
  `∂γ̂ g/∂p = ∂U g/∂p`), `equation_22_49_critical` (`p*` is a critical point of
  `∑ λ g U g + a W`, the weighted welfare with weights `1 + a` and `a`,
  `equation_22_49_weights`), and `equation_22_49_truthful` (with truthful schedules `p*`
  maximises it). The book's "`p* = argmax`" for arbitrary differentiable schedules is only the
  critical-point statement.
-/

namespace Acemoglu.PoliticalEconomy

open Filter Topology

section MenuAuction

variable {ι P : Type*} [Fintype ι] [DecidableEq ι]

/-- Acemoglu, (22.47), MS p. 992: the politician's objective given the schedules `γ`. -/
noncomputable def probVoting_lobbyV (lam : ι → ℝ) (a : ℝ) (W : P → ℝ) (γ : ι → P → ℝ)
    (p : P) : ℝ :=
  ∑ g, lam g * γ g p + a * W p

/-- Acemoglu, Proposition 22.20, MS p. 993: `(σ, γ)` is a subgame perfect Nash equilibrium of
the lobbying game: schedules are non-negative; after every profile of non-negative schedules
the politician's choice maximises (22.47); no lobby `g` gains (welfare `λ g (U g − γ g)`) by
switching to another non-negative schedule. -/
def probVoting_IsLobbyingSPNE (lam : ι → ℝ) (a : ℝ) (W : P → ℝ) (U : ι → P → ℝ)
    (σ : (ι → P → ℝ) → P) (γ : ι → P → ℝ) : Prop :=
  (∀ g p, 0 ≤ γ g p) ∧
    (∀ γ' : ι → P → ℝ, (∀ g p, 0 ≤ γ' g p) → ∀ p,
      probVoting_lobbyV lam a W γ' p ≤ probVoting_lobbyV lam a W γ' (σ γ')) ∧
    ∀ g (c : P → ℝ), (∀ p, 0 ≤ c p) →
      lam g * (U g (σ (Function.update γ g c)) - c (σ (Function.update γ g c))) ≤
        lam g * (U g (σ γ) - γ g (σ γ))

/-- Changing lobby `g`'s schedule to `c` changes the politician's objective by
`λ g (c − γ g)`. -/
theorem probVoting_lobbyV_update (lam : ι → ℝ) (a : ℝ) (W : P → ℝ) (γ : ι → P → ℝ) (g : ι)
    (c : P → ℝ) (p : P) :
    probVoting_lobbyV lam a W (Function.update γ g c) p =
      probVoting_lobbyV lam a W γ p + lam g * (c p - γ g p) := by
  unfold probVoting_lobbyV
  have : ∀ g', lam g' * Function.update γ g c g' p =
      lam g' * γ g' p + if g' = g then lam g * (c p - γ g p) else 0 := by
    intro g'
    by_cases h : g' = g
    · subst h
      simp only [Function.update_self, ite_true]
      ring
    · simp only [Function.update_of_ne h, h, ite_false, add_zero]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **Proposition 22.20 (Lobbying Equilibrium)** (Acemoglu, MS p. 993), sufficiency: let the
schedules `γ̂` be non-negative and `p*` satisfy (3) for every lobby `g`, `p*` maximises
`λ g (U g − γ̂ g) + V`, (4) for every lobby `g` some
maximiser `p g` of the politician's objective has `γ̂ g (p g) = 0`. Then for every politician
strategy that is optimal after every profile of schedules and picks `p*` after `γ̂` (which is
condition (2)), the schedules and that strategy form a subgame perfect Nash equilibrium. -/
theorem proposition_22_20 {lam : ι → ℝ} {a : ℝ} {W : P → ℝ} {U : ι → P → ℝ}
    {γ : ι → P → ℝ} {pstar : P} (hγ : ∀ g p, 0 ≤ γ g p)
    (h3 : ∀ g p, lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p ≤
      lam g * (U g pstar - γ g pstar) + probVoting_lobbyV lam a W γ pstar)
    (h4 : ∀ g, ∃ pg, (∀ p, probVoting_lobbyV lam a W γ p ≤ probVoting_lobbyV lam a W γ pg) ∧
      γ g pg = 0)
    (hlam : ∀ g, 0 ≤ lam g) {σ : (ι → P → ℝ) → P}
    (hσ : ∀ γ' : ι → P → ℝ, (∀ g p, 0 ≤ γ' g p) → ∀ p,
      probVoting_lobbyV lam a W γ' p ≤ probVoting_lobbyV lam a W γ' (σ γ'))
    (hσγ : σ γ = pstar) :
    probVoting_IsLobbyingSPNE lam a W U σ γ := by
  refine ⟨hγ, hσ, fun g c hc => ?_⟩
  rw [hσγ]
  set p' := σ (Function.update γ g c)
  obtain ⟨pg, hpg, hpg0⟩ := h4 g
  have hnn : ∀ g' p, 0 ≤ Function.update γ g c g' p := by
    intro g' p
    by_cases h : g' = g
    · subst h
      simp only [Function.update_self]
      exact hc p
    · simp only [Function.update_of_ne h]
      exact hγ g' p
  have hopt := hσ _ hnn pg
  rw [probVoting_lobbyV_update, probVoting_lobbyV_update, hpg0] at hopt
  have hmax := hpg pstar
  have hcpg := mul_nonneg (hlam g) (hc pg)
  have h3' := h3 g p'
  nlinarith

/-- **Proposition 22.20** (Acemoglu, MS pp. 993–994), necessity of conditions (2) and (3), the
direction argued in the book's proof sketch: in every subgame perfect Nash equilibrium the
policy `p* = σ(γ̂)` maximises the politician's objective, and for every lobby `g` (with
`λ g > 0`) it maximises `λ g (U g − γ̂ g) + V`. The deviation is the book's `γ̃`, with `c₁` the
indicator of the better policy `p̂`. -/
theorem proposition_22_20_necessary {lam : ι → ℝ} {a : ℝ} {W : P → ℝ} {U : ι → P → ℝ}
    {σ : (ι → P → ℝ) → P} {γ : ι → P → ℝ} (hlam : ∀ g, 0 < lam g)
    (hE : probVoting_IsLobbyingSPNE lam a W U σ γ) :
    (∀ p, probVoting_lobbyV lam a W γ p ≤ probVoting_lobbyV lam a W γ (σ γ)) ∧
      ∀ g p, lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p ≤
        lam g * (U g (σ γ) - γ g (σ γ)) + probVoting_lobbyV lam a W γ (σ γ) := by
  classical
  obtain ⟨hγ, hσ, hdev⟩ := hE
  have h2 := hσ γ hγ
  refine ⟨h2, fun g phat => ?_⟩
  by_contra hlt
  push Not at hlt
  set pstar := σ γ
  set V := probVoting_lobbyV lam a W γ
  set Δ := lam g * (U g phat - γ g phat) + V phat - (lam g * (U g pstar - γ g pstar) + V pstar)
  have hΔ : 0 < Δ := by simp only [Δ]; linarith
  have hl := hlam g
  let c : P → ℝ := fun p =>
    (V pstar - (V p - lam g * γ g p) + Δ / 2 * (if p = phat then 1 else 0)) / lam g
  have hc : ∀ p, 0 ≤ c p := by
    intro p
    have h1 := h2 p
    have h0 := mul_nonneg hl.le (hγ g p)
    have hi : 0 ≤ Δ / 2 * (if p = phat then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    exact div_nonneg (by linarith) hl.le
  have hV' : ∀ p, probVoting_lobbyV lam a W (Function.update γ g c) p =
      V pstar + Δ / 2 * (if p = phat then 1 else 0) := by
    intro p
    rw [probVoting_lobbyV_update]
    simp only [c, V]
    field_simp
    ring
  set p' := σ (Function.update γ g c)
  have hnn : ∀ g' p, 0 ≤ Function.update γ g c g' p := by
    intro g' p
    by_cases h : g' = g
    · subst h
      simp only [Function.update_self]
      exact hc p
    · simp only [Function.update_of_ne h]
      exact hγ g' p
  have hp' : p' = phat := by
    have := hσ _ hnn phat
    rw [hV', hV'] at this
    by_contra hne
    rw [ite_eq_right hne, ite_eq_left rfl] at this
    linarith
  have hd := hdev g c hc
  rw [show σ (Function.update γ g c) = phat from hp'] at hd
  have hcval : lam g * c phat = V pstar - (V phat - lam g * γ g phat) + Δ / 2 := by
    simp only [c, ite_true, mul_one]
    field_simp
  have : lam g * (U g phat - c phat) = lam g * U g phat - lam g * c phat := by ring
  rw [this, hcval] at hd
  simp only [Δ] at hΔ hd
  linarith

/-- **Proposition 22.20**, non-vacuity: one organized lobby (share `1/2`, utilities `0, 2` over
two policies), an unorganized group (share `1/2`, utilities `3, 0`), `a = 1`, so aggregate welfare
`W = (3/2, 1)`; the truthful schedule `γ̂ = (0, 1)`, `p* = 1`. Conditions (1)–(4) hold, and with
a politician who breaks ties towards policy `1`, this is a subgame perfect Nash equilibrium. -/
theorem proposition_22_20_nonvacuous :
    let lam : Fin 1 → ℝ := fun _ => 1 / 2
    let W : Fin 2 → ℝ := ![3 / 2, 1]
    let U : Fin 1 → Fin 2 → ℝ := fun _ => ![0, 2]
    let γ : Fin 1 → Fin 2 → ℝ := fun _ => ![0, 1]
    let σ : (Fin 1 → Fin 2 → ℝ) → Fin 2 := fun γ' => by
      classical
      exact if probVoting_lobbyV lam 1 W γ' 0 ≤ probVoting_lobbyV lam 1 W γ' 1 then 1 else 0
    (∀ g p, 0 ≤ γ g p ∧ γ g p ≤ U g p) ∧
      (∀ p, probVoting_lobbyV lam 1 W γ p ≤ probVoting_lobbyV lam 1 W γ 1) ∧
      (∀ g p, lam g * (U g p - γ g p) + probVoting_lobbyV lam 1 W γ p ≤
        lam g * (U g 1 - γ g 1) + probVoting_lobbyV lam 1 W γ 1) ∧
      (∀ g, ∃ pg, (∀ p, probVoting_lobbyV lam 1 W γ p ≤ probVoting_lobbyV lam 1 W γ pg) ∧
        γ g pg = 0) ∧
      σ γ = 1 ∧ probVoting_IsLobbyingSPNE lam 1 W U σ γ := by
  intro lam W U γ σ
  have hV : ∀ p, probVoting_lobbyV lam 1 W γ p = 3 / 2 := by
    intro p
    fin_cases p <;> norm_num [probVoting_lobbyV, lam, W, γ]
  have hσ : ∀ γ' : Fin 1 → Fin 2 → ℝ, (∀ g p, 0 ≤ γ' g p) → ∀ p,
      probVoting_lobbyV lam 1 W γ' p ≤ probVoting_lobbyV lam 1 W γ' (σ γ') := by
    intro γ' _ p
    simp only [σ]
    split_ifs with h
    · fin_cases p
      · exact h
      · exact le_rfl
    · fin_cases p
      · exact le_rfl
      · exact (not_le.1 h).le
  have hσγ : σ γ = 1 := by
    simp only [σ, hV, le_refl, ite_true]
  have h1 : ∀ g p, 0 ≤ γ g p ∧ γ g p ≤ U g p := by
    intro g p
    fin_cases p <;> simp [γ, U]
  have h2 : ∀ p, probVoting_lobbyV lam 1 W γ p ≤ probVoting_lobbyV lam 1 W γ 1 := by
    intro p
    rw [hV, hV]
  have h3 : ∀ g p, lam g * (U g p - γ g p) + probVoting_lobbyV lam 1 W γ p ≤
      lam g * (U g 1 - γ g 1) + probVoting_lobbyV lam 1 W γ 1 := by
    intro g p
    rw [hV, hV]
    fin_cases p <;> simp [lam, U, γ]
  have h4 : ∀ g, ∃ pg, (∀ p, probVoting_lobbyV lam 1 W γ p ≤ probVoting_lobbyV lam 1 W γ pg) ∧
      γ g pg = 0 := fun g => ⟨0, fun p => by rw [hV, hV], by simp [γ]⟩
  exact ⟨h1, h2, h3, h4, hσγ, proposition_22_20 (fun g p => (h1 g p).1) h3 h4
    (fun _ => by norm_num [lam]) hσ hσγ⟩

end MenuAuction

section FirstOrderConditions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **(22.49)** (Acemoglu, MS p. 995): if the schedules `γ̂ g`, utilities `U g` and welfare `W`
are differentiable at a policy `p*` in the interior of the policy set `P` at which conditions
(2) and (3) of Proposition 22.20 hold, then `Dγ̂ g (p*) = DU g (p*)` for every lobby with
`λ g ≠ 0` ("at the margin each lobby pays exactly its marginal gain"). -/
theorem equation_22_49 {P : Set E} {lam : ι → ℝ} {a : ℝ} {W : E → ℝ} {U γ : ι → E → ℝ}
    {DW : E →L[ℝ] ℝ} {DU Dγ : ι → E →L[ℝ] ℝ} {pstar : E} (hint : P ∈ 𝓝 pstar)
    (hW : HasFDerivAt W DW pstar) (hU : ∀ g, HasFDerivAt (U g) (DU g) pstar)
    (hγ : ∀ g, HasFDerivAt (γ g) (Dγ g) pstar)
    (h2 : ∀ p ∈ P, probVoting_lobbyV lam a W γ p ≤ probVoting_lobbyV lam a W γ pstar)
    (h3 : ∀ g, ∀ p ∈ P, lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p ≤
      lam g * (U g pstar - γ g pstar) + probVoting_lobbyV lam a W γ pstar)
    (g : ι) (hl : lam g ≠ 0) : Dγ g = DU g := by
  have hV : HasFDerivAt (probVoting_lobbyV lam a W γ) (∑ g', lam g' • Dγ g' + a • DW) pstar := by
    unfold probVoting_lobbyV
    refine (HasFDerivAt.fun_sum fun g' _ => (hγ g').const_mul (lam g')).add (hW.const_mul a)
  have hV0 : ∑ g', lam g' • Dγ g' + a • DW = 0 := by
    rw [← hV.fderiv]
    exact (IsMaxOn.isLocalMax (f := probVoting_lobbyV lam a W γ) (fun p hp => h2 p hp)
      hint).fderiv_eq_zero
  have h3d : HasFDerivAt (fun p => lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p)
      (lam g • (DU g - Dγ g) + (∑ g', lam g' • Dγ g' + a • DW)) pstar :=
    (((hU g).sub (hγ g)).const_mul (lam g)).add hV
  have h30 : lam g • (DU g - Dγ g) + (∑ g', lam g' • Dγ g' + a • DW) = 0 := by
    rw [← h3d.fderiv]
    exact (IsMaxOn.isLocalMax
      (f := fun p => lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p)
      (fun p hp => h3 g p hp) hint).fderiv_eq_zero
  rw [hV0, add_zero] at h30
  have := (smul_eq_zero.1 h30).resolve_left hl
  exact (sub_eq_zero.1 this).symm

/-- **(22.49)**, consequence (Acemoglu, MS p. 995), corrected: under the hypotheses of
`equation_22_49` (all lobbies with `λ g ≠ 0`), `p*` is a critical point of the weighted welfare
`∑ λ g U g + a W`. -/
theorem equation_22_49_critical {P : Set E} {lam : ι → ℝ} {a : ℝ} {W : E → ℝ} {U γ : ι → E → ℝ}
    {DW : E →L[ℝ] ℝ} {DU Dγ : ι → E →L[ℝ] ℝ} {pstar : E} (hint : P ∈ 𝓝 pstar)
    (hW : HasFDerivAt W DW pstar) (hU : ∀ g, HasFDerivAt (U g) (DU g) pstar)
    (hγ : ∀ g, HasFDerivAt (γ g) (Dγ g) pstar)
    (h2 : ∀ p ∈ P, probVoting_lobbyV lam a W γ p ≤ probVoting_lobbyV lam a W γ pstar)
    (h3 : ∀ g, ∀ p ∈ P, lam g * (U g p - γ g p) + probVoting_lobbyV lam a W γ p ≤
      lam g * (U g pstar - γ g pstar) + probVoting_lobbyV lam a W γ pstar)
    (hl : ∀ g, lam g ≠ 0) :
    HasFDerivAt (fun p => ∑ g, lam g * U g p + a * W p) (0 : E →L[ℝ] ℝ) pstar := by
  have hV : HasFDerivAt (probVoting_lobbyV lam a W γ) (∑ g', lam g' • Dγ g' + a • DW) pstar := by
    unfold probVoting_lobbyV
    refine (HasFDerivAt.fun_sum fun g' _ => (hγ g').const_mul (lam g')).add (hW.const_mul a)
  have hV0 : ∑ g', lam g' • Dγ g' + a • DW = 0 := by
    rw [← hV.fderiv]
    exact (IsMaxOn.isLocalMax (f := probVoting_lobbyV lam a W γ) (fun p hp => h2 p hp)
      hint).fderiv_eq_zero
  have heq : ∀ g, Dγ g = DU g := fun g => equation_22_49 hint hW hU hγ h2 h3 g (hl g)
  have : HasFDerivAt (fun p => ∑ g, lam g * U g p + a * W p) (∑ g', lam g' • DU g' + a • DW)
      pstar :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun g' _ => (hU g').const_mul (lam g')).add
      (hW.const_mul a)
  simp only [← heq, hV0] at this
  exact this

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **(22.49)**, weights (Acemoglu, MS p. 995): if aggregate welfare is `W = ∑ λ g U g` over the
organized groups plus `∑ μ k U' k` over the unorganized ones, the objective
`∑ λ g U g + a W` gives weight `1 + a` to organized and `a` to unorganized groups. -/
theorem equation_22_49_weights {κ : Type*} [Fintype κ] (lam : ι → ℝ) (μ : κ → ℝ) (a : ℝ)
    (U : ι → E → ℝ) (U' : κ → E → ℝ) (p : E) :
    ∑ g, lam g * U g p + a * (∑ g, lam g * U g p + ∑ k, μ k * U' k p) =
      ∑ g, (1 + a) * lam g * U g p + ∑ k, a * μ k * U' k p := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun g _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

/-- **(22.49)**, the "argmax" form (Acemoglu, MS p. 995), for truthful schedules
`γ̂ g = U g − b g`: then condition (2) alone makes `p*` maximise `∑ λ g U g + a W`. -/
theorem equation_22_49_truthful {P : Type*} {lam : ι → ℝ} {a : ℝ} {W : P → ℝ}
    {U γ : ι → P → ℝ} {b : ι → ℝ} {pstar : P} (htr : ∀ g p, γ g p = U g p - b g)
    (h2 : ∀ p, probVoting_lobbyV lam a W γ p ≤ probVoting_lobbyV lam a W γ pstar) (p : P) :
    ∑ g, lam g * U g p + a * W p ≤ ∑ g, lam g * U g pstar + a * W pstar := by
  have h := h2 p
  unfold probVoting_lobbyV at h
  simp only [htr, mul_sub, Finset.sum_sub_distrib] at h
  linarith

end FirstOrderConditions

end Acemoglu.PoliticalEconomy
