/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.AcemogluGuerrieriCGPAsymptotics

/-!
# Acemoglu–Guerrieri: existence and uniqueness of the CGP equilibrium (Proposition 20.11)

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 20.11, MS p. 833 ("there exists a
unique CGP"), with Exercise 20.16, MS pp. 846–847, in the full sense of the equilibrium definition
of MS pp. 827 and 831 (`AcemogluGuerrieriEquilibrium`) and unconditionally.

* `proposition_20_11_existence`: under (20.37), (20.64), `θ > 0`, `n + a₁/(1−α₁) > 0` and
  `(1−θ)a₁/(1−α₁) < ρ − n` there is `δ > 0` such that from every initial state
  `(K₀, L₀, A₁(0), A₂(0))` whose detrended capital is within `δ` of `χ*` and whose static
  equilibrium share is within `δ` of `1` there is a dynamic equilibrium on `[0, ∞)`; it is a
  constant growth path with all the limits of the proposition (`AcemogluGuerrieriCGPLimits`), its
  detrended variables converge to `(ϕ*, χ*, 1)`, the household's plan is optimal, and every dynamic
  equilibrium from the same initial state equals it.
* `proposition_20_11_existence_20_63`: the same under the book's (20.63) with strict inequality
  (and `θ ≤ 1` or `ρ ≥ n`, see `equation_20_63_insufficient`), `a₁ > 0`, `n ≥ 0`.
* `acemogluGuerrieri_initial_states`: the set of initial states is not empty: for any `K₀, L₀,
  A₁(0) > 0` and `κ₀ ∈ (0,1)` exactly one `A₂(0)` has static share `κ₀`.
* `acemogluGuerrieri_never_at_restPoint`: the rest point itself (exact constant growth with
  `κ = 1`) is not an equilibrium path; the CGP is reached only asymptotically.
* `proposition_20_11_instance`: a concrete economy with such an equilibrium.

The state must be near the CGP: global existence (from every `K(0) > 0`) is not proved. Uniqueness
is global (`acemogluGuerrieri_equilibrium_unique`).
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set
open AcemogluGuerrieri Acemoglu.NeoclassicalGrowth

section AcemogluGuerrieriCGPEquilibrium

variable {E : AcemogluGuerrieri}

/-- For given `K, L, A₁ > 0` and `κ₀ ∈ (0, 1)` there is exactly one `A₂ > 0` at which the static
equilibrium share of sector 1 is `κ₀` (`ε ≠ 1`). -/
theorem acemogluGuerrieri_initial_states (hv : E.Valid) (hε : E.ε ≠ 1) {K L A₁ κ₀ : ℝ}
    (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ A₂, 0 < A₂ ∧ E.kappa hv K L A₁ A₂ = κ₀ ∧ ∀ A, 0 < A → E.kappa hv K L A₁ A = κ₀ → A = A₂ := by
  have hβ : E.β ≠ 0 := by
    unfold AcemogluGuerrieri.β
    exact div_ne_zero (sub_ne_zero.2 (Ne.symm hε)) hv.ε_pos.ne'
  set u₀ := log (κ₀ / (1 - κ₀)) with hu₀
  have hiff : ∀ A, E.kappa hv K L A₁ A = κ₀ ↔ E.target K L A₁ A = E.ψ u₀ := by
    intro A
    have hl : logistic u₀ = κ₀ := acemogluGuerrieri_logistic_logit h0 h1
    unfold AcemogluGuerrieri.kappa
    rw [← acemogluGuerrieri_ψ_uStar hv, (acemogluGuerrieri_ψ_strictMono hv).injective.eq_iff]
    conv_lhs => rw [← hl]
    exact acemogluGuerrieri_logistic_strictMono.injective.eq_iff
  set a := (E.ψ u₀ + log E.B) / E.β + log A₁ + (E.α₁ - E.α₂) * (log K - log L) with ha
  have hsol : ∀ A, E.target K L A₁ A = E.ψ u₀ ↔ log A = a := by
    intro A
    unfold target
    rw [ha]
    constructor
    · intro h
      rw [← h]; field_simp; ring
    · intro h
      rw [h]; field_simp; ring
  refine ⟨exp a, exp_pos a, (hiff _).2 ((hsol _).2 (log_exp a)), fun A hA h => ?_⟩
  rw [← (hsol A).1 ((hiff A).1 h), exp_log hA]

/-- The exact constant growth path `(ϕ, χ, κ) = (ϕ*, χ*, 1)` is a rest point of (20.80) but not an
equilibrium path: in every dynamic equilibrium `κ(t) < 1` at every date (both sectors produce,
MS p. 835), so the detrended state never equals the rest point. -/
theorem acemogluGuerrieri_never_at_restPoint (hv : E.Valid) (hε : E.ε ≠ 1) {n a₁ a₂ ρ θ : ℝ}
    {L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ} (hθ : 0 < θ) (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁)))
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) :
    E.field n ρ θ a₁ a₂ (E.restPoint n ρ θ a₁) = 0 ∧
      ∀ t, 0 ≤ t → K₁ t / K t < 1 ∧
        E.detrended hv L A₁ A₂ K c t ≠ E.restPoint n ρ θ a₁ := by
  refine ⟨acemogluGuerrieri_field_restPoint hv hε hθ hP, fun t ht => ?_⟩
  have h1 := (exercise_20_16_1 hv hε h ht).2.1
  have h2 : E.detrended hv L A₁ A₂ K c t 2 < 1 := acemogluGuerrieri_kappa_lt_one hv _ _ _ _
  refine ⟨h1 ▸ h2, fun he => ?_⟩
  rw [he] at h2
  exact lt_irrefl _ h2

/-- Acemoglu, Proposition 20.11, MS p. 833 ("there exists a unique CGP"), unconditional, near the
constant growth path. Assume (20.37) (`E.Valid`), (20.64), `θ > 0`, `n + a₁/(1−α₁) > 0` and the
transversality condition `(1−θ)a₁/(1−α₁) < ρ − n`. There is `δ > 0` such that for every initial
state `K₀, L₀, A₁₀, A₂₀ > 0` with `|K₀/(L₀A₁₀^{1/(1−α₁)}) − χ*| < δ` and static equilibrium share
`|κ₀ − 1| < δ` there is a dynamic equilibrium (`AcemogluGuerrieriEquilibrium`: static factor
allocation and prices, resource constraint, Euler equation, transversality condition, on
`[0, ∞)`) from that state such that: the household's plan is optimal; `ċ/c` converges, and all the
conclusions of the proposition hold (`AcemogluGuerrieriCGPLimits`); the detrended variables
converge to `(ϕ*, χ*, 1)`; and every dynamic equilibrium with the same initial state (with no
restriction to paths near the CGP) coincides with it for all `t ≥ 0`. -/
theorem proposition_20_11_existence (hv : E.Valid) {n a₁ a₂ ρ θ : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ) (hg : 0 < n + a₁ / (1 - E.α₁))
    (htvc : (1 - θ) * (a₁ / (1 - E.α₁)) < ρ - n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K₀ L₀ A₁₀ A₂₀ : ℝ, 0 < K₀ → 0 < L₀ → 0 < A₁₀ → 0 < A₂₀ →
      |E.chiOf K₀ L₀ A₁₀ - E.chiStar ρ θ a₁| < δ → |E.kappa hv K₀ L₀ A₁₀ A₂₀ - 1| < δ →
      ∃ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ,
        (L 0 = L₀ ∧ A₁ 0 = A₁₀ ∧ A₂ 0 = A₂₀ ∧ K 0 = K₀) ∧
        AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r ∧
        HouseholdOptimal ρ n (acemogluGuerrieri_utility θ) r w (K 0 / L 0) (fun t => K t / L t)
          c ∧
        AcemogluGuerrieriCGPLimits E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ r ∧
        Tendsto (E.detrended hv L A₁ A₂ K c) atTop (𝓝 (E.restPoint n ρ θ a₁)) ∧
        ∀ L' A₁' A₂' K' c' K₁' K₂' L₁' L₂' w' r' : ℝ → ℝ,
          AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L' A₁' A₂' K' c' K₁' K₂' L₁' L₂' w' r' →
          L' 0 = L₀ → A₁' 0 = A₁₀ → A₂' 0 = A₂₀ → K' 0 = K₀ → ∀ t, 0 ≤ t →
            K' t = K t ∧ c' t = c t ∧ K₁' t = K₁ t ∧ K₂' t = K₂ t ∧ L₁' t = L₁ t ∧
              L₂' t = L₂ t ∧ w' t = w t ∧ r' t = r t := by
  have hε := acemogluGuerrieri_64_ne_one h64
  have hP : 0 < ρ + θ * (a₁ / (1 - E.α₁)) := by linarith
  obtain ⟨δ, hδ, H⟩ := proposition_20_11_local_existence hv h64 hθ hP htvc
  refine ⟨δ, hδ, fun K₀ L₀ A₁₀ A₂₀ pK pL pA pA2 h1 h2 => ?_⟩
  obtain ⟨ϕ₀, x, hx0, dx, px, -, hlim⟩ := H _ _ h1 h2
  have x1 : x 0 1 = E.chiOf K₀ L₀ A₁₀ := by rw [hx0]; rfl
  have x2 : x 0 2 = E.kappa hv K₀ L₀ A₁₀ A₂₀ := by rw [hx0]; rfl
  have dexp : ∀ X₀ g t : ℝ, HasDerivAt (fun s => X₀ * exp (g * s)) (g * (X₀ * exp (g * t))) t :=
    fun X₀ g t => (((hasDerivAt_id t).const_mul g).exp.const_mul X₀).congr_deriv (by
      simp only [id]; ring)
  have e0 : ∀ X₀ g : ℝ, X₀ * exp (g * 0) = X₀ := fun X₀ g => by simp
  set L : ℝ → ℝ := fun t => L₀ * exp (n * t) with hL
  set A₁ : ℝ → ℝ := fun t => A₁₀ * exp (a₁ * t) with hA₁
  set A₂ : ℝ → ℝ := fun t => A₂₀ * exp (a₂ * t) with hA₂
  have pL' : ∀ t, 0 < L t := fun t => by positivity
  have pA₁' : ∀ t, 0 < A₁ t := fun t => by positivity
  have pA₂' : ∀ t, 0 < A₂ t := fun t => by positivity
  obtain ⟨-, -, -, hrate, -, -, -, tvc⟩ := hlim (L := L) (A₁ := A₁) pL' pA₁' (fun t => dexp L₀ n t)
    (fun t => dexp A₁₀ a₁ t)
  have hK0 : x 0 1 * L 0 * A₁ 0 ^ (1 / (1 - E.α₁)) = K₀ := by
    rw [x1]
    simp only [hL, hA₁, e0]
    unfold AcemogluGuerrieri.chiOf
    have := (rpow_pos_of_pos pA (1 / (1 - E.α₁))).ne'
    field_simp
  obtain ⟨K₁, K₂, L₁, L₂, w, r, heq, hdet⟩ := exercise_20_16_3 (a₂ := a₂) (A₂ := A₂) hv hε
    (fun t _ => pL' t) (fun t _ => pA₁' t) (fun t _ => pA₂' t) (fun t _ => dexp L₀ n t)
    (fun t _ => dexp A₁₀ a₁ t) (fun t _ => dexp A₂₀ a₂ t) px dx (by
      rw [hK0, x2]; simp only [hL, hA₁, hA₂, e0]) tvc
  have hgc : Tendsto (logDeriv (fun t => x t 0 * A₁ t ^ (1 / (1 - E.α₁)))) atTop
      (𝓝 (a₁ / (1 - E.α₁))) := by
    refine hrate.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := (heq.c_pos t ht).ne'
    rw [logDeriv_apply, (heq.euler t ht).deriv, mul_div_assoc, div_self this, mul_one,
      (exercise_20_16_1 hv hε heq ht).2.2.2.1, hdet t ht]
  refine ⟨L, A₁, A₂, _, _, K₁, K₂, L₁, L₂, w, r, ⟨e0 _ _, e0 _ _, e0 _ _, hK0⟩, heq,
    acemogluGuerrieri_household_optimal hv hε hθ heq, proposition_20_11_halfline hv h64 hθ hg heq
      hgc, (acemogluGuerrieri_cgp_tendsto_restPoint hv h64 hθ hg heq hgc).2.2.2, ?_⟩
  intro L' A₁' A₂' K' c' K₁' K₂' L₁' L₂' w' r' h' i1 i2 i3 i4 t ht
  exact acemogluGuerrieri_equilibrium_unique hv hε hθ heq h' (i1.trans (e0 _ _).symm)
    (i2.trans (e0 _ _).symm) (i3.trans (e0 _ _).symm) (i4.trans hK0.symm) ht

/-- Proposition 20.11, existence, under the book's own condition (20.63) taken with strict
inequality (at equality the transversality condition fails, `equation_20_69_equality_fails`), with
`a₁ > 0`, `n ≥ 0` and `θ ≤ 1` or `ρ ≥ n` (needed: `equation_20_63_insufficient`): the hypotheses of
`proposition_20_11_existence` hold, so near the CGP an equilibrium with all the properties listed
there exists and is the only one from its initial state. Stated here: existence of the
equilibrium and its limits. -/
theorem proposition_20_11_existence_20_63 (hv : E.Valid) {n a₁ a₂ ρ θ : ℝ}
    (h64 : equation_20_64 E.ε a₁ a₂ E.α₁ E.α₂) (hθ : 0 < θ) (hn : 0 ≤ n) (ha₁ : 0 < a₁)
    (h63 : (1 - θ) * max (a₁ / (1 - E.α₁)) (a₂ / (1 - E.α₂)) < ρ - n) (hθρ : θ ≤ 1 ∨ n ≤ ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K₀ L₀ A₁₀ A₂₀ : ℝ, 0 < K₀ → 0 < L₀ → 0 < A₁₀ → 0 < A₂₀ →
      |E.chiOf K₀ L₀ A₁₀ - E.chiStar ρ θ a₁| < δ → |E.kappa hv K₀ L₀ A₁₀ A₂₀ - 1| < δ →
      ∃ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ,
        (L 0 = L₀ ∧ A₁ 0 = A₁₀ ∧ A₂ 0 = A₂₀ ∧ K 0 = K₀) ∧
        AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r ∧
        AcemogluGuerrieriCGPLimits E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ r := by
  have h1 : E.α₁ < 1 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have hG : 0 < a₁ / (1 - E.α₁) := div_pos ha₁ (by linarith)
  obtain ⟨δ, hδ, H⟩ := proposition_20_11_existence hv h64 hθ (by linarith)
    (equation_20_63_strict ha₁ h1 h63 hθρ).1
  refine ⟨δ, hδ, fun K₀ L₀ A₁₀ A₂₀ pK pL pA pA2 d1 d2 => ?_⟩
  obtain ⟨L, A₁, A₂, K, c, K₁, K₂, L₁, L₂, w, r, h0, heq, -, hlim, -⟩ :=
    H K₀ L₀ A₁₀ A₂₀ pK pL pA pA2 d1 d2
  exact ⟨L, A₁, A₂, K, c, K₁, K₂, L₁, L₂, w, r, h0, heq, hlim⟩

/-- The neighbourhood of initial states in `proposition_20_11_existence` is never empty: for every
`δ > 0` and every `L₀, A₁₀ > 0` there are `K₀, A₂₀ > 0` in it. -/
theorem acemogluGuerrieri_initial_states_near (hv : E.Valid) (hε : E.ε ≠ 1) {ρ θ a₁ δ L₀ A₁₀ : ℝ}
    (hP : 0 < ρ + θ * (a₁ / (1 - E.α₁))) (hδ : 0 < δ) (pL : 0 < L₀) (pA : 0 < A₁₀) :
    ∃ K₀ A₂₀ : ℝ, 0 < K₀ ∧ 0 < A₂₀ ∧ |E.chiOf K₀ L₀ A₁₀ - E.chiStar ρ θ a₁| < δ ∧
      |E.kappa hv K₀ L₀ A₁₀ A₂₀ - 1| < δ := by
  have pχ := acemogluGuerrieri_chiStar_pos hv hP
  have pp := rpow_pos_of_pos pA (1 / (1 - E.α₁))
  set κ₀ := 1 - min (δ / 2) (1 / 2) with hκ₀
  have m0 : 0 < min (δ / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  have m1 : min (δ / 2) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have m2 : min (δ / 2) (1 / 2 : ℝ) ≤ δ / 2 := min_le_left _ _
  obtain ⟨A₂₀, pA2, hk, -⟩ := acemogluGuerrieri_initial_states (E := E) (A₁ := A₁₀) (L := L₀)
    (K := E.chiStar ρ θ a₁ * (L₀ * A₁₀ ^ (1 / (1 - E.α₁)))) (κ₀ := κ₀) hv hε (by linarith)
    (by linarith)
  refine ⟨E.chiStar ρ θ a₁ * (L₀ * A₁₀ ^ (1 / (1 - E.α₁))), A₂₀, by positivity, pA2, ?_, ?_⟩
  · unfold AcemogluGuerrieri.chiOf
    rw [mul_div_assoc, div_self (by positivity), mul_one, sub_self, abs_zero]
    exact hδ
  · rw [hk, abs_lt]
    constructor <;> linarith

/-- A concrete economy with a constant growth path in the full sense of Proposition 20.11:
`α₁ = 1/3`, `α₂ = 2/3`, `γ = ε = 1/2`, `a₁ = a₂ = 1/10`, `n = 1/100`, `ρ = 1/20`, `θ = 1`, initial
labour and `A₁(0)` equal to `1`. An equilibrium exists whose rates are `g* = g_C* = g₁* = z₁* =
4/25`, `g_c* = 3/20`, `r* = 1/5`, `n₁* = 1/100` and `n₂* = −3/200`. -/
theorem proposition_20_11_instance :
    ∃ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ, L 0 = 1 ∧ A₁ 0 = 1 ∧
      AcemogluGuerrieriEquilibrium ⟨1 / 3, 2 / 3, 1 / 2, 1 / 2⟩ (1 / 100) (1 / 10) (1 / 10)
        (1 / 20) 1 L A₁ A₂ K c K₁ K₂ L₁ L₂ w r ∧
      AcemogluGuerrieriCGPLimits ⟨1 / 3, 2 / 3, 1 / 2, 1 / 2⟩ (1 / 100) (1 / 10) (1 / 10)
        (1 / 20) 1 L A₁ A₂ K c K₁ K₂ L₁ L₂ r ∧
      acemogluGuerrieri_GrowthRate K (4 / 25) ∧ acemogluGuerrieri_GrowthRate c (3 / 20) ∧
      Tendsto r atTop (𝓝 (1 / 5)) ∧ acemogluGuerrieri_GrowthRate L₂ (-(3 / 200)) := by
  have hv := acemogluGuerrieri_example_valid
  have h64 : equation_20_64 (1 / 2) (1 / 10) (1 / 10) (1 / 3) (2 / 3) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  obtain ⟨δ, hδ, H⟩ := proposition_20_11_existence hv (n := 1 / 100) (ρ := 1 / 20) (θ := 1) h64
    one_pos (by norm_num) (by norm_num)
  obtain ⟨K₀, A₂₀, pK, pA2, d1, d2⟩ := acemogluGuerrieri_initial_states_near (ρ := 1 / 20)
    (θ := 1) (a₁ := 1 / 10) hv (by norm_num) (by norm_num) hδ one_pos one_pos
  obtain ⟨L, A₁, A₂, K, c, K₁, K₂, L₁, L₂, w, r, ⟨i1, i2, -, -⟩, heq, -, hl, -⟩ :=
    H K₀ 1 1 A₂₀ pK one_pos one_pos pA2 d1 d2
  refine ⟨L, A₁, A₂, K, c, K₁, K₂, L₁, L₂, w, r, i1, i2, heq, hl, ?_, ?_, ?_, ?_⟩
  · convert hl.rate_K using 1; norm_num
  · convert hl.rate_c using 1; norm_num
  · convert hl.interest using 2; norm_num
  · convert hl.rate_L₂ using 1; norm_num

end AcemogluGuerrieriCGPEquilibrium

end Acemoglu.StructuralChange
