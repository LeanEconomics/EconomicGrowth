/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import MWGGeneralEquilibriumExamples.TwoByTwo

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
