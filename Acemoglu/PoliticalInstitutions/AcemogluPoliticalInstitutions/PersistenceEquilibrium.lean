/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalInstitutions.PersistenceModel

/-!
# Persistence of de facto power: Propositions 23.9–23.12 (Acemoglu, pp. 1076–1080)

Acemoglu, *Introduction to Modern Economic Growth*, Section 23.5.1, MS pp. 1076–1080, and
Exercises 23.16, 23.18 (MS p. 1094).

* Exercise 23.16 / Proposition 23.9: with the threshold `L̄` of (23.70)
  (`institutionsPersist_Lbar`, `equation_23_70`) and `L > L̄`, citizens never invest in a
  symmetric MPE in which the elite prefer nondemocracy (`ΔV^E ≥ 0`):
  `exercise_23_16_1`, `proposition_23_9`, `exercise_23_16_2`. The citizens' value
  difference is at most `Δw/(1 − β)` (`institutionsPersist_citizen_value_diff_le`).
* Necessary conditions in any symmetric MPE with `θ^C = 0` and `ΔV^E ≥ 0` under
  Condition 23.3: interior investments, (23.54)–(23.55), and both indices on the decreasing
  branch of `f` (`institutionsPersist_mpe_foc`).
* A sufficient set of conditions for a symmetric MPE (global optimality checked; the book's
  FOC + local SOC is not enough): `institutionsPersist_mpe_of_foc`.
* Proposition 23.10 (`φ^E_N = φ^E_D`): characterisation (23.56)–(23.57), (23.60), `p_D = p_N`
  (`proposition_23_10`), uniqueness among MPE with `ΔV^E ≥ 0` (`proposition_23_10_unique`),
  existence (`proposition_23_10_exists`), the weak Pareto ranking of the text
  (`institutionsPersist_pareto`), and a concrete instance with the logistic distribution and
  the book's factor prices (`proposition_23_10_instance`).
* Proposition 23.11 (`φ^E_N > φ^E_D`): `p_D < p_N`, both in `(0, 1)` (`proposition_23_11`);
  a concrete MPE with `φ^E_N > φ^E_D` (`proposition_23_11_instance`).
* Proposition 23.12 = Exercise 23.18 (absorbing democracy): `proposition_23_12`,
  `exercise_23_18`, with an extra no-large-deviation condition for the elite in democracy;
  a concrete instance with a shifted exponential distribution
  (`proposition_23_12_instance`).
-/

namespace Acemoglu.PoliticalInstitutions

open Set Filter Topology

section Threshold

/-- Acemoglu, (23.70), MS p. 1094: `L̄ = max{φ^C_D/φ^E_D, φ^C_N/φ^E_N} ·
(1 − λ(1 − δ)) / ((1 − β)(1 − λ)(1 − δ)) · M`. -/
noncomputable def institutionsPersist_Lbar (φCD φED φCN φEN β lam δ M : ℝ) : ℝ :=
  max (φCD / φED) (φCN / φEN) * ((1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ))) * M

/-- Acemoglu, (23.70), MS p. 1094: `L̄ ∈ (0, ∞)`, and `L > L̄` is equivalent to the citizens'
maximal gain from investing being below the elite's, `φ^C_s Δw < φ^E_s ΔR (1 − β)` in both
states, with the factor prices (23.36)–(23.39). (The exercise states `L ≥ L̄`; the strict
version is what the proof gives.) -/
theorem equation_23_70 {φCD φED φCN φEN β lam δ A L M : ℝ} (hφCD : 0 < φCD) (hφED : 0 < φED)
    (hφCN : 0 < φCN) (hφEN : 0 < φEN) (hβ : β < 1) (hlam0 : 0 ≤ lam) (hlam : lam < 1)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hA : 0 < A) (hM : 0 < M)
    (hL : institutionsPersist_Lbar φCD φED φCN φEN β lam δ M < L) :
    0 < institutionsPersist_Lbar φCD φED φCN φEN β lam δ M ∧
      φCN * (deFacto_wc A - deFacto_we lam δ A) <
        φEN * (deFacto_Re lam δ A L M - deFacto_Rc) * (1 - β) ∧
      φCD * (deFacto_wc A - deFacto_we lam δ A) <
        φED * (deFacto_Re lam δ A L M - deFacto_Rc) * (1 - β) := by
  have h1 : 0 < 1 - lam := by linarith
  have h2 : 0 < 1 - δ := by linarith
  have h3 : 0 < 1 - β := by linarith
  have hw : 0 < 1 - lam * (1 - δ) := by nlinarith
  have hK : 0 < (1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ)) := by positivity
  have hmax : 0 < max (φCD / φED) (φCN / φEN) := lt_max_of_lt_left (by positivity)
  have hD : 0 < (1 - β) * (1 - lam) * (1 - δ) := by positivity
  refine ⟨by unfold institutionsPersist_Lbar; positivity, ?_, ?_⟩
  · have hle : φCN / φEN * ((1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ))) * M < L :=
      lt_of_le_of_lt (by unfold institutionsPersist_Lbar; gcongr; exact le_max_right _ _) hL
    have hid : φCN / φEN * ((1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ))) * M *
        (φEN * ((1 - β) * (1 - lam) * (1 - δ))) = φCN * ((1 - lam * (1 - δ)) * M) := by
      field_simp
    have key : φCN * ((1 - lam * (1 - δ)) * M) < L * (φEN * ((1 - β) * (1 - lam) * (1 - δ))) := by
      rw [← hid]; exact mul_lt_mul_of_pos_right hle (by positivity)
    simp only [deFacto_wc, deFacto_we, deFacto_Re, deFacto_Rc, sub_zero]
    rw [show φEN * ((1 - lam) * (1 - δ) * A * L / M) * (1 - β) =
      (L * (φEN * ((1 - β) * (1 - lam) * (1 - δ)))) * A / M by ring]
    rw [lt_div_iff₀ hM]
    have : φCN * ((1 - lam * (1 - δ)) * A) * M = (φCN * ((1 - lam * (1 - δ)) * M)) * A := by ring
    rw [show A - lam * (1 - δ) * A = (1 - lam * (1 - δ)) * A by ring, this]
    exact mul_lt_mul_of_pos_right key hA
  · have hle : φCD / φED * ((1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ))) * M < L :=
      lt_of_le_of_lt (by unfold institutionsPersist_Lbar; gcongr; exact le_max_left _ _) hL
    have hid : φCD / φED * ((1 - lam * (1 - δ)) / ((1 - β) * (1 - lam) * (1 - δ))) * M *
        (φED * ((1 - β) * (1 - lam) * (1 - δ))) = φCD * ((1 - lam * (1 - δ)) * M) := by
      field_simp
    have key : φCD * ((1 - lam * (1 - δ)) * M) < L * (φED * ((1 - β) * (1 - lam) * (1 - δ))) := by
      rw [← hid]; exact mul_lt_mul_of_pos_right hle (by positivity)
    simp only [deFacto_wc, deFacto_we, deFacto_Re, deFacto_Rc, sub_zero]
    rw [show φED * ((1 - lam) * (1 - δ) * A * L / M) * (1 - β) =
      (L * (φED * ((1 - β) * (1 - lam) * (1 - δ)))) * A / M by ring]
    rw [lt_div_iff₀ hM]
    have : φCD * ((1 - lam * (1 - δ)) * A) * M = (φCD * ((1 - lam * (1 - δ)) * M)) * A := by ring
    rw [show A - lam * (1 - δ) * A = (1 - lam * (1 - δ)) * A by ring, this]
    exact mul_lt_mul_of_pos_right key hA

end Threshold

section CitizensDoNotInvest

theorem institutionsPersist_convex_le_max {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * a + (1 - p) * b ≤ max a b := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_left a b) hp0
  have h2 := mul_le_mul_of_nonneg_left (le_max_right a b) (by linarith : 0 ≤ 1 - p)
  nlinarith

theorem institutionsPersist_min_le_convex {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min a b ≤ p * a + (1 - p) * b := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left a b) hp0
  have h2 := mul_le_mul_of_nonneg_left (min_le_right a b) (by linarith : 0 ≤ 1 - p)
  nlinarith

/-- In any symmetric MPE the citizens' value difference satisfies
`ΔV^C = V^C(D) − V^C(N) ≤ Δw/(1 − β)` (the bound behind (23.70)). -/
theorem institutionsPersist_citizen_value_diff_le (E : PersistenceEconomy)
    {θEN θED θCN θCD VN VD UN UD : ℝ} (h : IsSymmetricMPEWith E θEN θED θCN θCD VN VD UN UD)
    (hF01 : ∀ x, 0 ≤ E.F x ∧ E.F x ≤ 1) (hβ0 : 0 ≤ E.β) (hβ1 : E.β < 1) (hw : E.we ≤ E.wc) :
    (UD - UN) * (1 - E.β) ≤ E.wc - E.we := by
  obtain ⟨-, -, hθCN, hθCD, -, -, hUN, hUD, -, -, hoCN, hoCD⟩ := h
  set hi := E.we + E.β * UN
  set lo := E.wc + E.β * UD
  -- upper bound on both values
  have hup : ∀ x θ, 0 ≤ θ → deFacto_stagePayoff E.F x θ hi lo ≤ E.wc + E.β * max UN UD := by
    intro x θ hθ
    unfold deFacto_stagePayoff
    have := institutionsPersist_convex_le_max (a := hi) (b := lo) (hF01 x).1 (hF01 x).2
    have hhi : hi ≤ E.wc + E.β * max UN UD := by
      have := mul_le_mul_of_nonneg_left (le_max_left UN UD) hβ0; simp only [hi]; linarith
    have hlo : lo ≤ E.wc + E.β * max UN UD := by
      have := mul_le_mul_of_nonneg_left (le_max_right UN UD) hβ0; simp only [lo]; linarith
    have : max hi lo ≤ E.wc + E.β * max UN UD := max_le hhi hlo
    linarith
  have hmax : max UN UD ≤ E.wc + E.β * max UN UD :=
    max_le (hUN.le.trans (hup _ _ hθCN)) (hUD.le.trans (hup _ _ hθCD))
  -- lower bound on both values (deviate to zero investment)
  have hdown : ∀ x, E.we + E.β * min UN UD ≤ deFacto_stagePayoff E.F x 0 hi lo := by
    intro x
    unfold deFacto_stagePayoff
    have := institutionsPersist_min_le_convex (a := hi) (b := lo) (hF01 x).1 (hF01 x).2
    have hhi : E.we + E.β * min UN UD ≤ hi := by
      have := mul_le_mul_of_nonneg_left (min_le_left UN UD) hβ0; simp only [hi]; linarith
    have hlo : E.we + E.β * min UN UD ≤ lo := by
      have := mul_le_mul_of_nonneg_left (min_le_right UN UD) hβ0; simp only [lo]; linarith
    have : E.we + E.β * min UN UD ≤ min hi lo := le_min hhi hlo
    linarith
  have hmin : E.we + E.β * min UN UD ≤ min UN UD :=
    le_min (le_trans (hdown _) (hoCN 0 le_rfl)) (le_trans (hdown _) (hoCD 0 le_rfl))
  have h1 : UD ≤ max UN UD := le_max_right _ _
  have h2 : min UN UD ≤ UN := min_le_left _ _
  nlinarith

/-- Acemoglu, Exercise 23.16(1), MS p. 1094: if `φ^C_s Δw < φ^E_s ΔR (1 − β)` in both
states (i.e. `L > L̄`, `equation_23_70`), any symmetric MPE in which the elite weakly prefer
nondemocracy (`ΔV^E = V^E(N) − V^E(D) ≥ 0`, used implicitly by the book) has
`θ^C_D = θ^C_N = 0`. -/
theorem exercise_23_16_1 (E : PersistenceEconomy) {θEN θED θCN θCD VN VD UN UD : ℝ}
    (h : IsSymmetricMPEWith E θEN θED θCN θCD VN VD UN UD)
    (hF : ∀ x, HasDerivAt E.F (E.f x) x) (hf0 : ∀ x, 0 ≤ E.f x)
    (hF01 : ∀ x, 0 ≤ E.F x ∧ E.F x ≤ 1) (hβ0 : 0 ≤ E.β) (hβ1 : E.β < 1) (hw : E.we ≤ E.wc)
    (hφEN : 0 < E.φEN) (hφED : 0 < E.φED) (hφCN : 0 < E.φCN) (hφCD : 0 < E.φCD)
    (hΔV : 0 ≤ VN - VD)
    (hN : E.φCN * (E.wc - E.we) < E.φEN * (E.Re - E.Rc) * (1 - E.β))
    (hD : E.φCD * (E.wc - E.we) < E.φED * (E.Re - E.Rc) * (1 - E.β)) :
    θCN = 0 ∧ θCD = 0 := by
  have hdiff := institutionsPersist_citizen_value_diff_le E h hF01 hβ0 hβ1 hw
  obtain ⟨hθEN, hθED, hθCN, hθCD, hVN, hVD, hUN, hUD, hoEN, hoED, hoCN, hoCD⟩ := h
  have hBE : E.Re - E.Rc ≤ (E.Re - E.Rc) + E.β * (VN - VD) := by nlinarith
  have h1β : 0 < 1 - E.β := by linarith
  constructor
  · by_contra hne
    have hpos : 0 < θCN := lt_of_le_of_ne hθCN (Ne.symm hne)
    -- citizen: interior FOC
    have hc := deFacto_deriv_eq_zero_of_max hpos (fun t ht => by rw [← hUN]; exact hoCN t ht)
      (equation_23_48 E θEN θCN UN UD θCN (hF _))
    -- elite: FOC with complementary slackness
    have he := deFacto_deriv_nonpos_of_max hθEN (fun t ht => by rw [← hVN]; exact hoEN t ht)
      (equation_23_45 E θEN θCN VN VD θEN (hF _))
    rw [deFacto_citizenIndexN_self] at hc
    rw [deFacto_eliteIndexN_self] at he
    set x := E.φEN * E.M * θEN - E.φCN * E.L * θCN
    have hfx : 0 < E.f x := by
      rcases (hf0 x).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero, zero_mul] at hc; linarith
    have key : E.φEN * ((E.Re - E.Rc) + E.β * (VN - VD)) ≤
        E.φCN * ((E.wc - E.we) + E.β * (UD - UN)) := by
      have : E.f x * (E.φEN * ((E.Re - E.Rc) + E.β * (VN - VD))) ≤
          E.f x * (E.φCN * ((E.wc - E.we) + E.β * (UD - UN))) := by
        have e1 : E.f x * (E.φEN * ((E.Re - E.Rc) + E.β * (VN - VD))) =
            E.φEN * E.f x * ((E.Re - E.Rc) + E.β * (VN - VD)) := by ring
        have e2 : E.f x * (E.φCN * ((E.wc - E.we) + E.β * (UD - UN))) =
            E.φCN * E.f x * ((E.wc - E.we) + E.β * (UD - UN)) := by ring
        rw [e1, e2]; linarith
      exact le_of_mul_le_mul_left this hfx
    have hBC : ((E.wc - E.we) + E.β * (UD - UN)) * (1 - E.β) ≤ E.wc - E.we := by nlinarith
    have : E.φEN * (E.Re - E.Rc) * (1 - E.β) ≤ E.φCN * (E.wc - E.we) := by
      have h1 : E.φEN * (E.Re - E.Rc) * (1 - E.β) ≤
          E.φEN * ((E.Re - E.Rc) + E.β * (VN - VD)) * (1 - E.β) := by
        apply mul_le_mul_of_nonneg_right _ h1β.le
        exact mul_le_mul_of_nonneg_left hBE hφEN.le
      have h2 := mul_le_mul_of_nonneg_right key h1β.le
      have h3 := mul_le_mul_of_nonneg_left hBC hφCN.le
      nlinarith
    linarith
  · by_contra hne
    have hpos : 0 < θCD := lt_of_le_of_ne hθCD (Ne.symm hne)
    have hxC : ∀ s, deFacto_citizenIndexD E θED θCD s =
        (E.φED * E.M * θED - E.φCD * ((E.L - 1) * θCD) - E.η) + (-E.φCD) * s := fun s => by
      unfold deFacto_citizenIndexD; ring
    have hxE : ∀ s, deFacto_eliteIndexD E θED θCD s =
        (E.φED * ((E.M - 1) * θED) - E.φCD * E.L * θCD - E.η) + E.φED * s := fun s => by
      unfold deFacto_eliteIndexD; ring
    have hc := deFacto_deriv_eq_zero_of_max hpos (fun t ht => by rw [← hUD]; exact hoCD t ht)
      (deFacto_hasDerivAt_payoff (x := deFacto_citizenIndexD E θED θCD) (t := θCD)
        (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD) hxC (hF _))
    have he := deFacto_deriv_nonpos_of_max hθED (fun t ht => by rw [← hVD]; exact hoED t ht)
      (deFacto_hasDerivAt_payoff (x := deFacto_eliteIndexD E θED θCD) (t := θED)
        (hi := E.Re + E.β * VN) (lo := E.Rc + E.β * VD) hxE (hF _))
    rw [deFacto_citizenIndexD_self] at hc
    rw [deFacto_eliteIndexD_self] at he
    set x := E.φED * E.M * θED - E.φCD * E.L * θCD - E.η
    have hfx : 0 < E.f x := by
      rcases (hf0 x).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero, zero_mul] at hc; linarith
    have key : E.φED * ((E.Re - E.Rc) + E.β * (VN - VD)) ≤
        E.φCD * ((E.wc - E.we) + E.β * (UD - UN)) := by
      have : E.f x * (E.φED * ((E.Re - E.Rc) + E.β * (VN - VD))) ≤
          E.f x * (E.φCD * ((E.wc - E.we) + E.β * (UD - UN))) := by
        have e1 : E.f x * (E.φED * ((E.Re - E.Rc) + E.β * (VN - VD))) =
            E.φED * E.f x * ((E.Re - E.Rc) + E.β * (VN - VD)) := by ring
        have e2 : E.f x * (E.φCD * ((E.wc - E.we) + E.β * (UD - UN))) =
            E.φCD * E.f x * ((E.wc - E.we) + E.β * (UD - UN)) := by ring
        rw [e1, e2]; linarith
      exact le_of_mul_le_mul_left this hfx
    have hBC : ((E.wc - E.we) + E.β * (UD - UN)) * (1 - E.β) ≤ E.wc - E.we := by nlinarith
    have : E.φED * (E.Re - E.Rc) * (1 - E.β) ≤ E.φCD * (E.wc - E.we) := by
      have h1 : E.φED * (E.Re - E.Rc) * (1 - E.β) ≤
          E.φED * ((E.Re - E.Rc) + E.β * (VN - VD)) * (1 - E.β) := by
        apply mul_le_mul_of_nonneg_right _ h1β.le
        exact mul_le_mul_of_nonneg_left hBE hφED.le
      have h2 := mul_le_mul_of_nonneg_right key h1β.le
      have h3 := mul_le_mul_of_nonneg_left hBC hφCD.le
      nlinarith
    linarith

/-- Acemoglu, Proposition 23.9, MS p. 1076, with the book's factor prices (23.34)–(23.37) and
`L > L̄` of (23.70) in place of "`L >> M`": any symmetric MPE with `ΔV^E ≥ 0` has
`θ^C_D = θ^C_N = 0`. -/
theorem proposition_23_9 (E : PersistenceEconomy) {lam δ A : ℝ} {θEN θED θCN θCD VN VD UN UD : ℝ}
    (h : IsSymmetricMPEWith E θEN θED θCN θCD VN VD UN UD)
    (hRe : E.Re = deFacto_Re lam δ A E.L E.M) (hRc : E.Rc = deFacto_Rc)
    (hwe : E.we = deFacto_we lam δ A) (hwc : E.wc = deFacto_wc A)
    (hF : ∀ x, HasDerivAt E.F (E.f x) x) (hf0 : ∀ x, 0 ≤ E.f x)
    (hF01 : ∀ x, 0 ≤ E.F x ∧ E.F x ≤ 1) (hβ0 : 0 ≤ E.β) (hβ1 : E.β < 1)
    (hφEN : 0 < E.φEN) (hφED : 0 < E.φED) (hφCN : 0 < E.φCN) (hφCD : 0 < E.φCD)
    (hlam0 : 0 ≤ lam) (hlam : lam < 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hA : 0 < A) (hM : 0 < E.M)
    (hL : institutionsPersist_Lbar E.φCD E.φED E.φCN E.φEN E.β lam δ E.M < E.L)
    (hΔV : 0 ≤ VN - VD) : θCN = 0 ∧ θCD = 0 := by
  obtain ⟨-, hN, hD⟩ := equation_23_70 hφCD hφED hφCN hφEN hβ1 hlam0 hlam hδ0 hδ hA hM hL
  have hw := (equation_23_39 hlam0 hlam hδ0 hA).2
  rw [← hRe, ← hRc, ← hwe, ← hwc] at *
  exact exercise_23_16_1 E h hF hf0 hF01 hβ0 hβ1 (by linarith) hφEN hφED hφCN hφCD hΔV hN hD

/-- Acemoglu, Exercise 23.16(2), MS p. 1094: Proposition 23.9 from part (1). -/
theorem exercise_23_16_2 (E : PersistenceEconomy) {lam δ A : ℝ} {θEN θED θCN θCD VN VD UN UD : ℝ}
    (h : IsSymmetricMPEWith E θEN θED θCN θCD VN VD UN UD)
    (hRe : E.Re = deFacto_Re lam δ A E.L E.M) (hRc : E.Rc = deFacto_Rc)
    (hwe : E.we = deFacto_we lam δ A) (hwc : E.wc = deFacto_wc A)
    (hF : ∀ x, HasDerivAt E.F (E.f x) x) (hf0 : ∀ x, 0 ≤ E.f x)
    (hF01 : ∀ x, 0 ≤ E.F x ∧ E.F x ≤ 1) (hβ0 : 0 ≤ E.β) (hβ1 : E.β < 1)
    (hφEN : 0 < E.φEN) (hφED : 0 < E.φED) (hφCN : 0 < E.φCN) (hφCD : 0 < E.φCD)
    (hlam0 : 0 ≤ lam) (hlam : lam < 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hA : 0 < A) (hM : 0 < E.M)
    (hL : institutionsPersist_Lbar E.φCD E.φED E.φCN E.φEN E.β lam δ E.M < E.L)
    (hΔV : 0 ≤ VN - VD) : θCN = 0 ∧ θCD = 0 :=
  proposition_23_9 E h hRe hRc hwe hwc hF hf0 hF01 hβ0 hβ1 hφEN hφED hφCN hφCD hlam0 hlam hδ0
    hδ hA hM hL hΔV

end CitizensDoNotInvest

section Characterisation

/-- `F` is strictly increasing on its support (from `F' = f > 0`). -/
theorem deFacto_F_strictMonoOn {F f : ℝ → ℝ} {ωlo : ℝ} (hF : ∀ x, ωlo < x → HasDerivAt F (f x) x)
    (hf : ∀ x, ωlo < x → 0 < f x) : StrictMonoOn F (Ioi ωlo) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi ωlo)
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
  · intro x hx; rw [interior_Ioi] at hx; exact (hF x hx).hasDerivWithinAt
  · intro x hx; rw [interior_Ioi] at hx; exact hf x hx

/-- Acemoglu, Propositions 23.10–23.11 (common part of the proofs), MS pp. 1077–1079: in any
symmetric MPE with `θ^C = 0` in which the elite weakly prefer nondemocracy (`ΔV^E ≥ 0`),
Condition 23.3 forces interior investments `θ^E_N, θ^E_D > 0`, the FOCs (23.54)–(23.55) hold
with equality, and both indices lie on the decreasing branch of `f` (the second-order
condition). The hypothesis `ΔV^E ≥ 0` is used by the book without proof; without it
Condition 23.3 does not exclude corner equilibria. -/
theorem institutionsPersist_mpe_foc (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN) (hφD : 0 < E.φED)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    0 < θEN ∧ 0 < θED ∧
      E.φEN * E.f (E.φEN * E.M * θEN) * ((E.Re - E.Rc) + E.β * (VN - VD)) = 1 ∧
      E.φED * E.f (E.φED * E.M * θED - E.η) * ((E.Re - E.Rc) + E.β * (VN - VD)) = 1 ∧
      ωs ≤ E.φEN * E.M * θEN ∧ ωs ≤ E.φED * E.M * θED - E.η := by
  obtain ⟨hF, hfpos, -, -, hmono, -, -⟩ := hshape
  obtain ⟨hθEN, hθED, -, -, hVN, hVD, -, -, hoEN, hoED, -, -⟩ := h
  set B := (E.Re - E.Rc) + E.β * (VN - VD) with hBdef
  have hBR : E.Re - E.Rc ≤ B := by nlinarith
  have hB0 : 0 < B := by linarith
  have hB : (E.Re + E.β * VN) - (E.Rc + E.β * VD) = B := by rw [hBdef]; ring
  have hωlo0 : ωlo < 0 := by linarith
  -- state N
  have hxN : ∀ t, deFacto_eliteIndexN E θEN 0 t = E.φEN * ((E.M - 1) * θEN) + E.φEN * t :=
    fun t => by unfold deFacto_eliteIndexN; ring
  have hxNge : ∀ t, 0 ≤ t → 0 ≤ deFacto_eliteIndexN E θEN 0 t := fun t ht => by
    rw [hxN]; have : 0 ≤ (E.M - 1) * θEN := mul_nonneg (by linarith) hθEN; positivity
  have hmaxN : ∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexN E θEN 0 t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ deFacto_stagePayoff E.F
      (deFacto_eliteIndexN E θEN 0 θEN) θEN (E.Re + E.β * VN) (E.Rc + E.β * VD) :=
    fun t ht => by rw [← hVN]; exact hoEN t ht
  have hderN : ∀ t, 0 ≤ t → HasDerivAt (fun s => deFacto_stagePayoff E.F
      (deFacto_eliteIndexN E θEN 0 s) s (E.Re + E.β * VN) (E.Rc + E.β * VD))
      (-1 + E.φEN * E.f (deFacto_eliteIndexN E θEN 0 t) * B) t := fun t ht => by
    have := deFacto_hasDerivAt_payoff (x := deFacto_eliteIndexN E θEN 0) (t := t)
      (hi := E.Re + E.β * VN) (lo := E.Rc + E.β * VD) hxN
      (hF _ (lt_of_lt_of_le hωlo0 (hxNge t ht)))
    rwa [hB] at this
  have hθENpos : 0 < θEN := by
    rcases hθEN.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have hd := deFacto_deriv_nonpos_of_max (le_refl 0) hmaxN (hderN 0 le_rfl)
      rw [hxN] at hd
      simp only [mul_zero, add_zero] at hd
      have := mul_le_mul_of_nonneg_left hBR (le_of_lt (mul_pos hφN (hfpos 0 hωlo0)))
      linarith
  have hfocN : E.φEN * E.f (deFacto_eliteIndexN E θEN 0 θEN) * B = 1 := by
    have := deFacto_deriv_eq_zero_of_max hθENpos hmaxN (hderN θEN hθEN); linarith
  have hselfN : deFacto_eliteIndexN E θEN 0 θEN = E.φEN * E.M * θEN := by
    unfold deFacto_eliteIndexN; ring
  have hbrN := deFacto_on_decreasing_branch hxN hφN hB hB0 hθEN hmaxN hF
    (lt_of_lt_of_le hωlo0 (hxNge θEN hθEN)) hfocN hmono
  -- state D
  have hxD : ∀ t, deFacto_eliteIndexD E θED 0 t =
      (E.φED * ((E.M - 1) * θED) - E.η) + E.φED * t :=
    fun t => by unfold deFacto_eliteIndexD; ring
  have hxDge : ∀ t, 0 ≤ t → -E.η ≤ deFacto_eliteIndexD E θED 0 t := fun t ht => by
    rw [hxD]; have : 0 ≤ (E.M - 1) * θED := mul_nonneg (by linarith) hθED
    have : 0 ≤ E.φED * ((E.M - 1) * θED) := by positivity
    have : 0 ≤ E.φED * t := by positivity
    linarith
  have hmaxD : ∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexD E θED 0 t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ deFacto_stagePayoff E.F
      (deFacto_eliteIndexD E θED 0 θED) θED (E.Re + E.β * VN) (E.Rc + E.β * VD) :=
    fun t ht => by rw [← hVD]; exact hoED t ht
  have hderD : ∀ t, 0 ≤ t → HasDerivAt (fun s => deFacto_stagePayoff E.F
      (deFacto_eliteIndexD E θED 0 s) s (E.Re + E.β * VN) (E.Rc + E.β * VD))
      (-1 + E.φED * E.f (deFacto_eliteIndexD E θED 0 t) * B) t := fun t ht => by
    have := deFacto_hasDerivAt_payoff (x := deFacto_eliteIndexD E θED 0) (t := t)
      (hi := E.Re + E.β * VN) (lo := E.Rc + E.β * VD) hxD
      (hF _ (lt_of_lt_of_le hωη (hxDge t ht)))
    rwa [hB] at this
  have hθEDpos : 0 < θED := by
    rcases hθED.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have hd := deFacto_deriv_nonpos_of_max (le_refl 0) hmaxD (hderD 0 le_rfl)
      rw [hxD] at hd
      simp only [mul_zero, add_zero, zero_sub] at hd
      have := mul_le_mul_of_nonneg_left hBR (le_of_lt (mul_pos hφD (hfpos _ hωη)))
      linarith
  have hfocD : E.φED * E.f (deFacto_eliteIndexD E θED 0 θED) * B = 1 := by
    have := deFacto_deriv_eq_zero_of_max hθEDpos hmaxD (hderD θED hθED); linarith
  have hselfD : deFacto_eliteIndexD E θED 0 θED = E.φED * E.M * θED - E.η := by
    unfold deFacto_eliteIndexD; ring
  have hbrD := deFacto_on_decreasing_branch hxD hφD hB hB0 hθED hmaxD hF
    (lt_of_lt_of_le hωη (hxDge θED hθED)) hfocD hmono
  rw [hselfN] at hfocN hbrN
  rw [hselfD] at hfocD hbrD
  exact ⟨hθENpos, hθEDpos, hfocN, hfocD, hbrN, hbrD⟩

/-- The elite's value difference in a symmetric MPE with `θ^C = 0`:
`ΔV^E = θ^E_D − θ^E_N + (p_N − p_D)(ΔR + βΔV^E)` (from (23.44) and (23.49)). -/
theorem institutionsPersist_deltaV (E : PersistenceEconomy) {θEN θED VN VD UN UD : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD) :
    VN - VD = θED - θEN + (E.F (E.φEN * E.M * θEN) - E.F (E.φED * E.M * θED - E.η)) *
      ((E.Re - E.Rc) + E.β * (VN - VD)) := by
  obtain ⟨-, -, -, -, hVN, hVD, -⟩ := h
  have := deFacto_value_diff hVN hVD
  rw [deFacto_eliteIndexN_self, deFacto_eliteIndexD_self] at this
  simp only [mul_zero, sub_zero] at this
  linear_combination this

end Characterisation

section Proposition10

/-- Acemoglu, Proposition 23.10 and (23.56)–(23.57), (23.60), MS pp. 1077–1080: with
`φ^E_N = φ^E_D = φ`, in any symmetric MPE with `θ^C = 0` and `ΔV^E ≥ 0` (Condition 23.3,
shape assumptions on `F`): `θ^E_D = θ^E_N + η/(φM)`, `p_D = p_N ∈ (0, 1)`, and
`ΔV^E = η/(φM)`. -/
theorem proposition_23_10 (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    θED = θEN + E.η / (E.φEN * E.M) ∧
      E.F (E.φEN * E.M * θEN) = E.F (E.φED * E.M * θED - E.η) ∧
      0 < E.F (E.φEN * E.M * θEN) ∧ E.F (E.φEN * E.M * θEN) < 1 ∧
      VN - VD = E.η / (E.φEN * E.M) := by
  have hφD : 0 < E.φED := hφ ▸ hφN
  obtain ⟨hθN, hθD, hfocN, hfocD, hbrN, hbrD⟩ :=
    institutionsPersist_mpe_foc E h hshape hωη hη hM hφN hφD hβ hR hΔV hcondN hcondD
  have hdv := institutionsPersist_deltaV E h
  obtain ⟨-, -, hFb, -, -, hanti, -⟩ := hshape
  set B := (E.Re - E.Rc) + E.β * (VN - VD)
  rw [← hφ] at hfocD hbrD hdv
  have hfeq : E.f (E.φEN * E.M * θEN) = E.f (E.φEN * E.M * θED - E.η) := by
    have hB : B ≠ 0 := by intro h0; rw [h0, mul_zero] at hfocN; exact one_ne_zero hfocN.symm
    have : E.φEN * B ≠ 0 := mul_ne_zero hφN.ne' hB
    have h1 : E.φEN * B * E.f (E.φEN * E.M * θEN) = E.φEN * B * E.f (E.φEN * E.M * θED - E.η) := by
      linarith
    exact mul_left_cancel₀ this h1
  have hxeq : E.φEN * E.M * θEN = E.φEN * E.M * θED - E.η :=
    hanti.injOn (mem_Ici.2 hbrN) (mem_Ici.2 hbrD) hfeq
  have hφM : 0 < E.φEN * E.M := by positivity
  have hθ : θED = θEN + E.η / (E.φEN * E.M) := by
    field_simp; linarith
  have hωlo0 : ωlo < 0 := by linarith
  have hx : ωlo < E.φEN * E.M * θEN := by
    have : 0 < E.φEN * E.M * θEN := by positivity
    linarith
  refine ⟨hθ, by rw [← hφ, hxeq], (hFb _ hx).1, (hFb _ hx).2, ?_⟩
  rw [hdv, ← hxeq, sub_self, zero_mul, add_zero, hθ]; ring

/-- Acemoglu, Proposition 23.10 (uniqueness), MS p. 1077: two symmetric MPE with `θ^C = 0` and
`ΔV^E ≥ 0` have the same elite investments. (Without `ΔV^E ≥ 0` the book's uniqueness
argument does not go through; see the notes.) -/
theorem proposition_23_10_unique (E : PersistenceEconomy)
    {θEN θED VN VD UN UD θEN' θED' VN' VD' UN' UD' ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (h' : IsSymmetricMPEWith E θEN' θED' 0 0 VN' VD' UN' UD')
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD) (hΔV' : 0 ≤ VN' - VD')
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    θEN = θEN' ∧ θED = θED' := by
  have hφD : 0 < E.φED := hφ ▸ hφN
  obtain ⟨hθ1, -, -, -, hdv1⟩ :=
    proposition_23_10 E h hshape hφ hωη hη hM hφN hβ hR hΔV hcondN hcondD
  obtain ⟨hθ2, -, -, -, hdv2⟩ :=
    proposition_23_10 E h' hshape hφ hωη hη hM hφN hβ hR hΔV' hcondN hcondD
  obtain ⟨hp1, -, hfoc1, -, hbr1, -⟩ :=
    institutionsPersist_mpe_foc E h hshape hωη hη hM hφN hφD hβ hR hΔV hcondN hcondD
  obtain ⟨hp2, -, hfoc2, -, hbr2, -⟩ :=
    institutionsPersist_mpe_foc E h' hshape hωη hη hM hφN hφD hβ hR hΔV' hcondN hcondD
  obtain ⟨-, -, -, -, -, hanti, -⟩ := hshape
  rw [hdv1] at hfoc1
  rw [hdv2] at hfoc2
  set B := (E.Re - E.Rc) + E.β * (E.η / (E.φEN * E.M))
  have hB : E.φEN * B ≠ 0 := by
    intro h0
    have e : E.φEN * E.f (E.φEN * E.M * θEN) * B = E.f (E.φEN * E.M * θEN) * (E.φEN * B) := by
      ring
    rw [e, h0, mul_zero] at hfoc1; exact one_ne_zero hfoc1.symm
  have hfeq : E.f (E.φEN * E.M * θEN) = E.f (E.φEN * E.M * θEN') := by
    have h1 : E.φEN * B * E.f (E.φEN * E.M * θEN) = E.φEN * B * E.f (E.φEN * E.M * θEN') := by
      linarith
    exact mul_left_cancel₀ hB h1
  have hx := hanti.injOn (mem_Ici.2 hbr1) (mem_Ici.2 hbr2) hfeq
  have hφM : E.φEN * E.M ≠ 0 := by positivity
  have hN : θEN = θEN' := by
    have := mul_left_cancel₀ hφM hx
    exact this
  exact ⟨hN, by rw [hθ1, hθ2, hN]⟩

end Proposition10

section Sufficiency

/-- A sufficient set of conditions for a symmetric MPE with `θ^C = 0` (any `φ^E_N, φ^E_D`):
the elite FOCs (23.54)–(23.55) at indices `x_N = φ^E_N Mθ^E_N`, `x_D = φ^E_D Mθ^E_D − η` on the
decreasing branch of `f`, marginal benefit at least one at the deviation points `0` and `−η`,
the fixed point `B = ΔR + βΔV^E` for the continuation benefit, and the citizens' global
no-investment condition `φ^C_s · fbar · B^C ≤ 1` with `B^C = Δw/(1 − β(p_N − p_D))`. The
values are given explicitly by the linear Bellman system. -/
theorem institutionsPersist_mpe_of_foc (E : PersistenceEconomy) {xN xD B BC fbar ωlo ωs : ℝ}
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs)
    (hβ1 : E.β < 1) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN) (hφD : 0 < E.φED)
    (hφCN : 0 ≤ E.φCN) (hφCD : 0 ≤ E.φCD) (hωlo0 : ωlo < 0) (hωη : ωlo < -E.η)
    (hxN0 : 0 ≤ xN) (hxD : -E.η ≤ xD)
    (hfocN : E.φEN * E.f xN * B = 1) (hfocD : E.φED * E.f xD * B = 1)
    (hbrN : ωs ≤ xN) (hbrD : ωs ≤ xD)
    (h0 : 1 ≤ E.φEN * E.f 0 * B) (hη' : 1 ≤ E.φED * E.f (-E.η) * B)
    (hBfix : B = (E.Re - E.Rc) + E.β * ((xD + E.η) / (E.φED * E.M) - xN / (E.φEN * E.M) +
      (E.F xN - E.F xD) * B))
    (hBC : BC * (1 - E.β * (E.F xN - E.F xD)) = E.wc - E.we) (hBC0 : 0 ≤ BC)
    (hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z))
    (hcitN : E.φCN * fbar * BC ≤ 1) (hcitD : E.φCD * fbar * BC ≤ 1) :
    ∃ VN VD UN UD, IsSymmetricMPEWith E (xN / (E.φEN * E.M)) ((xD + E.η) / (E.φED * E.M)) 0 0
      VN VD UN UD ∧ VN - VD = (xD + E.η) / (E.φED * E.M) - xN / (E.φEN * E.M) +
        (E.F xN - E.F xD) * B ∧ UD - UN = (E.F xN - E.F xD) * BC := by
  obtain ⟨hF, hfpos, -, -, hmono, hanti, -⟩ := hshape
  have hM0 : 0 < E.M := by linarith
  obtain ⟨θN, hθN⟩ : ∃ v, v = xN / (E.φEN * E.M) := ⟨_, rfl⟩
  obtain ⟨θD, hθD⟩ : ∃ v, v = (xD + E.η) / (E.φED * E.M) := ⟨_, rfl⟩
  obtain ⟨pN, hpN⟩ : ∃ v, v = E.F xN := ⟨_, rfl⟩
  obtain ⟨pD, hpD⟩ : ∃ v, v = E.F xD := ⟨_, rfl⟩
  obtain ⟨ΔV, hΔV⟩ : ∃ v, v = θD - θN + (pN - pD) * B := ⟨_, rfl⟩
  have hβ1' : 0 < 1 - E.β := by linarith
  obtain ⟨VD, hVDdef⟩ : ∃ v, v = (-θD + pD * E.Re + (1 - pD) * E.Rc + E.β * pD * ΔV) / (1 - E.β) :=
    ⟨_, rfl⟩
  obtain ⟨VN, hVNdef⟩ : ∃ v, v = VD + ΔV := ⟨_, rfl⟩
  obtain ⟨UD, hUDdef⟩ : ∃ v, v = (E.wc - pD * BC) / (1 - E.β) := ⟨_, rfl⟩
  obtain ⟨UN, hUNdef⟩ : ∃ v, v = UD - (pN - pD) * BC := ⟨_, rfl⟩
  rw [← hθN, ← hθD, ← hpN, ← hpD]
  rw [← hθN, ← hθD, ← hpN, ← hpD, ← hΔV] at hBfix
  rw [← hpN, ← hpD] at hBC
  have hVD1 : (1 - E.β) * VD = -θD + pD * E.Re + (1 - pD) * E.Rc + E.β * pD * ΔV := by
    rw [hVDdef]; field_simp
  have hUD1 : (1 - E.β) * UD = E.wc - pD * BC := by rw [hUDdef]; field_simp
  have hθN0 : 0 ≤ θN := by rw [hθN]; positivity
  have hθD0 : 0 ≤ θD := by rw [hθD]; exact div_nonneg (by linarith) (by positivity)
  have hselfN : E.φEN * E.M * θN = xN := by rw [hθN]; field_simp
  have hselfD : E.φED * E.M * θD - E.η = xD := by rw [hθD]; field_simp; ring
  have hBpos : 0 < B := by
    by_contra hneg
    have : E.φEN * E.f xN * B ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hφN (hfpos xN (by linarith))).le (not_lt.1 hneg)
    linarith
  have hB : (E.Re + E.β * VN) - (E.Rc + E.β * VD) = B := by
    rw [hVNdef]; linear_combination -hBfix
  -- elite, state N
  have hxN' : ∀ t, deFacto_eliteIndexN E θN 0 t = E.φEN * ((E.M - 1) * θN) + E.φEN * t :=
    fun t => by unfold deFacto_eliteIndexN; ring
  have ha0 : 0 ≤ E.φEN * ((E.M - 1) * θN) := by
    have := mul_nonneg (by linarith : 0 ≤ E.M - 1) hθN0; positivity
  have hxtN : deFacto_eliteIndexN E θN 0 θN = xN := by
    unfold deFacto_eliteIndexN; rw [← hselfN]; ring
  have hVNeq : VN = deFacto_stagePayoff E.F (deFacto_eliteIndexN E θN 0 θN) θN
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxtN]; unfold deFacto_stagePayoff; rw [← hpN]
    linear_combination (1 - E.β * pN) * hVNdef + hVD1 + hΔV + (pN - pD) * hBfix
  have hoEN := deFacto_elite_global_max hxN' hφN hB hθN0 (fun y hy => hF y (by linarith))
    (fun y hy1 hy2 => by
      rw [hxtN] at hy2
      have hm := deFacto_singlePeaked_ge_min hmono hanti hωlo0 (le_trans ha0 hy1) hy2
      have hfy : E.φEN * min (E.f 0) (E.f xN) * B ≤ E.φEN * E.f y * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hφN.le) hBpos.le
      rcases min_choice (E.f 0) (E.f xN) with hc | hc <;> rw [hc] at hfy <;> linarith)
    (fun y hy => by
      rw [hxtN] at hy
      have hfy : E.f y ≤ E.f xN :=
        hanti.antitoneOn (mem_Ici.2 hbrN) (mem_Ici.2 (le_trans hbrN hy)) hy
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfy hφN.le) hBpos.le
      linarith)
  -- elite, state D
  have hxD' : ∀ t, deFacto_eliteIndexD E θD 0 t =
      (E.φED * ((E.M - 1) * θD) - E.η) + E.φED * t :=
    fun t => by unfold deFacto_eliteIndexD; ring
  have haD : -E.η ≤ E.φED * ((E.M - 1) * θD) - E.η := by
    have := mul_nonneg (by linarith : 0 ≤ E.M - 1) hθD0
    have : 0 ≤ E.φED * ((E.M - 1) * θD) := by positivity
    linarith
  have hxtD : deFacto_eliteIndexD E θD 0 θD = xD := by
    unfold deFacto_eliteIndexD; rw [← hselfD]; ring
  have hVDeq : VD = deFacto_stagePayoff E.F (deFacto_eliteIndexD E θD 0 θD) θD
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxtD]; unfold deFacto_stagePayoff; rw [← hpD]
    linear_combination (-E.β * pD) * hVNdef + hVD1
  have hoED := deFacto_elite_global_max hxD' hφD hB hθD0 (fun y hy => hF y (by linarith))
    (fun y hy1 hy2 => by
      rw [hxtD] at hy2
      have hm := deFacto_singlePeaked_ge_min hmono hanti hωη (le_trans haD hy1) hy2
      have hfy : E.φED * min (E.f (-E.η)) (E.f xD) * B ≤ E.φED * E.f y * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hφD.le) hBpos.le
      rcases min_choice (E.f (-E.η)) (E.f xD) with hc | hc <;> rw [hc] at hfy <;> linarith)
    (fun y hy => by
      rw [hxtD] at hy
      have hfy : E.f y ≤ E.f xD :=
        hanti.antitoneOn (mem_Ici.2 hbrD) (mem_Ici.2 (le_trans hbrD hy)) hy
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfy hφD.le) hBpos.le
      linarith)
  -- citizens
  have hBCeq : (E.wc + E.β * UD) - (E.we + E.β * UN) = BC := by
    rw [hUNdef]; linear_combination -hBC
  have hxCN : ∀ t, deFacto_citizenIndexN E θN 0 t = xN - E.φCN * t := fun t => by
    unfold deFacto_citizenIndexN; rw [← hselfN]; ring
  have hxCD : ∀ t, deFacto_citizenIndexD E θD 0 t = xD - E.φCD * t := fun t => by
    unfold deFacto_citizenIndexD; rw [← hselfD]; ring
  have hUNeq : UN = deFacto_stagePayoff E.F (deFacto_citizenIndexN E θN 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCN, mul_zero, sub_zero]; unfold deFacto_stagePayoff; rw [← hpN]
    linear_combination (1 - E.β * pN) * hUNdef + hUD1 - pN * hBC
  have hUDeq : UD = deFacto_stagePayoff E.F (deFacto_citizenIndexD E θD 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCD, mul_zero, sub_zero]; unfold deFacto_stagePayoff; rw [← hpD]
    linear_combination (- E.β * pD) * hUNdef + hUD1 - pD * hBC
  have hoCN := deFacto_citizen_global_max (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD)
    hxCN hφCN hBCeq hBC0 hlip hcitN
  have hoCD := deFacto_citizen_global_max (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD)
    hxCD hφCD hBCeq hBC0 hlip hcitD
  refine ⟨VN, VD, UN, UD, ⟨hθN0, hθD0, le_rfl, le_rfl, hVNeq, hVDeq, hUNeq, hUDeq,
    fun t ht => (hoEN t ht).trans_eq hVNeq.symm, fun t ht => (hoED t ht).trans_eq hVDeq.symm,
    fun t ht => (hoCN t ht).trans_eq hUNeq.symm, fun t ht => (hoCD t ht).trans_eq hUDeq.symm⟩,
    by rw [hVNdef, hΔV]; ring, by rw [hUNdef]; ring⟩

end Sufficiency

section Proposition10Existence

/-- Acemoglu, Proposition 23.10 (existence), MS p. 1077: with `φ^E_N = φ^E_D = φ`, the shape
assumptions, Condition 23.3 and the citizens' global no-investment condition
`φ^C_s · fbar · Δw ≤ 1` (`fbar` a Lipschitz bound of `F`, replacing "`L >> M`"), there is a
symmetric MPE with `θ^C = 0`, `θ^E_N > 0`, `θ^E_D = θ^E_N + η/(φM)` (23.57) and
`ΔV^E = η/(φM)` (23.60); the citizens' values coincide. The FOC point is found by the
intermediate value theorem on the decreasing branch of `f`. -/
theorem proposition_23_10_exists (E : PersistenceEconomy) {fbar ωlo ωs : ℝ}
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hβ0 : 0 ≤ E.β) (hβ1 : E.β < 1) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hφCN : 0 ≤ E.φCN) (hφCD : 0 ≤ E.φCD) (hη : 0 < E.η) (hωη : ωlo < -E.η)
    (hR : 0 < E.Re - E.Rc) (hw : E.we ≤ E.wc)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc))
    (hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z))
    (hcitN : E.φCN * fbar * (E.wc - E.we) ≤ 1) (hcitD : E.φCD * fbar * (E.wc - E.we) ≤ 1) :
    ∃ θEN θED VN VD UN UD, IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD ∧ 0 < θEN ∧
      θED = θEN + E.η / (E.φEN * E.M) ∧ VN - VD = E.η / (E.φEN * E.M) ∧ UN = UD := by
  have hshape' := hshape
  obtain ⟨-, hfpos, -, hcont, hmono, hanti, hlim⟩ := hshape'
  have hM0 : 0 < E.M := by linarith
  have hωlo0 : ωlo < 0 := by linarith
  set B := (E.Re - E.Rc) + E.β * (E.η / (E.φEN * E.M)) with hBdef
  have hBR : E.Re - E.Rc ≤ B := by
    have : 0 ≤ E.β * (E.η / (E.φEN * E.M)) := by positivity
    linarith
  have hB0 : 0 < B := by linarith
  set c := 1 / (E.φEN * B) with hc
  have hc0 : 0 < c := by positivity
  have hf0 : c < E.f 0 := by
    rw [hc, div_lt_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hBR (le_of_lt (mul_pos hφN (hfpos 0 hωlo0)))
    nlinarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hc0))
  set X := max N 0
  have hX0 : 0 ≤ X := le_max_right _ _
  have hfX : E.f X < c := hN X (le_max_left _ _)
  have hcontX : ContinuousOn E.f (Icc 0 X) :=
    hcont.mono (fun y hy => mem_Ioi.2 (lt_of_lt_of_le hωlo0 hy.1))
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hX0 hcontX ⟨hfX.le, hf0.le⟩
  have hx0 : 0 ≤ x := hx.1
  have hbr : ωs ≤ x := by
    by_contra hlt
    have := hmono.monotoneOn ⟨hωlo0, le_trans hx0 (not_le.1 hlt).le⟩
      ⟨lt_of_lt_of_le hωlo0 hx0, (not_le.1 hlt).le⟩ hx0
    linarith
  have hxpos : 0 < x := by
    rcases hx0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hfx; linarith
  have hfoc : E.φEN * E.f x * B = 1 := by rw [hfx, hc]; field_simp
  have hφD : 0 < E.φED := hφ ▸ hφN
  obtain ⟨VN, VD, UN, UD, hmpe, hdV, hdU⟩ := institutionsPersist_mpe_of_foc E (xN := x) (xD := x)
    (B := B) (BC := E.wc - E.we) hshape hβ1 hM hφN hφD hφCN hφCD hωlo0 hωη hx0 (by linarith)
    hfoc (by rw [← hφ]; exact hfoc) hbr hbr
    (by have := mul_le_mul_of_nonneg_left hBR (le_of_lt (mul_pos hφN (hfpos 0 hωlo0)))
        linarith)
    (by have := mul_le_mul_of_nonneg_left hBR (le_of_lt (mul_pos hφD (hfpos _ hωη)))
        linarith)
    (by rw [sub_self, zero_mul, add_zero, ← hφ, hBdef]; field_simp; ring)
    (by ring) (by linarith) hlip hcitN hcitD
  refine ⟨_, _, VN, VD, UN, UD, hmpe, by positivity, by rw [← hφ]; field_simp, ?_, ?_⟩
  · rw [hdV, sub_self, zero_mul, add_zero, ← hφ]; field_simp; ring
  · rw [sub_self, zero_mul] at hdU; linarith

/-- Acemoglu, discussion after Proposition 23.10, MS p. 1078: in the symmetric MPE of
Proposition 23.10 the citizens are equally well off starting in either regime, while the elite
are strictly better off starting in nondemocracy (`V^E(N) − V^E(D) = η/(φM) > 0`): the
allocation starting from nondemocracy weakly Pareto dominates the one starting from
democracy. -/
theorem institutionsPersist_pareto (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φEN = E.φED)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφN : 0 < E.φEN)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    0 < VN - VD ∧ UN = UD := by
  obtain ⟨hθ, hp, -, -, hdv⟩ :=
    proposition_23_10 E h hshape hφ hωη hη hM hφN hβ hR hΔV hcondN hcondD
  refine ⟨by rw [hdv]; have : 0 < E.M := by linarith
             positivity, ?_⟩
  obtain ⟨-, -, -, -, -, -, hUN, hUD, -⟩ := h
  have := deFacto_value_diff hUN hUD
  rw [deFacto_citizenIndexN_self, deFacto_citizenIndexD_self] at this
  simp only [mul_zero, sub_zero] at this
  rw [hp, sub_self, zero_mul, add_zero] at this
  linarith

/-- A concrete economy for Proposition 23.10: logistic `F`, `φ = φ^C = 1`, `η = 1`, `M = 1`,
`L = 20`, `β = 1/2`, and the book's factor prices with `λ = 1/2`, `δ = 0`, `A = 1`
(`R^e = 10`, `R^c = 0`, `w^e = 1/2`, `w^c = 1`). -/
noncomputable def institutionsPersist_exampleEconomy : PersistenceEconomy where
  F := deFacto_logisticF
  f := deFacto_logisticDensity
  φEN := 1
  φED := 1
  φCN := 1
  φCD := 1
  η := 1
  M := 1
  L := 20
  β := 1 / 2
  Re := 10
  Rc := 0
  we := 1 / 2
  wc := 1

theorem institutionsPersist_exampleEconomy_prices :
    institutionsPersist_exampleEconomy.Re = deFacto_Re (1 / 2) 0 1 20 1 ∧
      institutionsPersist_exampleEconomy.Rc = deFacto_Rc ∧
      institutionsPersist_exampleEconomy.we = deFacto_we (1 / 2) 0 1 ∧
      institutionsPersist_exampleEconomy.wc = deFacto_wc 1 ∧
      institutionsPersist_Lbar 1 1 1 1 (1 / 2) (1 / 2) 0 1 < 20 := by
  refine ⟨by norm_num [institutionsPersist_exampleEconomy, deFacto_Re],
    by simp [institutionsPersist_exampleEconomy, deFacto_Rc],
    by norm_num [institutionsPersist_exampleEconomy, deFacto_we],
    by simp [institutionsPersist_exampleEconomy, deFacto_wc], ?_⟩
  norm_num [institutionsPersist_Lbar]

theorem deFacto_logisticDensity_zero : deFacto_logisticDensity 0 = 1 / 4 := by
  unfold deFacto_logisticDensity; simp; norm_num

theorem institutionsPersist_exampleEconomy_condition :
    1 < institutionsPersist_exampleEconomy.φEN * institutionsPersist_exampleEconomy.f 0 *
        (institutionsPersist_exampleEconomy.Re - institutionsPersist_exampleEconomy.Rc) ∧
      1 < institutionsPersist_exampleEconomy.φED *
        institutionsPersist_exampleEconomy.f (-institutionsPersist_exampleEconomy.η) *
        (institutionsPersist_exampleEconomy.Re - institutionsPersist_exampleEconomy.Rc) := by
  simp only [institutionsPersist_exampleEconomy, deFacto_logisticDensity_zero]
  refine ⟨by norm_num, ?_⟩
  unfold deFacto_logisticDensity
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h3 : 0 < Real.exp (-1) := Real.exp_pos _
  simp only [neg_neg]
  rw [one_mul, sub_zero, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)]
  norm_num at h1 ⊢
  linarith

/-- Acemoglu, Proposition 23.10, MS p. 1077 (non-vacuity): the example economy (Condition 23.3
holds, `L = 20 > L̄ = 2`) has a symmetric MPE with `θ^C = 0`, `ΔV^E = η/(φM) = 1 > 0`,
`θ^E_D = θ^E_N + 1`. -/
theorem proposition_23_10_instance :
    ∃ θEN θED VN VD UN UD, IsSymmetricMPEWith institutionsPersist_exampleEconomy θEN θED 0 0
      VN VD UN UD ∧ 0 < θEN ∧ θED = θEN + 1 ∧ VN - VD = 1 ∧ UN = UD := by
  obtain ⟨hc1, hc2⟩ := institutionsPersist_exampleEconomy_condition
  obtain ⟨θEN, θED, VN, VD, UN, UD, h, h1, h2, h3, h4⟩ :=
    proposition_23_10_exists institutionsPersist_exampleEconomy (fbar := 1 / 4)
      (deFacto_logistic_shape (-2)) rfl (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy]) hc1 hc2
      deFacto_logistic_lipschitz
      (by norm_num [institutionsPersist_exampleEconomy])
      (by norm_num [institutionsPersist_exampleEconomy])
  refine ⟨θEN, θED, VN, VD, UN, UD, h, h1, ?_, ?_, h4⟩
  · rw [h2]; norm_num [institutionsPersist_exampleEconomy]
  · rw [h3]; norm_num [institutionsPersist_exampleEconomy]

end Proposition10Existence

section Proposition11

/-- Acemoglu, Proposition 23.11, MS p. 1079: with `φ^E_N > φ^E_D`, any symmetric MPE with
`θ^C = 0` and `ΔV^E ≥ 0` (Condition 23.3, shape assumptions) is a regime-switching chain with
`p_N, p_D ∈ (0, 1)` and state dependence `p_D < p_N`. -/
theorem proposition_23_11 (E : PersistenceEconomy) {θEN θED VN VD UN UD ωlo ωs : ℝ}
    (h : IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD)
    (hshape : deFacto_ShapeAssumptions E.F E.f ωlo ωs) (hφ : E.φED < E.φEN)
    (hωη : ωlo < -E.η) (hη : 0 < E.η) (hM : 1 ≤ E.M) (hφD : 0 < E.φED)
    (hβ : 0 ≤ E.β) (hR : 0 < E.Re - E.Rc) (hΔV : 0 ≤ VN - VD)
    (hcondN : 1 < E.φEN * E.f 0 * (E.Re - E.Rc))
    (hcondD : 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) :
    0 < E.F (E.φEN * E.M * θEN) ∧ E.F (E.φEN * E.M * θEN) < 1 ∧
      0 < E.F (E.φED * E.M * θED - E.η) ∧ E.F (E.φED * E.M * θED - E.η) < 1 ∧
      E.F (E.φED * E.M * θED - E.η) < E.F (E.φEN * E.M * θEN) := by
  have hφN : 0 < E.φEN := lt_trans hφD hφ
  obtain ⟨hθN, hθD, hfocN, hfocD, hbrN, hbrD⟩ :=
    institutionsPersist_mpe_foc E h hshape hωη hη hM hφN hφD hβ hR hΔV hcondN hcondD
  obtain ⟨hF, hfpos, hFb, -, -, hanti, -⟩ := hshape
  have hM0 : 0 < E.M := by linarith
  have hxN : ωlo < E.φEN * E.M * θEN := by
    have : 0 < E.φEN * E.M * θEN := by positivity
    linarith
  have hxD : ωlo < E.φED * E.M * θED - E.η := by
    have : 0 < E.φED * E.M * θED := by positivity
    linarith
  set B := (E.Re - E.Rc) + E.β * (VN - VD)
  have hB : 0 < B := by
    have : 0 ≤ E.β * (VN - VD) := mul_nonneg hβ hΔV
    linarith
  have hlt : E.φED * E.M * θED - E.η < E.φEN * E.M * θEN := by
    by_contra hle
    have hle := not_lt.1 hle
    have hf : E.f (E.φED * E.M * θED - E.η) ≤ E.f (E.φEN * E.M * θEN) :=
      hanti.antitoneOn (mem_Ici.2 hbrN) (mem_Ici.2 hbrD) hle
    have h1 : E.φED * E.f (E.φED * E.M * θED - E.η) * B ≤ E.φED * E.f (E.φEN * E.M * θEN) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hφD.le) hB.le
    have h2 : E.φED * E.f (E.φEN * E.M * θEN) * B < E.φEN * E.f (E.φEN * E.M * θEN) * B :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hφ (hfpos _ hxN)) hB
    linarith
  exact ⟨(hFb _ hxN).1, (hFb _ hxN).2, (hFb _ hxD).1, (hFb _ hxD).2,
    deFacto_F_strictMonoOn hF hfpos hxD hxN hlt⟩

/-- A concrete economy with `φ^E_N = 32/27 > φ^E_D = 1` (logistic `F`, `η = log(3/2)`,
`M = 1`, `β = 1/2`, `R^e = 69/16 − (5/64) log 3`, `R^c = 0`, `w^e = 0`, `w^c = 1/2`). -/
noncomputable def institutionsPersist_switchingEconomy : PersistenceEconomy where
  F := deFacto_logisticF
  f := deFacto_logisticDensity
  φEN := 32 / 27
  φED := 1
  φCN := 1
  φCD := 1
  η := Real.log (3 / 2)
  M := 1
  L := 20
  β := 1 / 2
  Re := 69 / 16 - 5 / 64 * Real.log 3
  Rc := 0
  we := 0
  wc := 1 / 2

theorem deFacto_logisticF_log {k : ℝ} (hk : 0 < k) :
    deFacto_logisticF (Real.log k) = k / (k + 1) := by
  unfold deFacto_logisticF
  rw [Real.exp_neg, Real.exp_log hk]
  field_simp

theorem deFacto_logisticDensity_log {k : ℝ} (hk : 0 < k) :
    deFacto_logisticDensity (Real.log k) = k / (k + 1) ^ 2 := by
  unfold deFacto_logisticDensity
  rw [Real.exp_neg, Real.exp_log hk]
  field_simp
  ring

theorem institutionsPersist_log_three_lt : Real.log 3 < 28 / 15 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.add_one_le_exp (13 / 15)
  have : Real.exp (28 / 15) = Real.exp 1 * Real.exp (13 / 15) := by
    rw [← Real.exp_add]; norm_num
  rw [this]
  have h3 : 0 < Real.exp (13 / 15) := Real.exp_pos _
  nlinarith

/-- Acemoglu, Proposition 23.11, MS p. 1079 (non-vacuity): the switching economy satisfies
Condition 23.3 and has a symmetric MPE with `θ^C = 0` and `ΔV^E > 0`; there
`p_N = 3/4 > p_D = 2/3`. -/
theorem proposition_23_11_instance :
    let E := institutionsPersist_switchingEconomy
    (1 < E.φEN * E.f 0 * (E.Re - E.Rc) ∧ 1 < E.φED * E.f (-E.η) * (E.Re - E.Rc)) ∧
    ∃ θEN θED VN VD UN UD, IsSymmetricMPEWith E θEN θED 0 0 VN VD UN UD ∧ 0 < VN - VD ∧
      E.F (E.φEN * E.M * θEN) = 3 / 4 ∧ E.F (E.φED * E.M * θED - E.η) = 2 / 3 := by
  intro E
  have hl3 := institutionsPersist_log_three_lt
  have hl3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have hηpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hηlt : Real.log (3 / 2) < 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
  have hfη : deFacto_logisticDensity (-Real.log (3 / 2)) = 6 / 25 := by
    rw [← Real.log_inv, deFacto_logisticDensity_log (by norm_num)]; norm_num
  have hf0 := deFacto_logisticDensity_zero
  have hF3 := deFacto_logisticF_log (by norm_num : (0 : ℝ) < 3)
  have hF2 := deFacto_logisticF_log (by norm_num : (0 : ℝ) < 2)
  have hf3 := deFacto_logisticDensity_log (by norm_num : (0 : ℝ) < 3)
  have hf2 := deFacto_logisticDensity_log (by norm_num : (0 : ℝ) < 2)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [E, institutionsPersist_switchingEconomy, hf0]; nlinarith
  · simp only [E, institutionsPersist_switchingEconomy, hfη]; nlinarith
  obtain ⟨VN, VD, UN, UD, hmpe, hdV, -⟩ := institutionsPersist_mpe_of_foc E
    (xN := Real.log 3) (xD := Real.log 2) (B := 9 / 2) (BC := 12 / 23) (fbar := 1 / 4)
    (ωlo := -2) (ωs := 0)
    (deFacto_logistic_shape (-2)) (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy]) (by norm_num)
    (by simp only [E, institutionsPersist_switchingEconomy]; linarith) hl3p.le
    (by simp only [E, institutionsPersist_switchingEconomy]; linarith)
    (by simp only [E, institutionsPersist_switchingEconomy, hf3]; norm_num)
    (by simp only [E, institutionsPersist_switchingEconomy, hf2]; norm_num)
    hl3p.le hl2p.le
    (by simp only [E, institutionsPersist_switchingEconomy, hf0]; norm_num)
    (by simp only [E, institutionsPersist_switchingEconomy, hfη]; norm_num)
    (by simp only [E, institutionsPersist_switchingEconomy, hF3, hF2, hη]; ring)
    (by simp only [E, institutionsPersist_switchingEconomy, hF3, hF2]; norm_num)
    (by norm_num) deFacto_logistic_lipschitz
    (by norm_num [E, institutionsPersist_switchingEconomy])
    (by norm_num [E, institutionsPersist_switchingEconomy])
  refine ⟨_, _, VN, VD, UN, UD, hmpe, ?_, ?_, ?_⟩
  · rw [hdV]; simp only [E, institutionsPersist_switchingEconomy, hF3, hF2, hη]
    norm_num
    linarith
  · simp only [E, institutionsPersist_switchingEconomy]; field_simp; rw [hF3]; norm_num
  · simp only [E, institutionsPersist_switchingEconomy]
    rw [show (1 : ℝ) * 1 * ((Real.log 2 + Real.log (3 / 2)) / (1 * 1)) - Real.log (3 / 2) =
      Real.log 2 by ring, hF2]
    norm_num

end Proposition11

section Proposition12

/-- Acemoglu, Proposition 23.12, MS p. 1080, corrected: if `θ̄ > 0` solves (23.58),
`φ^E_N f[φ^E_N Mθ̄] (ΔR − βθ̄)/(1 − βF[φ^E_N Mθ̄]) = 1`, with the index on the decreasing
branch, and (23.59) `η > −ω̲` holds (so `F(−η) = 0`), then there is a symmetric MPE with
`θ^E_N = θ̄`, `θ^E_D = θ^C = 0`, `p_N ∈ (0, 1)` and `p_D = 0` (democracy absorbing), PROVIDED
two global conditions the book does not check hold: the marginal benefit is at least one at
the deviation point `φ^E_N(M − 1)θ̄` (`hstart`), and no single elite gains by a large
investment in democracy, `F(φ^E_D t − η)·B ≤ t` for all `t ≥ 0` (`hdev`); and the citizens'
global no-investment condition (`hcit`). Here `B = (ΔR − βθ̄)/(1 − βp_N) = ΔR + βΔV^E`. -/
theorem proposition_23_12 (E : PersistenceEconomy) {θ fbar ωlo ωs : ℝ}
    (hF : ∀ x, ωlo < x → HasDerivAt E.F (E.f x) x) (hfpos : ∀ x, ωlo < x → 0 < E.f x)
    (hFb : ∀ x, ωlo < x → 0 < E.F x ∧ E.F x < 1) (hF0 : ∀ x, x ≤ ωlo → E.F x = 0)
    (hmono : StrictMonoOn E.f (Ioc ωlo ωs)) (hanti : StrictAntiOn E.f (Ici ωs))
    (hωlo0 : ωlo < 0) (h2359 : -E.η < ωlo) (hβ1 : E.β < 1)
    (hM : 1 ≤ E.M) (hφN : 0 < E.φEN) (hφCN : 0 ≤ E.φCN) (hφCD : 0 ≤ E.φCD) (hθ : 0 < θ)
    (h2358 : E.φEN * E.f (E.φEN * E.M * θ) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))) = 1)
    (hbr : ωs ≤ E.φEN * E.M * θ)
    (hstart : 1 ≤ E.φEN * E.f (E.φEN * ((E.M - 1) * θ)) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))))
    (hdev : ∀ t, 0 ≤ t → E.F (E.φED * t - E.η) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))) ≤ t)
    (hw : E.we ≤ E.wc) (hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z))
    (hcit : E.φCN * fbar * ((E.wc - E.we) / (1 - E.β * E.F (E.φEN * E.M * θ))) ≤ 1) :
    IsSymmetricMPE E θ 0 0 0 ∧ 0 < E.F (E.φEN * E.M * θ) ∧ E.F (E.φEN * E.M * θ) < 1 ∧
      E.F (-E.η) = 0 := by
  have hM0 : 0 < E.M := by linarith
  obtain ⟨x, hxdef⟩ : ∃ v, v = E.φEN * E.M * θ := ⟨_, rfl⟩
  rw [← hxdef] at h2358 hbr hstart hdev hcit ⊢
  have hx0 : 0 < x := by rw [hxdef]; positivity
  have hxlo : ωlo < x := by linarith
  obtain ⟨p, hpdef⟩ : ∃ v, v = E.F x := ⟨_, rfl⟩
  have hp := hFb x hxlo
  rw [← hpdef] at h2358 hstart hdev hcit hp ⊢
  have hβp : 0 < 1 - E.β * p := by nlinarith
  have hβ1' : 0 < 1 - E.β := by linarith
  have hFη : E.F (-E.η) = 0 := hF0 _ h2359.le
  obtain ⟨B, hBdef⟩ : ∃ v, v = (E.Re - E.Rc - E.β * θ) / (1 - E.β * p) := ⟨_, rfl⟩
  rw [← hBdef] at h2358 hstart hdev
  have hB0 : 0 < B := by
    by_contra hneg
    have : E.φEN * E.f x * B ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hφN (hfpos x hxlo)).le (not_lt.1 hneg)
    linarith
  obtain ⟨VD, hVD⟩ : ∃ v, v = E.Rc / (1 - E.β) := ⟨_, rfl⟩
  obtain ⟨ΔV, hΔV⟩ : ∃ v, v = (p * (E.Re - E.Rc) - θ) / (1 - E.β * p) := ⟨_, rfl⟩
  obtain ⟨VN, hVN⟩ : ∃ v, v = VD + ΔV := ⟨_, rfl⟩
  obtain ⟨UD, hUD⟩ : ∃ v, v = E.wc / (1 - E.β) := ⟨_, rfl⟩
  obtain ⟨BC, hBC⟩ : ∃ v, v = (E.wc - E.we) / (1 - E.β * p) := ⟨_, rfl⟩
  rw [← hBC] at hcit
  obtain ⟨UN, hUN⟩ : ∃ v, v = UD - p * BC := ⟨_, rfl⟩
  have hVD1 : (1 - E.β) * VD = E.Rc := by rw [hVD]; field_simp
  have hUD1 : (1 - E.β) * UD = E.wc := by rw [hUD]; field_simp
  have hΔV1 : (1 - E.β * p) * ΔV = p * (E.Re - E.Rc) - θ := by rw [hΔV]; field_simp
  have hB1 : (1 - E.β * p) * B = E.Re - E.Rc - E.β * θ := by rw [hBdef]; field_simp
  have hBC1 : (1 - E.β * p) * BC = E.wc - E.we := by rw [hBC]; field_simp
  have hBC0 : 0 ≤ BC := by rw [hBC]; exact div_nonneg (by linarith) hβp.le
  have hB : (E.Re + E.β * VN) - (E.Rc + E.β * VD) = B := by
    have h1 : (1 - E.β * p) * ((E.Re + E.β * VN) - (E.Rc + E.β * VD)) = (1 - E.β * p) * B := by
      rw [hVN]; linear_combination E.β * hΔV1 - hB1
    exact mul_left_cancel₀ hβp.ne' h1
  -- elite, nondemocracy
  have hxN' : ∀ t, deFacto_eliteIndexN E θ 0 t = E.φEN * ((E.M - 1) * θ) + E.φEN * t :=
    fun t => by unfold deFacto_eliteIndexN; ring
  have ha0 : 0 ≤ E.φEN * ((E.M - 1) * θ) := by
    have := mul_nonneg (by linarith : 0 ≤ E.M - 1) hθ.le; positivity
  have hxt : deFacto_eliteIndexN E θ 0 θ = x := by unfold deFacto_eliteIndexN; rw [hxdef]; ring
  have hVNeq : VN = deFacto_stagePayoff E.F (deFacto_eliteIndexN E θ 0 θ) θ
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxt]; unfold deFacto_stagePayoff; rw [← hpdef]
    rw [hVN]; linear_combination hVD1 + hΔV1
  have hoEN := deFacto_elite_global_max hxN' hφN hB hθ.le (fun y hy => hF y (by linarith))
    (fun y hy1 hy2 => by
      rw [hxt] at hy2
      have hm := deFacto_singlePeaked_ge_min hmono hanti (lt_of_lt_of_le hωlo0 ha0) hy1 hy2
      have hfy : E.φEN * min (E.f (E.φEN * ((E.M - 1) * θ))) (E.f x) * B ≤ E.φEN * E.f y * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hφN.le) hB0.le
      rcases min_choice (E.f (E.φEN * ((E.M - 1) * θ))) (E.f x) with hc | hc <;>
        rw [hc] at hfy <;> linarith)
    (fun y hy => by
      rw [hxt] at hy
      have hfy : E.f y ≤ E.f x := hanti.antitoneOn (mem_Ici.2 hbr) (mem_Ici.2 (le_trans hbr hy)) hy
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfy hφN.le) hB0.le
      linarith)
  -- elite, democracy
  have hxD : ∀ t, deFacto_eliteIndexD E 0 0 t = E.φED * t - E.η := fun t => by
    unfold deFacto_eliteIndexD; ring
  have hVDeq : VD = deFacto_stagePayoff E.F (deFacto_eliteIndexD E 0 0 0) 0
      (E.Re + E.β * VN) (E.Rc + E.β * VD) := by
    rw [hxD, mul_zero, zero_sub]; unfold deFacto_stagePayoff; rw [hFη]
    linear_combination hVD1
  have hoED : ∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_eliteIndexD E 0 0 t) t
      (E.Re + E.β * VN) (E.Rc + E.β * VD) ≤ VD := fun t ht => by
    have hVDlo : VD = E.Rc + E.β * VD := by linear_combination hVD1
    rw [deFacto_stagePayoff_eq, hxD, hB]
    have := hdev t ht
    linarith
  -- citizens
  have hBCeq : (E.wc + E.β * UD) - (E.we + E.β * UN) = BC := by
    rw [hUN]; linear_combination -hBC1
  have hxCN : ∀ t, deFacto_citizenIndexN E θ 0 t = x - E.φCN * t := fun t => by
    unfold deFacto_citizenIndexN; rw [hxdef]; ring
  have hUNeq : UN = deFacto_stagePayoff E.F (deFacto_citizenIndexN E θ 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCN, mul_zero, sub_zero]; unfold deFacto_stagePayoff; rw [← hpdef]
    linear_combination (1 - E.β * p) * hUN + hUD1 - p * hBC1
  have hoCN := deFacto_citizen_global_max (hi := E.we + E.β * UN) (lo := E.wc + E.β * UD)
    hxCN hφCN hBCeq hBC0 hlip hcit
  have hxCD : ∀ t, deFacto_citizenIndexD E 0 0 t = -E.φCD * t - E.η := fun t => by
    unfold deFacto_citizenIndexD; ring
  have hUDeq : UD = deFacto_stagePayoff E.F (deFacto_citizenIndexD E 0 0 0) 0
      (E.we + E.β * UN) (E.wc + E.β * UD) := by
    rw [hxCD, mul_zero, zero_sub]; unfold deFacto_stagePayoff; rw [hFη]
    linear_combination hUD1
  have hoCD : ∀ t, 0 ≤ t → deFacto_stagePayoff E.F (deFacto_citizenIndexD E 0 0 t) t
      (E.we + E.β * UN) (E.wc + E.β * UD) ≤ UD := fun t ht => by
    have hz : E.F (deFacto_citizenIndexD E 0 0 t) = 0 := hF0 _ (by
      rw [hxCD]; have : 0 ≤ E.φCD * t := mul_nonneg hφCD ht; linarith)
    have hUDlo : UD = E.wc + E.β * UD := by linear_combination hUD1
    unfold deFacto_stagePayoff; rw [hz]; linarith
  refine ⟨⟨VN, VD, UN, UD, hθ.le, le_rfl, le_rfl, le_rfl, hVNeq, hVDeq, hUNeq, hUDeq,
    fun t ht => (hoEN t ht).trans_eq hVNeq.symm, hoED,
    fun t ht => (hoCN t ht).trans_eq hUNeq.symm, hoCD⟩, hp.1, hp.2, hFη⟩

/-- Acemoglu, Exercise 23.18, MS p. 1094: Proposition 23.12. -/
theorem exercise_23_18 (E : PersistenceEconomy) {θ fbar ωlo ωs : ℝ}
    (hF : ∀ x, ωlo < x → HasDerivAt E.F (E.f x) x) (hfpos : ∀ x, ωlo < x → 0 < E.f x)
    (hFb : ∀ x, ωlo < x → 0 < E.F x ∧ E.F x < 1) (hF0 : ∀ x, x ≤ ωlo → E.F x = 0)
    (hmono : StrictMonoOn E.f (Ioc ωlo ωs)) (hanti : StrictAntiOn E.f (Ici ωs))
    (hωlo0 : ωlo < 0) (h2359 : -E.η < ωlo) (hβ1 : E.β < 1)
    (hM : 1 ≤ E.M) (hφN : 0 < E.φEN) (hφCN : 0 ≤ E.φCN) (hφCD : 0 ≤ E.φCD) (hθ : 0 < θ)
    (h2358 : E.φEN * E.f (E.φEN * E.M * θ) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))) = 1)
    (hbr : ωs ≤ E.φEN * E.M * θ)
    (hstart : 1 ≤ E.φEN * E.f (E.φEN * ((E.M - 1) * θ)) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))))
    (hdev : ∀ t, 0 ≤ t → E.F (E.φED * t - E.η) *
      ((E.Re - E.Rc - E.β * θ) / (1 - E.β * E.F (E.φEN * E.M * θ))) ≤ t)
    (hw : E.we ≤ E.wc) (hlip : ∀ y z, z ≤ y → E.F y - E.F z ≤ fbar * (y - z))
    (hcit : E.φCN * fbar * ((E.wc - E.we) / (1 - E.β * E.F (E.φEN * E.M * θ))) ≤ 1) :
    IsSymmetricMPE E θ 0 0 0 ∧ 0 < E.F (E.φEN * E.M * θ) ∧ E.F (E.φEN * E.M * θ) < 1 ∧
      E.F (-E.η) = 0 :=
  proposition_23_12 E hF hfpos hFb hF0 hmono hanti hωlo0 h2359 hβ1 hM hφN hφCN hφCD hθ h2358
    hbr hstart hdev hw hlip hcit

/-- A shifted exponential distribution on `(ωlo, ∞)`: `F(x) = 1 − e^{−(x − ωlo)}` for
`x > ωlo`, `0` otherwise (density decreasing everywhere on the support). -/
noncomputable def deFacto_expF (ωlo x : ℝ) : ℝ := if x ≤ ωlo then 0 else 1 - Real.exp (-(x - ωlo))

/-- Its density `e^{−(x − ωlo)}` (on the support). -/
noncomputable def deFacto_expDensity (ωlo x : ℝ) : ℝ := Real.exp (-(x - ωlo))

theorem deFacto_expF_of_lt {ωlo x : ℝ} (hx : ωlo < x) :
    deFacto_expF ωlo x = 1 - Real.exp (-(x - ωlo)) := by
  simp [deFacto_expF, not_le.2 hx]

theorem deFacto_expF_hasDerivAt {ωlo x : ℝ} (hx : ωlo < x) :
    HasDerivAt (deFacto_expF ωlo) (deFacto_expDensity ωlo x) x := by
  have h1 : HasDerivAt (fun y => -(y - ωlo)) (-1) x := by
    have := ((hasDerivAt_id x).sub_const ωlo).neg
    exact this
  have h : HasDerivAt (fun y => 1 - Real.exp (-(y - ωlo))) (Real.exp (-(x - ωlo))) x := by
    have := (h1.exp).const_sub 1
    convert this using 1; ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact deFacto_expF_of_lt hy

theorem deFacto_expF_le {ωlo y : ℝ} : deFacto_expF ωlo y ≤ max 0 (y - ωlo) := by
  unfold deFacto_expF
  split_ifs with h
  · exact le_max_left _ _
  · have := Real.add_one_le_exp (-(y - ωlo)); exact le_trans (by linarith) (le_max_right _ _)

theorem deFacto_expF_lipschitz (ωlo y z : ℝ) (hzy : z ≤ y) :
    deFacto_expF ωlo y - deFacto_expF ωlo z ≤ 1 * (y - z) := by
  unfold deFacto_expF
  split_ifs with h1 h2 h2
  · linarith
  · linarith
  · have := Real.add_one_le_exp (-(y - ωlo)); linarith
  · have hz : 0 < z - ωlo := by linarith
    have e1 := Real.add_one_le_exp (-(y - z))
    have e2 : Real.exp (-(z - ωlo)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e3 : Real.exp (-(y - ωlo)) = Real.exp (-(z - ωlo)) * Real.exp (-(y - z)) := by
      rw [← Real.exp_add]; ring_nf
    have e4 : 0 < Real.exp (-(z - ωlo)) := Real.exp_pos _
    rw [e3]
    nlinarith

/-- An economy for Proposition 23.12: shifted exponential `F` with `ω̲ = −log 2`,
`φ^E_N = 4`, `φ^E_D = 1`, `φ^C = 1`, `η = 1`, `M = 1`, `β = 1/2`,
`R^e = 5/8 + (log 2)/8`, `R^c = 0`, `w^e = 0`, `w^c = 1/2`. -/
noncomputable def institutionsPersist_absorbingEconomy : PersistenceEconomy where
  F := deFacto_expF (-Real.log 2)
  f := deFacto_expDensity (-Real.log 2)
  φEN := 4
  φED := 1
  φCN := 1
  φCD := 1
  η := 1
  M := 1
  L := 20
  β := 1 / 2
  Re := 5 / 8 + Real.log 2 / 8
  Rc := 0
  we := 0
  wc := 1 / 2

/-- Acemoglu, Proposition 23.12, MS p. 1080 (non-vacuity): the absorbing economy, with
`θ̄ = (log 2)/4`, satisfies all hypotheses of `proposition_23_12`, so it has a symmetric MPE
with `p_N = 3/4` and `p_D = 0`. -/
theorem proposition_23_12_instance :
    IsSymmetricMPE institutionsPersist_absorbingEconomy (Real.log 2 / 4) 0 0 0 ∧
      institutionsPersist_absorbingEconomy.F
        (institutionsPersist_absorbingEconomy.φEN * institutionsPersist_absorbingEconomy.M *
          (Real.log 2 / 4)) = 3 / 4 ∧
      institutionsPersist_absorbingEconomy.F (-institutionsPersist_absorbingEconomy.η) = 0 := by
  have hl2 := Real.log_two_lt_d9
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : (4 : ℝ) * 1 * (Real.log 2 / 4) = Real.log 2 := by ring
  have hexp : Real.exp (-(Real.log 2 - -Real.log 2)) = 1 / 4 := by
    rw [show -(Real.log 2 - -Real.log 2) = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg,
      Real.exp_add, Real.exp_log two_pos]; norm_num
  have hexp0 : Real.exp (-(4 * ((1 - 1) * (Real.log 2 / 4)) - -Real.log 2)) = 1 / 2 := by
    rw [show -(4 * ((1 - 1) * (Real.log 2 / 4)) - -Real.log 2) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log two_pos]; norm_num
  have hFx : deFacto_expF (-Real.log 2) (Real.log 2) = 3 / 4 := by
    rw [deFacto_expF_of_lt (by linarith), hexp]; norm_num
  have hB : (5 / 8 + Real.log 2 / 8 - 0 - 1 / 2 * (Real.log 2 / 4)) / (1 - 1 / 2 * (3 / 4)) =
      (1 : ℝ) := by
    field_simp; ring
  have h := proposition_23_12 institutionsPersist_absorbingEconomy (θ := Real.log 2 / 4)
    (fbar := 1) (ωlo := -Real.log 2) (ωs := -Real.log 2)
    (fun x hx => deFacto_expF_hasDerivAt hx) (fun x _ => Real.exp_pos _)
    (fun x hx => by
      simp only [institutionsPersist_absorbingEconomy]
      rw [deFacto_expF_of_lt hx]
      have : Real.exp (-(x - -Real.log 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      exact ⟨by linarith, by linarith [Real.exp_pos (-(x - -Real.log 2))]⟩)
    (fun x hx => by simp [institutionsPersist_absorbingEconomy, deFacto_expF, hx])
    (by simp only [institutionsPersist_absorbingEconomy, Ioc_self]
        intro a ha; simp at ha)
    (fun a _ b _ hab => by
      simp only [institutionsPersist_absorbingEconomy, deFacto_expDensity]
      exact Real.exp_lt_exp.2 (by linarith))
    (by linarith) (by simp only [institutionsPersist_absorbingEconomy]; linarith)
    (by norm_num [institutionsPersist_absorbingEconomy])
    (by norm_num [institutionsPersist_absorbingEconomy])
    (by norm_num [institutionsPersist_absorbingEconomy])
    (by norm_num [institutionsPersist_absorbingEconomy])
    (by norm_num [institutionsPersist_absorbingEconomy]) (by positivity)
    (by simp only [institutionsPersist_absorbingEconomy, deFacto_expDensity]
        rw [hx, hFx, hexp, hB]; norm_num)
    (by simp only [institutionsPersist_absorbingEconomy]; rw [hx]; linarith)
    (by simp only [institutionsPersist_absorbingEconomy, deFacto_expDensity]
        rw [hx, hFx, hexp0, hB]; norm_num)
    (fun t ht => by
      simp only [institutionsPersist_absorbingEconomy]
      rw [hx, hFx, hB, mul_one]
      have := (deFacto_expF_le (ωlo := -Real.log 2) (y := 1 * t - 1))
      have : max 0 (1 * t - 1 - -Real.log 2) ≤ t := max_le ht (by linarith)
      linarith)
    (by norm_num [institutionsPersist_absorbingEconomy])
    (fun y z hzy => deFacto_expF_lipschitz _ y z hzy)
    (by simp only [institutionsPersist_absorbingEconomy]; rw [hx, hFx]; norm_num)
  obtain ⟨hmpe, -, -, hD⟩ := h
  refine ⟨hmpe, ?_, hD⟩
  simp only [institutionsPersist_absorbingEconomy]; rw [hx, hFx]

end Proposition12

end Acemoglu.PoliticalInstitutions
