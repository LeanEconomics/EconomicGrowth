/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # Inappropriate technologies and capital–labour ratios (§§18.4.1–18.4.2)

Acemoglu, *Introduction to Modern Economic Growth*, §18.4.1–18.4.2 (MS pp. 719–721), equation
(18.15) and Exercise 18.20 (MS pp. 747–748).

* §18.4.1, the disease example: productivity is high where a cure for the local disease exists;
  a freely available cure for heart attacks raises productivity only where heart attacks are the
  problem, creating income differences (`inappropriate_disease_example`).
* §18.4.2, Basu–Weil: TFP `A·min{1, (k/k')^γ}` of a technology designed for `k'`
  (`basuWeil_A`, `basuWeil_y`); (18.15) `y = Ak^{1−α+γ}k'^{−γ}` for `k ≤ k'`
  (`equation_18_15`); a country with `λ` times the frontier's capital–labour ratio is
  `λ^{1−α+γ}` times poorer (`basuWeil_income_ratio`); with `α = 2/3` an eightfold capital gap
  means a twofold income gap without the effect and an eightfold one with `γ = 2/3`
  (`section_18_4_2_example`).
* Exercise 18.20, two Solow economies (no population growth) with `s₁ > s₂` and the frontier
  `k' = k₁`: unique steady states `k₁* = (s₁A/δ)^{1/α}`, `k₂* = (s₂/s₁)^{1/(α−γ)}k₁* < k₁*`
  (`exercise_18_20_1`), and the steady-state income ratio
  `y₁*/y₂* = (s₁/s₂)^{(1−α+γ)/(α−γ)}` is strictly increasing in `γ ∈ [0, α)`
  (`exercise_18_20_3`, `exercise_18_20_3_mono`).
-/

namespace Acemoglu.TechnologyDiffusion

open Set

section InappropriateTechnology

/-- Acemoglu, §18.4.1, MS p. 719: productivity of country `j` (countries `j < J'` suffer from
malaria, the others from heart attacks): `Ā` if the local disease has a cure, `A̲` otherwise. -/
def inappropriate_productivity {J : ℕ} (J' : ℕ) (Alow Ahigh : ℝ) (cureMalaria cureHeart : Bool)
    (j : Fin J) : ℝ :=
  if (if j.val < J' then cureMalaria else cureHeart) = true then Ahigh else Alow

/-- Acemoglu, §18.4.1, MS pp. 719–720: **a freely available technology creates income
differences**. Without cures all countries have `A̲`; a cure for heart attacks leaves the malaria
countries at `A̲` and raises the others to `Ā > A̲`. -/
theorem inappropriate_disease_example {J J' : ℕ} {Alow Ahigh : ℝ} (hA : Alow < Ahigh)
    (j k : Fin J) (hj : j.val < J') (hk : J' ≤ k.val) :
    inappropriate_productivity J' Alow Ahigh false false j =
        inappropriate_productivity J' Alow Ahigh false false k ∧
      inappropriate_productivity J' Alow Ahigh false true j = Alow ∧
      inappropriate_productivity J' Alow Ahigh false true k = Ahigh ∧
      inappropriate_productivity J' Alow Ahigh false true j <
        inappropriate_productivity J' Alow Ahigh false true k := by
  have hk' : ¬ k.val < J' := not_lt.mpr hk
  simp [inappropriate_productivity, hj, hk', hA]

/-- Acemoglu, §18.4.2, MS p. 721: TFP of a technology designed for the capital–labour ratio
`k'` used at `k`: `A(k | k') = A·min{1, (k/k')^γ}`. -/
noncomputable def basuWeil_A (A γ k k' : ℝ) : ℝ := A * min 1 ((k / k') ^ γ)

/-- Acemoglu, §18.4.2, MS p. 720: output per worker `y = A(k | k')k^{1−α}`. -/
noncomputable def basuWeil_y (A α γ k k' : ℝ) : ℝ := basuWeil_A A γ k k' * k ^ (1 - α)

/-- Acemoglu, (18.15), MS p. 721: for `0 < k ≤ k'` and `γ ≥ 0`, `y = Ak^{1−α+γ}k'^{−γ}`. -/
theorem equation_18_15 {A α γ k k' : ℝ} (hγ : 0 ≤ γ) (hk : 0 < k) (hkk : k ≤ k') :
    basuWeil_y A α γ k k' = A * k ^ (1 - α + γ) * k' ^ (-γ) := by
  have hk' : 0 < k' := hk.trans_le hkk
  have hle : (k / k') ^ γ ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hk').mpr hkk) hγ
  unfold basuWeil_y basuWeil_A
  rw [min_eq_right hle, Real.div_rpow hk.le hk'.le, Real.rpow_add hk, Real.rpow_neg hk'.le]
  ring

/-- At or above the design ratio there is no loss: `y = Ak^{1−α}` for `k ≥ k' > 0`. -/
theorem basuWeil_y_frontier {A α γ k k' : ℝ} (hγ : 0 ≤ γ) (hk' : 0 < k') (hkk : k' ≤ k) :
    basuWeil_y A α γ k k' = A * k ^ (1 - α) := by
  have hle : 1 ≤ (k / k') ^ γ :=
    Real.one_le_rpow ((one_le_div hk').mpr hkk) hγ
  unfold basuWeil_y basuWeil_A
  rw [min_eq_left hle, mul_one]

/-- Acemoglu, §18.4.2, MS p. 721: **income gaps with inappropriate technology**. If the frontier
has `k' = λk` (`λ ≥ 1`) and sets the design ratio, its income is `λ^{1−α+γ}` times that of the
country at `k`. -/
theorem basuWeil_income_ratio {A α γ k lam : ℝ} (hA : 0 < A) (hγ : 0 ≤ γ) (hk : 0 < k)
    (hlam : 1 ≤ lam) :
    basuWeil_y A α γ (lam * k) (lam * k) / basuWeil_y A α γ k (lam * k) = lam ^ (1 - α + γ) := by
  have hl : 0 < lam := lt_of_lt_of_le one_pos hlam
  rw [basuWeil_y_frontier hγ (by positivity) le_rfl,
    equation_18_15 hγ hk (le_mul_of_one_le_left hk.le hlam),
    Real.mul_rpow hl.le hk.le, Real.mul_rpow hl.le hk.le, Real.rpow_neg hl.le,
    Real.rpow_neg hk.le, Real.rpow_add hl, Real.rpow_add hk]
  have := Real.rpow_pos_of_pos hl (1 - α)
  have := Real.rpow_pos_of_pos hk (1 - α)
  have := Real.rpow_pos_of_pos hl γ
  have := Real.rpow_pos_of_pos hk γ
  field_simp

/-- Acemoglu, §18.4.2, MS p. 721: **the numerical example**. With `α = 2/3`, an eightfold
capital–labour ratio gives `8^{1/3} = 2` times the income with appropriate technology (`γ = 0`)
and `8^{1−α+γ} = 8` times with `γ = 2/3`. -/
theorem section_18_4_2_example {A k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    basuWeil_y A (2 / 3) 0 (8 * k) (8 * k) / basuWeil_y A (2 / 3) 0 k (8 * k) = 2 ∧
      basuWeil_y A (2 / 3) (2 / 3) (8 * k) (8 * k) / basuWeil_y A (2 / 3) (2 / 3) k (8 * k) =
        8 := by
  rw [basuWeil_income_ratio hA le_rfl hk (by norm_num),
    basuWeil_income_ratio hA (by norm_num) hk (by norm_num)]
  constructor
  · rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  · norm_num

/-- The steady state of country 1 (the frontier, `k' = k₁`): `k₁* = (s₁A/δ)^{1/α}`. -/
noncomputable def basuWeil_k1 (A α s1 δ : ℝ) : ℝ := (s1 * A / δ) ^ (1 / α)

/-- The steady state of country 2: `k₂* = (s₂/s₁)^{1/(α−γ)}k₁*`. -/
noncomputable def basuWeil_k2 (A α γ s1 s2 δ : ℝ) : ℝ :=
  (s2 / s1) ^ (1 / (α - γ)) * basuWeil_k1 A α s1 δ

/-- Acemoglu, Exercise 18.20 (1), MS p. 748: **the steady-state world equilibrium**. Two
Solow economies `k̇ = s_jy_j − δk_j` (no population growth), `s₁ > s₂ > 0`, `0 ≤ γ < α < 1`,
with the design ratio `k'` the highest capital–labour ratio, i.e. `k₁` in steady state.
Country 1's unique positive steady state is `k₁*`; country 2's (with `k' = k₁*`) is
`k₂* = (s₂/s₁)^{1/(α−γ)}k₁*`, unique, and `k₂* < k₁*`. -/
theorem exercise_18_20_1 {A α γ s1 s2 δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hs2 : 0 < s2)
    (hs : s2 < s1) (hγ : 0 ≤ γ) (hγα : γ < α) :
    (∀ k, 0 < k → (s1 * basuWeil_y A α γ k k = δ * k ↔ k = basuWeil_k1 A α s1 δ)) ∧
      (∀ k, 0 < k → (s2 * basuWeil_y A α γ k (basuWeil_k1 A α s1 δ) = δ * k ↔
        k = basuWeil_k2 A α γ s1 s2 δ)) ∧
      basuWeil_k2 A α γ s1 s2 δ < basuWeil_k1 A α s1 δ := by
  have hα : 0 < α := lt_of_le_of_lt hγ hγα
  have hs1 : 0 < s1 := hs2.trans hs
  have hαγ : 0 < α - γ := by linarith
  set k1 := basuWeil_k1 A α s1 δ with hk1def
  have hk1 : 0 < k1 := by rw [hk1def, basuWeil_k1]; positivity
  have hk1α : k1 ^ α = s1 * A / δ := by
    rw [hk1def, basuWeil_k1, one_div, Real.rpow_inv_rpow (by positivity) hα.ne']
  -- `s A k^{1−α} = δk ⇔ k^α = sA/δ` for `k > 0`
  have hsolow : ∀ s k : ℝ, 0 < k → (s * (A * k ^ (1 - α)) = δ * k ↔ k ^ α = s * A / δ) :=
    fun s k hk => by
      have e : k ^ (1 - α) = k / k ^ α := by
        rw [Real.rpow_sub hk, Real.rpow_one]
      have := Real.rpow_pos_of_pos hk α
      rw [e, eq_div_iff hδ.ne']
      constructor <;> intro h
      · field_simp at h; linarith
      · field_simp; linarith
  have hroot : ∀ x y : ℝ, 0 < y → 0 < x → (x ^ α = y ^ α ↔ x = y) := fun x y hy hx => by
    constructor
    · intro h
      rw [← Real.rpow_rpow_inv hx.le hα.ne', h, Real.rpow_rpow_inv hy.le hα.ne']
    · intro h; rw [h]
  have hk2lt : basuWeil_k2 A α γ s1 s2 δ < k1 := by
    rw [basuWeil_k2, ← hk1def]
    have : (s2 / s1) ^ (1 / (α - γ)) < 1 :=
      Real.rpow_lt_one (by positivity) ((div_lt_one hs1).mpr hs) (by positivity)
    nlinarith
  refine ⟨fun k hk => ?_, fun k hk => ?_, hk2lt⟩
  · rw [basuWeil_y_frontier hγ hk le_rfl, hsolow s1 k hk, ← hk1α, hroot k k1 hk1 hk]
  · have hk2 : 0 < basuWeil_k2 A α γ s1 s2 δ := by
      rw [basuWeil_k2]; positivity
    -- the steady state must lie below `k₁*`: above it the economy is a plain Solow economy
    have hbelow : s2 * basuWeil_y A α γ k k1 = δ * k → k < k1 := by
      intro h
      by_contra hge'
      have hge : k1 ≤ k := not_lt.mp hge'
      rw [basuWeil_y_frontier hγ hk1 hge, hsolow s2 k hk] at h
      have h2 : k ^ α < k1 ^ α := by
        rw [h, hk1α]; exact div_lt_div_of_pos_right (by nlinarith) hδ
      have := Real.rpow_le_rpow hk1.le hge hα.le
      linarith
    -- below `k₁*`, (18.15) gives `k^{α−γ} = (s₂/s₁)k₁^{α−γ}`
    have hkey : ∀ x, 0 < x → x ≤ k1 →
        (s2 * basuWeil_y A α γ x k1 = δ * x ↔ x ^ (α - γ) = s2 / s1 * k1 ^ (α - γ)) := by
      intro x hx hxk
      rw [equation_18_15 hγ hx hxk]
      have e1 : x ^ (1 - α + γ) = x / x ^ (α - γ) := by
        rw [show 1 - α + γ = 1 - (α - γ) by ring, Real.rpow_sub hx, Real.rpow_one]
      have e2 : k1 ^ (-γ) = k1 ^ (α - γ) / k1 ^ α := by
        rw [Real.rpow_sub hk1, Real.rpow_neg hk1.le]; field_simp
      rw [e1, e2, hk1α]
      have := Real.rpow_pos_of_pos hx (α - γ)
      have := Real.rpow_pos_of_pos hk1 (α - γ)
      constructor <;> intro h
      · field_simp at h ⊢; nlinarith
      · rw [h]; field_simp
    have hk2pow : basuWeil_k2 A α γ s1 s2 δ ^ (α - γ) = s2 / s1 * k1 ^ (α - γ) := by
      rw [basuWeil_k2, ← hk1def, Real.mul_rpow (by positivity) hk1.le, one_div,
        Real.rpow_inv_rpow (by positivity) hαγ.ne']
    constructor
    · intro h
      have hlt := hbelow h
      rw [hkey k hk hlt.le, ← hk2pow] at h
      rw [← Real.rpow_rpow_inv hk.le hαγ.ne', h, Real.rpow_rpow_inv hk2.le hαγ.ne']
    · intro h
      rw [h, hkey _ hk2 hk2lt.le]
      exact hk2pow

/-- Acemoglu, Exercise 18.20 (3), MS p. 748: **the steady-state income ratio**:
`y₁*/y₂* = (s₁/s₂)^{(1−α+γ)/(α−γ)}`. -/
theorem exercise_18_20_3 {A α γ s1 s2 δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hs2 : 0 < s2)
    (hs : s2 < s1) (hγ : 0 ≤ γ) (hγα : γ < α) :
    basuWeil_y A α γ (basuWeil_k1 A α s1 δ) (basuWeil_k1 A α s1 δ) /
        basuWeil_y A α γ (basuWeil_k2 A α γ s1 s2 δ) (basuWeil_k1 A α s1 δ) =
      (s1 / s2) ^ ((1 - α + γ) / (α - γ)) := by
  have hs1 : 0 < s1 := hs2.trans hs
  have hαγ : 0 < α - γ := by linarith
  obtain ⟨h1, h2, -⟩ := exercise_18_20_1 hA hδ hs2 hs hγ hγα
  set k1 := basuWeil_k1 A α s1 δ with hk1def
  set k2 := basuWeil_k2 A α γ s1 s2 δ with hk2def
  have hk1 : 0 < k1 := by rw [hk1def, basuWeil_k1]; have := hγ.trans_lt hγα; positivity
  have hk2 : 0 < k2 := by rw [hk2def, basuWeil_k2]; positivity
  -- in steady state `y_j = δk_j/s_j`
  have hy1 : basuWeil_y A α γ k1 k1 = δ * k1 / s1 := by
    rw [eq_div_iff hs1.ne', mul_comm]; exact (h1 k1 hk1).mpr rfl
  have hy2 : basuWeil_y A α γ k2 k1 = δ * k2 / s2 := by
    rw [eq_div_iff hs2.ne', mul_comm]; exact (h2 k2 hk2).mpr rfl
  rw [hy1, hy2, hk2def, basuWeil_k2, ← hk1def]
  have e : (s1 / s2) ^ ((1 - α + γ) / (α - γ)) = (s1 / s2) ^ (1 / (α - γ)) * (s2 / s1) := by
    rw [show (1 - α + γ) / (α - γ) = 1 / (α - γ) - 1 by field_simp; ring,
      Real.rpow_sub (by positivity), Real.rpow_one]
    field_simp
  rw [e, show s2 / s1 = (s1 / s2)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity)]
  have := Real.rpow_pos_of_pos (show 0 < s1 / s2 by positivity) (1 / (α - γ))
  field_simp

/-- Acemoglu, Exercise 18.20 (3), MS p. 748: **income differences increase with `γ`**: with
`s₁ > s₂`, the exponent `(1−α+γ)/(α−γ) = 1/(α−γ) − 1` and hence `(s₁/s₂)^{(1−α+γ)/(α−γ)}` are
strictly increasing in `γ ∈ [0, α)`. -/
theorem exercise_18_20_3_mono {α s1 s2 : ℝ} (hs2 : 0 < s2) (hs : s2 < s1) :
    StrictMonoOn (fun γ => (s1 / s2) ^ ((1 - α + γ) / (α - γ))) (Ico 0 α) := by
  intro x hx y hy hxy
  have h1 : 1 < s1 / s2 := (one_lt_div hs2).mpr hs
  have hx' : 0 < α - x := by linarith [hx.2]
  have hy' : 0 < α - y := by linarith [hy.2]
  refine Real.rpow_lt_rpow_of_exponent_lt h1 ?_
  rw [div_lt_div_iff₀ hx' hy']
  nlinarith

end InappropriateTechnology

end Acemoglu.TechnologyDiffusion
