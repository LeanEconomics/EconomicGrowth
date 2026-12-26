/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.KRXDynamics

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
