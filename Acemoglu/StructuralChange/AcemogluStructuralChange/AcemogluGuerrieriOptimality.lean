/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStructuralChange.AcemogluGuerrieriEquilibrium
import AcemogluStructuralChange.HouseholdNecessity

/-!
# Acemoglu–Guerrieri: optimality and uniqueness of the dynamic equilibrium

Acemoglu, *Introduction to Modern Economic Growth*, §20.2.2, MS pp. 827–833. The equilibrium
conditions of MS p. 831 (`AcemogluGuerrieriEquilibrium`) imply the optimising behaviour in the
definition of MS p. 827, and they determine the equilibrium.

* `acemogluGuerrieri_firms_optimal`: at a static allocation the final-good producer and both
  intermediate sectors maximise profits (which are zero); `acemogluGuerrieri_output_le_cost`:
  `Y = rK + wL`, and no other allocation produces more than its cost.
* `acemogluGuerrieri_household_optimal`: the household's plan is optimal (Chapter 8's
  `HouseholdOptimal`; CRRA utility, logarithmic for `θ = 1`), by sufficiency of the Euler equation
  and the transversality condition.
* `acemogluGuerrieri_equilibrium_unique`: two dynamic equilibria with the same initial state
  coincide on `[0, ∞)`. This is global: it needs neither (20.64) nor closeness to the constant
  growth path nor convergence.
-/

namespace Acemoglu.StructuralChange

open Real Filter Topology Set
open AcemogluGuerrieri Acemoglu.NeoclassicalGrowth AKMM.ContinuousTime

section AcemogluGuerrieriOptimality

variable {E : AcemogluGuerrieri}

/-- A cost-share form of the AM–GM inequality for Cobb–Douglas technologies: at factor prices
equal to the values of the marginal products at `(K, L)`, no `(k, l) ≥ 0` earns positive
profits. -/
theorem acemogluGuerrieri_sector_profit {α A K L p k l : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hp : 0 < p) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    p * sectorOutput α A k l ≤
      p * α * (sectorOutput α A K L / K) * k + p * (1 - α) * (sectorOutput α A K L / L) * l := by
  have hY := acemogluGuerrieri_sectorOutput_pos (α := α) hA hK hL
  have h := geom_mean_le_arith_mean2_weighted h0.le (by linarith : 0 ≤ 1 - α)
    (div_nonneg hk hK.le) (div_nonneg hl hL.le) (by ring)
  have e : sectorOutput α A k l =
      sectorOutput α A K L * ((k / K) ^ α * (l / L) ^ (1 - α)) := by
    unfold sectorOutput
    rw [div_rpow hk hK.le, div_rpow hl hL.le]
    field_simp
  rw [e]
  calc p * (sectorOutput α A K L * ((k / K) ^ α * (l / L) ^ (1 - α)))
      ≤ p * (sectorOutput α A K L * (α * (k / K) + (1 - α) * (l / L))) := by gcongr
    _ = _ := by field_simp

/-- `t^q ≥ 1 + q(t − 1)` for `q < 0`, `t > 0`. -/
theorem acemogluGuerrieri_bernoulli_neg {q t : ℝ} (hq : q < 0) (ht : 0 < t) :
    1 + q * (t - 1) ≤ t ^ q := by
  rw [rpow_def_of_pos ht]
  have h1 := add_one_le_exp (log t * q)
  have h2 := log_le_sub_one_of_pos ht
  nlinarith

/-- `t^q ≤ 1 + q(t − 1)` for `0 < q < 1`, `t > 0`. -/
theorem acemogluGuerrieri_bernoulli_pos {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    t ^ q ≤ 1 + q * (t - 1) := by
  have := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith) hq.le hq1.le
  rwa [add_sub_cancel] at this

/-- Weighted power means: `(ω₁t₁^q + ω₂t₂^q)^{1/q} ≤ ω₁t₁ + ω₂t₂` for `q < 1`, `q ≠ 0`,
`ω₁ + ω₂ = 1`. -/
theorem acemogluGuerrieri_power_mean {q ω₁ ω₂ t₁ t₂ : ℝ} (hq1 : q < 1) (hq0 : q ≠ 0)
    (h1 : 0 < ω₁) (h2 : 0 < ω₂) (hs : ω₁ + ω₂ = 1) (p1 : 0 < t₁) (p2 : 0 < t₂) :
    (ω₁ * t₁ ^ q + ω₂ * t₂ ^ q) ^ (1 / q) ≤ ω₁ * t₁ + ω₂ * t₂ := by
  set T := ω₁ * t₁ + ω₂ * t₂ with hT
  have pT : 0 < T := by positivity
  have e : ω₁ * t₁ ^ q + ω₂ * t₂ ^ q = T ^ q * (ω₁ * (t₁ / T) ^ q + ω₂ * (t₂ / T) ^ q) := by
    rw [div_rpow p1.le pT.le, div_rpow p2.le pT.le]; field_simp
  have hsum : ω₁ * (1 + q * (t₁ / T - 1)) + ω₂ * (1 + q * (t₂ / T - 1)) = 1 := by
    have : ω₁ * (t₁ / T) + ω₂ * (t₂ / T) = 1 := by rw [hT]; field_simp
    linear_combination (1 - q) * hs + q * this
  have q1 : 0 < t₁ / T := by positivity
  have q2 : 0 < t₂ / T := by positivity
  have hS : (ω₁ * (t₁ / T) ^ q + ω₂ * (t₂ / T) ^ q) ^ (1 / q) ≤ 1 := by
    rcases lt_or_gt_of_ne hq0 with hq | hq
    · refine rpow_le_one_of_one_le_of_nonpos ?_ (one_div_neg.2 hq).le
      rw [← hsum]
      gcongr
      · exact acemogluGuerrieri_bernoulli_neg hq q1
      · exact acemogluGuerrieri_bernoulli_neg hq q2
    · refine rpow_le_one (by positivity) ?_ (by positivity)
      rw [← hsum]
      gcongr
      · exact acemogluGuerrieri_bernoulli_pos hq hq1 q1
      · exact acemogluGuerrieri_bernoulli_pos hq hq1 q2
  rw [e, mul_rpow (by positivity) (by positivity), ← rpow_mul pT.le,
    mul_one_div_cancel hq0, rpow_one]
  exact mul_le_of_le_one_right pT.le hS

/-- The final-good producer: at the prices (20.41), `p₁ = γ(Y/Y₁)^{1/ε}`,
`p₂ = (1−γ)(Y/Y₂)^{1/ε}`, no input bundle earns positive profits, and the bundle `(Y₁, Y₂)`
earns zero (`ε ≠ 1`). -/
theorem acemogluGuerrieri_final_profit (hv : E.Valid) (hε : E.ε ≠ 1) {y₁ y₂ x₁ x₂ : ℝ}
    (h1 : 0 < y₁) (h2 : 0 < y₂) (p1 : 0 < x₁) (p2 : 0 < x₂) :
    E.cesOutput x₁ x₂ ≤ E.γ * (E.cesOutput y₁ y₂ / y₁) ^ (1 / E.ε) * x₁ +
        (1 - E.γ) * (E.cesOutput y₁ y₂ / y₂) ^ (1 / E.ε) * x₂ ∧
      E.cesOutput y₁ y₂ = E.γ * (E.cesOutput y₁ y₂ / y₁) ^ (1 / E.ε) * y₁ +
        (1 - E.γ) * (E.cesOutput y₁ y₂ / y₂) ^ (1 / E.ε) * y₂ := by
  have he := hv.ε_pos
  have hγ := hv.γ_pos
  have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have hY := acemogluGuerrieri_cesOutput_pos hv h1 h2
  have hYr := acemogluGuerrieri_cesOutput_rpow hv hε h1 h2
  set Y := E.cesOutput y₁ y₂
  set q := (E.ε - 1) / E.ε with hq
  have hq1 : q < 1 := by rw [hq, div_lt_one he]; linarith
  have hq0 : q ≠ 0 := div_ne_zero (sub_ne_zero.2 hε) he.ne'
  have hie : 1 / E.ε = 1 - q := by rw [hq]; field_simp; ring
  have hqi : E.ε / (E.ε - 1) = 1 / q := by rw [hq]; simp
  have price : ∀ {y : ℝ}, 0 < y → (Y / y) ^ (1 / E.ε) = (y / Y) ^ q * (Y / y) := by
    intro y hy
    rw [hie, sub_eq_add_neg, rpow_add (by positivity), rpow_one, rpow_neg (by positivity),
      ← inv_rpow (by positivity), inv_div]
    ring
  have hw : E.γ * (y₁ / Y) ^ q + (1 - E.γ) * (y₂ / Y) ^ q = 1 := by
    rw [div_rpow h1.le hY.le, div_rpow h2.le hY.le]
    have := (rpow_pos_of_pos hY q).ne'
    field_simp
    exact hYr.symm
  have hm := acemogluGuerrieri_power_mean hq1 hq0 (ω₁ := E.γ * (y₁ / Y) ^ q)
    (ω₂ := (1 - E.γ) * (y₂ / Y) ^ q) (by positivity) (by positivity) hw
    (t₁ := x₁ / y₁) (t₂ := x₂ / y₂) (by positivity) (by positivity)
  rw [price h1, price h2]
  constructor
  · have e : E.cesOutput x₁ x₂ = Y * (E.γ * (y₁ / Y) ^ q * (x₁ / y₁) ^ q +
        (1 - E.γ) * (y₂ / Y) ^ q * (x₂ / y₂) ^ q) ^ (1 / q) := by
      have e1 : E.γ * (y₁ / Y) ^ q * (x₁ / y₁) ^ q + (1 - E.γ) * (y₂ / Y) ^ q * (x₂ / y₂) ^ q =
          (Y ^ q)⁻¹ * (E.γ * x₁ ^ q + (1 - E.γ) * x₂ ^ q) := by
        rw [div_rpow h1.le hY.le, div_rpow h2.le hY.le, div_rpow p1.le h1.le,
          div_rpow p2.le h2.le]
        field_simp
      rw [e1, mul_rpow (by positivity) (by positivity), inv_rpow (by positivity),
        ← rpow_mul hY.le, mul_one_div_cancel hq0, rpow_one, ← hqi]
      unfold cesOutput
      rw [← hq]
      field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_left hm hY.le).trans (le_of_eq ?_)
    field_simp
  · field_simp
    linear_combination -hw

/-- Firms' side of the equilibrium definition, MS p. 827: at a static allocation with the prices
`p₁ = γ(Y/Y₁)^{1/ε}`, `p₂ = (1−γ)(Y/Y₂)^{1/ε}` of (20.41), the final-good producer and both
intermediate sectors maximise profits, which are zero. -/
theorem acemogluGuerrieri_firms_optimal (hv : E.Valid) (hε : E.ε ≠ 1)
    {K L A₁ A₂ K₁ K₂ L₁ L₂ w r : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (h : AcemogluGuerrieriStaticAllocation E K L A₁ A₂ K₁ K₂ L₁ L₂ w r) :
    ∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧
      (∀ x₁ x₂, 0 < x₁ → 0 < x₂ → E.cesOutput x₁ x₂ - p₁ * x₁ - p₂ * x₂ ≤ 0) ∧
      E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ - p₁ * sectorOutput E.α₁ A₁ K₁ L₁ -
        p₂ * sectorOutput E.α₂ A₂ K₂ L₂ = 0 ∧
      (∀ k l, 0 ≤ k → 0 ≤ l → p₁ * sectorOutput E.α₁ A₁ k l - w * l - r * k ≤ 0) ∧
      p₁ * sectorOutput E.α₁ A₁ K₁ L₁ - w * L₁ - r * K₁ = 0 ∧
      (∀ k l, 0 ≤ k → 0 ≤ l → p₂ * sectorOutput E.α₂ A₂ k l - w * l - r * k ≤ 0) ∧
      p₂ * sectorOutput E.α₂ A₂ K₂ L₂ - w * L₂ - r * K₂ = 0 := by
  have pK₁ := h.K₁_pos; have pK₂ := h.K₂_pos; have pL₁ := h.L₁_pos; have pL₂ := h.L₂_pos
  have hγ := hv.γ_pos
  have hγ1 : 0 < 1 - E.γ := by linarith [hv.γ_lt_one]
  have ha := hv.α₁_pos
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  have ha1' : E.α₁ < 1 := by linarith [hv.α₁_lt_α₂, hv.α₂_lt_one]
  have p1 := acemogluGuerrieri_sectorOutput_pos (α := E.α₁) hA₁ pK₁ pL₁
  have p2 := acemogluGuerrieri_sectorOutput_pos (α := E.α₂) hA₂ pK₂ pL₂
  have pY : 0 < E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ := acemogluGuerrieri_cesOutput_pos hv p1 p2
  have w1 := h.wage₁; have w2 := h.wage₂; have r1 := h.rent₁; have r2 := h.rent₂
  have hf : ∀ x₁ x₂ : ℝ, 0 < x₁ → 0 < x₂ → _ := fun x₁ x₂ q1 q2 =>
    acemogluGuerrieri_final_profit (x₁ := x₁) (x₂ := x₂) hv hε p1 p2 q1 q2
  change ∀ x₁ x₂ : ℝ, 0 < x₁ → 0 < x₂ → E.cesOutput x₁ x₂ ≤
      E.γ * (E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ / sectorOutput E.α₁ A₁ K₁ L₁) ^ (1 / E.ε) * x₁ +
      (1 - E.γ) * (E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ / sectorOutput E.α₂ A₂ K₂ L₂) ^ (1 / E.ε) *
        x₂ ∧ E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ =
      E.γ * (E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ / sectorOutput E.α₁ A₁ K₁ L₁) ^ (1 / E.ε) *
        sectorOutput E.α₁ A₁ K₁ L₁ +
      (1 - E.γ) * (E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ / sectorOutput E.α₂ A₂ K₂ L₂) ^ (1 / E.ε) *
        sectorOutput E.α₂ A₂ K₂ L₂ at hf
  set p₁ := E.γ * (E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ / sectorOutput E.α₁ A₁ K₁ L₁) ^ (1 / E.ε)
    with hp₁
  set p₂ := (1 - E.γ) *
    (E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ / sectorOutput E.α₂ A₂ K₂ L₂) ^ (1 / E.ε) with hp₂
  have q1 : 0 < p₁ := by positivity
  have q2 : 0 < p₂ := by positivity
  have w1' : w = p₁ * (1 - E.α₁) * (sectorOutput E.α₁ A₁ K₁ L₁ / L₁) := by rw [w1, hp₁]; ring
  have w2' : w = p₂ * (1 - E.α₂) * (sectorOutput E.α₂ A₂ K₂ L₂ / L₂) := by rw [w2, hp₂]; ring
  have r1' : r = p₁ * E.α₁ * (sectorOutput E.α₁ A₁ K₁ L₁ / K₁) := by rw [r1, hp₁]; ring
  have r2' : r = p₂ * E.α₂ * (sectorOutput E.α₂ A₂ K₂ L₂ / K₂) := by rw [r2, hp₂]; ring
  refine ⟨p₁, p₂, q1, q2, fun x₁ x₂ y1 y2 => by linarith [(hf x₁ x₂ y1 y2).1],
    by linarith [(hf _ _ p1 p2).2], fun k l hk hl => ?_, ?_, fun k l hk hl => ?_, ?_⟩
  · have := acemogluGuerrieri_sector_profit ha ha1' hA₁ pK₁ pL₁ q1 hk hl
    rw [← w1', ← r1'] at this
    linarith
  · rw [show w * L₁ = p₁ * (1 - E.α₁) * (sectorOutput E.α₁ A₁ K₁ L₁ / L₁) * L₁ by rw [← w1'],
      show r * K₁ = p₁ * E.α₁ * (sectorOutput E.α₁ A₁ K₁ L₁ / K₁) * K₁ by rw [← r1']]
    field_simp
    ring
  · have := acemogluGuerrieri_sector_profit ha2 hv.α₂_lt_one hA₂ pK₂ pL₂ q2 hk hl
    rw [← w2', ← r2'] at this
    linarith
  · rw [show w * L₂ = p₂ * (1 - E.α₂) * (sectorOutput E.α₂ A₂ K₂ L₂ / L₂) * L₂ by rw [← w2'],
      show r * K₂ = p₂ * E.α₂ * (sectorOutput E.α₂ A₂ K₂ L₂ / K₂) * K₂ by rw [← r2']]
    field_simp
    ring

/-- At a static allocation final output is exhausted by factor payments, `Y = rK + wL`, and no
other positive allocation of any quantities `(K', L')` produces more than its cost `rK' + wL'` at
the equilibrium factor prices. -/
theorem acemogluGuerrieri_output_le_cost (hv : E.Valid) (hε : E.ε ≠ 1)
    {K L A₁ A₂ K₁ K₂ L₁ L₂ w r : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (h : AcemogluGuerrieriStaticAllocation E K L A₁ A₂ K₁ K₂ L₁ L₂ w r) :
    E.finalOutput A₁ A₂ K₁ K₂ L₁ L₂ = r * K + w * L ∧
      ∀ k₁ k₂ l₁ l₂, 0 < k₁ → 0 < k₂ → 0 < l₁ → 0 < l₂ →
        E.finalOutput A₁ A₂ k₁ k₂ l₁ l₂ ≤ r * (k₁ + k₂) + w * (l₁ + l₂) := by
  obtain ⟨p₁, p₂, -, -, f1, f2, s1, s2, s3, s4⟩ :=
    acemogluGuerrieri_firms_optimal hv hε hA₁ hA₂ h
  refine ⟨?_, fun k₁ k₂ l₁ l₂ q1 q2 q3 q4 => ?_⟩
  · rw [← h.clearK, ← h.clearL]; linarith
  · have h1 := f1 _ _ (acemogluGuerrieri_sectorOutput_pos (α := E.α₁) hA₁ q1 q3)
      (acemogluGuerrieri_sectorOutput_pos (α := E.α₂) hA₂ q2 q4)
    have h2 := s1 k₁ l₁ q1.le q3.le
    have h3 := s3 k₂ l₂ q2.le q4.le
    unfold finalOutput
    linarith

/-- The interest rate in (20.80) is continuous at `χ > 0`, `κ ∈ (0, 1)`; so is `Y/K`. -/
theorem acemogluGuerrieri_rates_continuousAt (hv : E.Valid) {χ κ : ℝ} (hχ : 0 < χ) (h0 : 0 < κ)
    (h1 : κ ≤ 1) :
    ContinuousAt (fun v : ℝ × ℝ => E.interestRate v.1 v.2) (χ, κ) ∧
      ContinuousAt (fun v : ℝ × ℝ => E.outputCapital v.1 v.2) (χ, κ) := by
  have hc := acemogluGuerrieri_c_pos hv
  have hγ := hv.γ_pos
  have ha := hv.α₁_pos
  have ha2 : 0 < E.α₂ := by linarith [hv.α₁_lt_α₂]
  have h1' : 0 ≤ (1 - κ) / κ := div_nonneg (by linarith) h0.le
  have k1 : 1 + E.c * ((1 - κ) / κ) ≠ 0 := by positivity
  have k2 : (1 + E.c * ((1 - κ) / κ))⁻¹ ≠ 0 := inv_ne_zero k1
  have k3 : 1 + E.α₁ / E.α₂ * ((1 - κ) / κ) ≠ 0 := by positivity
  have k4 : κ ≠ 0 := h0.ne'
  have k5 : χ ≠ 0 := hχ.ne'
  have k6 : E.γ ^ (E.ε / (E.ε - 1)) * (1 + E.α₁ / E.α₂ * ((1 - κ) / κ)) ^ (E.ε / (E.ε - 1)) ≠
      0 := by positivity
  have hl : ContinuousAt (fun v : ℝ × ℝ => E.lam v.2) (χ, κ) := by
    unfold AcemogluGuerrieri.lam
    exact ((continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.sub continuousAt_snd).div continuousAt_snd k4))).inv₀ k1)
  have hη : ContinuousAt (fun v : ℝ × ℝ => E.eta v.2) (χ, κ) := by
    unfold AcemogluGuerrieri.eta
    exact continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.sub continuousAt_snd).div continuousAt_snd k4))).rpow_const
        (Or.inl k3))
  have hl' := hl.rpow_const (p := 1 - E.α₁) (Or.inl k2)
  have hχ' := (continuousAt_fst (p := (χ, κ))).rpow_const (p := -(1 - E.α₁)) (Or.inl k5)
  constructor
  · unfold AcemogluGuerrieri.interestRate
    exact (((continuousAt_const.mul (hη.rpow_const (Or.inl k6))).mul hl').mul
      (continuousAt_snd.rpow_const (Or.inl k4))).mul hχ'
  · unfold AcemogluGuerrieri.outputCapital
    exact ((hl'.mul (continuousAt_snd.rpow_const (Or.inl k4))).mul hχ').mul hη

section Dynamic

variable {n a₁ a₂ ρ θ : ℝ} {L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ}

/-- The interest rate of a dynamic equilibrium is continuous on `[0, ∞)`. -/
theorem acemogluGuerrieri_equilibrium_r_continuousOn (hv : E.Valid) (hε : E.ε ≠ 1)
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) :
    ContinuousOn r (Ici 0) := by
  intro t ht
  have ht : 0 ≤ t := ht
  have hd := (exercise_20_16_1 hv hε h ht).1
  have h1 := (hasDerivAt_pi.1 hd 1).continuousAt
  have h2 := (hasDerivAt_pi.1 hd 2).continuousAt
  have hχ : 0 < E.detrended hv L A₁ A₂ K c t 1 := by
    have := h.K_pos t ht; have := h.L_pos t ht; have := h.A₁_pos t ht
    change 0 < E.chiOf (K t) (L t) (A₁ t)
    unfold AcemogluGuerrieri.chiOf; positivity
  have hc := (acemogluGuerrieri_rates_continuousAt hv hχ
    (acemogluGuerrieri_kappa_pos hv (K t) (L t) (A₁ t) (A₂ t))
    (acemogluGuerrieri_kappa_lt_one hv (K t) (L t) (A₁ t) (A₂ t)).le).1
  have := ContinuousAt.comp (f := fun s => (E.detrended hv L A₁ A₂ K c s 1,
    E.detrended hv L A₁ A₂ K c s 2)) hc (h1.prodMk h2)
  exact (this.continuousWithinAt (s := Ici 0)).congr
    (fun s hs => (exercise_20_16_1 hv hε h hs).2.2.2.1) (exercise_20_16_1 hv hε h ht).2.2.2.1

/-- The discounted marginal utility `e^{−ρt}c^{−θ}` decays at the rate `r`, and equals
`c(0)^{−θ}exp(−∫₀ᵗ r)`. -/
theorem acemogluGuerrieri_costate (hv : E.Valid) (hε : E.ε ≠ 1) (hθ : θ ≠ 0)
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt (fun s => c s ^ (-θ)) (-(r t - ρ) * c t ^ (-θ)) t ∧
      HasDerivAt (fun s => exp (-ρ * s) * c s ^ (-θ)) (-r t * (exp (-ρ * t) * c t ^ (-θ))) t ∧
      exp (-ρ * t) * c t ^ (-θ) = c 0 ^ (-θ) * exp (-∫ s in (0 : ℝ)..t, r s) := by
  have d1 : ∀ s, 0 ≤ s → HasDerivAt (fun s => c s ^ (-θ)) (-(r s - ρ) * c s ^ (-θ)) s := by
    intro s hs
    have pc := h.c_pos s hs
    refine ((h.euler s hs).rpow_const (p := -θ) (Or.inl pc.ne')).congr_deriv ?_
    rw [rpow_sub_one pc.ne']
    field_simp
  have d2 : ∀ s, 0 ≤ s → HasDerivAt (fun s => exp (-ρ * s) * c s ^ (-θ))
      (-r s * (exp (-ρ * s) * c s ^ (-θ))) s := by
    intro s hs
    have := ((hasDerivAt_id s).const_mul (-ρ)).exp.mul (d1 s hs)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  refine ⟨d1 t ht, d2 t ht, ?_⟩
  -- `R` extends `r` continuously to `ℝ`
  have hr := acemogluGuerrieri_equilibrium_r_continuousOn hv hε h
  have hR := krx_nec_rext_continuous hr
  have dI : ∀ s, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, krx_nec_rext r y) (krx_nec_rext r s) s :=
    fun s => (hR.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hint : ∫ s in (0 : ℝ)..t, r s = ∫ s in (0 : ℝ)..t, krx_nec_rext r s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    exact (krx_nec_rext_eq hs.1).symm
  have dG : ∀ s, 0 ≤ s → HasDerivAt (fun s => exp (-ρ * s) * c s ^ (-θ) *
      exp (∫ y in (0 : ℝ)..s, krx_nec_rext r y)) 0 s := by
    intro s hs
    refine ((d2 s hs).mul (dI s).exp).congr_deriv ?_
    rw [krx_nec_rext_eq hs]
    ring
  have hG := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (dG s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (dG s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [mul_zero, exp_zero, one_mul, intervalIntegral.integral_same, mul_one] at hG
  rw [hint, ← hG, mul_assoc, ← exp_add]
  simp

/-- The transversality condition in terms of marginal utility: `e^{−ρt}c^{−θ}K → 0`. -/
theorem acemogluGuerrieri_costate_tvc (hv : E.Valid) (hε : E.ε ≠ 1) (hθ : θ ≠ 0)
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) :
    Tendsto (fun t => exp (-ρ * t) * c t ^ (-θ) * K t) atTop (𝓝 0) := by
  have := h.tvc.const_mul (c 0 ^ (-θ))
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [(acemogluGuerrieri_costate hv hε hθ h ht).2.2]
  ring

end Dynamic

/-- A path with constant growth rate `g` on `[0, ∞)` is `X(0)e^{gt}`. -/
theorem acemogluGuerrieri_exp_path {X : ℝ → ℝ} {g t : ℝ}
    (hX : ∀ t, 0 ≤ t → HasDerivAt X (g * X t) t) (ht : 0 ≤ t) : X t = X 0 * exp (g * t) := by
  have dG : ∀ s, 0 ≤ s → HasDerivAt (fun s => X s * exp (-g * s)) 0 s := by
    intro s hs
    refine ((hX s hs).mul ((hasDerivAt_id s).const_mul (-g)).exp).congr_deriv ?_
    simp only [id]; ring
  have hG := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (dG s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (dG s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [mul_zero, exp_zero, mul_one] at hG
  rw [← hG, mul_assoc, ← exp_add]
  simp

/-- The instantaneous utility of (20.2): CRRA with elasticity `θ`, logarithmic at `θ = 1`. -/
noncomputable def acemogluGuerrieri_utility (θ c : ℝ) : ℝ :=
  if θ = 1 then log c else crraUtility θ c

theorem acemogluGuerrieri_utility_props {θ : ℝ} (hθ : 0 < θ) :
    ConcaveOn ℝ (Ioi 0) (acemogluGuerrieri_utility θ) ∧
      ∀ y, 0 < y → HasDerivAt (acemogluGuerrieri_utility θ) (y ^ (-θ)) y := by
  by_cases h : θ = 1
  · have e : acemogluGuerrieri_utility θ = log := by
      funext y; simp [acemogluGuerrieri_utility, h]
    rw [e]
    refine ⟨strictConcaveOn_log_Ioi.concaveOn, fun y hy => ?_⟩
    rw [h, rpow_neg_one]
    exact hasDerivAt_log hy.ne'
  · have e : acemogluGuerrieri_utility θ = crraUtility θ := by
      funext y; simp [acemogluGuerrieri_utility, h]
    rw [e]
    exact ⟨(krx_crra_strictConcave hθ h).concaveOn, fun y hy =>
      (continuousHamiltonian_crra_derivs h hy).1⟩

section Dynamic2

variable {n a₁ a₂ ρ θ : ℝ} {L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ}

/-- Acemoglu, MS pp. 827 and 830: in a dynamic equilibrium the representative household's plan
is optimal. With per-capita assets `a = K/L` it maximises `∫ e^{−(ρ−n)t}u(c(t))dt` ((20.2), `u`
CRRA with elasticity `θ > 0`, logarithmic for `θ = 1`) subject to `ȧ = (r − n)a + w − c` and the
no-Ponzi condition, in the catching-up sense of Chapter 8 (Euler equation and transversality
condition are sufficient: `household_sufficiency`). -/
theorem acemogluGuerrieri_household_optimal (hv : E.Valid) (hε : E.ε ≠ 1) (hθ : 0 < θ)
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r) :
    HouseholdOptimal ρ n (acemogluGuerrieri_utility θ) r w (K 0 / L 0) (fun t => K t / L t)
      c := by
  obtain ⟨hu, hu'⟩ := acemogluGuerrieri_utility_props hθ
  have hr := acemogluGuerrieri_equilibrium_r_continuousOn hv hε h
  refine krx_nec_optimal_congr (r := krx_nec_rext r) (fun t ht => (krx_nec_rext_eq ht).symm) ?_
  have hL := fun t (ht : 0 ≤ t) => acemogluGuerrieri_exp_path h.labour ht
  refine (household_sufficiency (a := fun t => K t / L t) (μ := fun t => c t ^ (-θ))
    (u' := fun y => y ^ (-θ))
    (krx_nec_rext_continuous hr) hu hu' (fun y hy => rpow_pos_of_pos hy _) rfl h.c_pos
    (fun t ht => (h.euler t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
    (fun t _ => rfl) (fun t ht => ?_) ?_).2
  · have pL := h.L_pos t ht
    refine ((h.resource t ht).div (h.labour t ht) pL.ne').congr_deriv ?_
    rw [(acemogluGuerrieri_output_le_cost hv hε (h.A₁_pos t ht) (h.A₂_pos t ht)
      (h.static t ht)).1, krx_nec_rext_eq ht]
    field_simp
    ring
  · rw [krx_nec_rext_eq ht]
    exact (acemogluGuerrieri_costate hv hε hθ.ne' h ht).1
  · have := (acemogluGuerrieri_costate_tvc hv hε hθ.ne' h).div_const (L 0)
    rw [zero_div] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have p0 := h.L_pos 0 le_rfl
    rw [hL t ht, show -(ρ - n) * t = -ρ * t + n * t by ring, exp_add]
    field_simp

end Dynamic2

section Uniqueness

variable {n a₁ a₂ ρ θ : ℝ} {L A₁ A₂ K c K₁ K₂ L₁ L₂ w r : ℝ → ℝ}
  {L' A₁' A₂' K' c' K₁' K₂' L₁' L₂' w' r' : ℝ → ℝ}

/-- **Uniqueness of the dynamic equilibrium** (Proposition 20.11, "unique", MS p. 833, for a given
initial state). Two dynamic equilibria on `[0, ∞)` with the same initial labour, technology and
capital coincide at every date `t ≥ 0`: same capital, consumption, factor allocation, wage and
interest rate. No restriction on the initial state, no closeness to the constant growth path and
no convergence is assumed. (Proof: with `M = e^{−ρt}c^{−θ}`, the function `(M − M')(K' − K)` is
nonincreasing, because output is at most its cost at the other equilibrium's factor prices and
marginal utility is decreasing; it starts at `0`, and by the two transversality conditions its
limit is at least `0`.) -/
theorem acemogluGuerrieri_equilibrium_unique (hv : E.Valid) (hε : E.ε ≠ 1) (hθ : 0 < θ)
    (h : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L A₁ A₂ K c K₁ K₂ L₁ L₂ w r)
    (h' : AcemogluGuerrieriEquilibrium E n a₁ a₂ ρ θ L' A₁' A₂' K' c' K₁' K₂' L₁' L₂' w' r')
    (hL0 : L' 0 = L 0) (hA₁0 : A₁' 0 = A₁ 0) (hA₂0 : A₂' 0 = A₂ 0) (hK0 : K' 0 = K 0) {t : ℝ}
    (ht : 0 ≤ t) :
    K' t = K t ∧ c' t = c t ∧ K₁' t = K₁ t ∧ K₂' t = K₂ t ∧ L₁' t = L₁ t ∧ L₂' t = L₂ t ∧
      w' t = w t ∧ r' t = r t := by
  have eL : ∀ s, 0 ≤ s → L' s = L s := fun s hs => by
    rw [acemogluGuerrieri_exp_path h'.labour hs, acemogluGuerrieri_exp_path h.labour hs, hL0]
  have eA₁ : ∀ s, 0 ≤ s → A₁' s = A₁ s := fun s hs => by
    rw [acemogluGuerrieri_exp_path h'.tech₁ hs, acemogluGuerrieri_exp_path h.tech₁ hs, hA₁0]
  have eA₂ : ∀ s, 0 ≤ s → A₂' s = A₂ s := fun s hs => by
    rw [acemogluGuerrieri_exp_path h'.tech₂ hs, acemogluGuerrieri_exp_path h.tech₂ hs, hA₂0]
  set Y : ℝ → ℝ := fun s => E.finalOutput (A₁ s) (A₂ s) (K₁ s) (K₂ s) (L₁ s) (L₂ s) with hYdef
  set Y' : ℝ → ℝ := fun s => E.finalOutput (A₁ s) (A₂ s) (K₁' s) (K₂' s) (L₁' s) (L₂' s)
    with hY'def
  have st' : ∀ s, 0 ≤ s → AcemogluGuerrieriStaticAllocation E (K' s) (L s) (A₁ s) (A₂ s)
      (K₁' s) (K₂' s) (L₁' s) (L₂' s) (w' s) (r' s) := fun s hs => by
    have := h'.static s hs
    rwa [eL s hs, eA₁ s hs, eA₂ s hs] at this
  -- output is below its cost at the other equilibrium's prices
  have c1 : ∀ s, 0 ≤ s → Y' s - Y s ≤ r s * (K' s - K s) := fun s hs => by
    have h1 := acemogluGuerrieri_output_le_cost hv hε (h.A₁_pos s hs) (h.A₂_pos s hs)
      (h.static s hs)
    have q := st' s hs
    have h2 := h1.2 _ _ _ _ q.K₁_pos q.K₂_pos q.L₁_pos q.L₂_pos
    rw [q.clearK, q.clearL] at h2
    have h3 := h1.1
    simp only [hYdef, hY'def]
    linarith
  have c2 : ∀ s, 0 ≤ s → Y s - Y' s ≤ r' s * (K s - K' s) := fun s hs => by
    have h1 := acemogluGuerrieri_output_le_cost hv hε (h.A₁_pos s hs) (h.A₂_pos s hs) (st' s hs)
    have q := h.static s hs
    have h2 := h1.2 _ _ _ _ q.K₁_pos q.K₂_pos q.L₁_pos q.L₂_pos
    rw [q.clearK, q.clearL] at h2
    have h3 := h1.1
    simp only [hYdef, hY'def]
    linarith
  have dK : ∀ s, 0 ≤ s → HasDerivAt K (Y s - L s * c s) s := h.resource
  have dK' : ∀ s, 0 ≤ s → HasDerivAt K' (Y' s - L s * c' s) s := fun s hs => by
    have := h'.resource s hs
    rwa [eL s hs, eA₁ s hs, eA₂ s hs] at this
  set M : ℝ → ℝ := fun s => exp (-ρ * s) * c s ^ (-θ) with hM
  set M' : ℝ → ℝ := fun s => exp (-ρ * s) * c' s ^ (-θ) with hM'
  have pM : ∀ s, 0 ≤ s → 0 < M s := fun s hs => by
    have := h.c_pos s hs; positivity
  have pM' : ∀ s, 0 ≤ s → 0 < M' s := fun s hs => by
    have := h'.c_pos s hs; positivity
  have dM : ∀ s, 0 ≤ s → HasDerivAt M (-r s * M s) s := fun s hs =>
    (acemogluGuerrieri_costate hv hε hθ.ne' h hs).2.1
  have dM' : ∀ s, 0 ≤ s → HasDerivAt M' (-r' s * M' s) s := fun s hs =>
    (acemogluGuerrieri_costate hv hε hθ.ne' h' hs).2.1
  have mono : ∀ s, 0 ≤ s → 0 ≤ (M s - M' s) * (c' s - c s) ∧
      ((M s - M' s) * (c' s - c s) = 0 → c' s = c s) := fun s hs => by
    have pc := h.c_pos s hs
    have pc' := h'.c_pos s hs
    have e : M s - M' s = exp (-ρ * s) * (c s ^ (-θ) - c' s ^ (-θ)) := by
      simp only [hM, hM']; ring
    have pe := exp_pos (-ρ * s)
    rcases lt_trichotomy (c s) (c' s) with hlt | heq | hgt
    · have := rpow_lt_rpow_of_neg pc hlt (neg_lt_zero.2 hθ)
      have : 0 < (M s - M' s) * (c' s - c s) := by
        rw [e]; exact mul_pos (mul_pos pe (by linarith)) (by linarith)
      exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
    · exact ⟨by rw [heq]; simp, fun _ => heq.symm⟩
    · have := rpow_lt_rpow_of_neg pc' hgt (neg_lt_zero.2 hθ)
      have : 0 < (M s - M' s) * (c' s - c s) := by
        rw [e]; exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg pe (by linarith))
          (by linarith)
      exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  set V : ℝ → ℝ := fun s => (M s - M' s) * (K' s - K s) with hV
  have dV : ∀ s, 0 ≤ s → HasDerivAt V (M s * (Y' s - Y s - r s * (K' s - K s)) +
      M' s * (Y s - Y' s - r' s * (K s - K' s)) - L s * ((M s - M' s) * (c' s - c s))) s := by
    intro s hs
    refine (((dM s hs).sub (dM' s hs)).mul ((dK' s hs).sub (dK s hs))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hanti : AntitoneOn V (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs => (dV s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dV s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs : 0 ≤ s := interior_subset hs
    rw [(dV s hs).deriv]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (pM s hs).le (sub_nonpos.2 (c1 s hs))
    have h2 := mul_nonpos_of_nonneg_of_nonpos (pM' s hs).le (sub_nonpos.2 (c2 s hs))
    have h3 := mul_nonneg (h.L_pos s hs).le (mono s hs).1
    linarith
  have hV0 : V 0 = 0 := by simp [hV, hK0]
  have hlow : Tendsto (fun s => -(M s * K s + M' s * K' s)) atTop (𝓝 0) := by
    have := ((acemogluGuerrieri_costate_tvc hv hε hθ.ne' h).add
      (acemogluGuerrieri_costate_tvc hv hε hθ.ne' h')).neg
    rwa [add_zero, neg_zero] at this
  have hVz : ∀ s, 0 ≤ s → V s = 0 := by
    intro s hs
    refine le_antisymm (hV0 ▸ hanti (mem_Ici.2 le_rfl) hs hs) ?_
    refine le_of_tendsto hlow ?_
    filter_upwards [eventually_ge_atTop s] with T hT
    have hT0 := hs.trans hT
    refine le_trans ?_ (hanti hs hT0 hT)
    have h1 := mul_pos (pM T hT0) (h'.K_pos T hT0)
    have h2 := mul_pos (pM' T hT0) (h.K_pos T hT0)
    simp only [hV]
    linarith
  -- hence every nonpositive term of the derivative vanishes for `s > 0`
  have hzero : ∀ s, 0 < s → c' s = c s ∧ Y' s - Y s - r s * (K' s - K s) = 0 := by
    intro s hs
    have e : V =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hs] with u hu using hVz u (le_of_lt hu)
    have hd := (dV s hs.le).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq e)
    have h1 := mul_nonpos_of_nonneg_of_nonpos (pM s hs.le).le (sub_nonpos.2 (c1 s hs.le))
    have h2 := mul_nonpos_of_nonneg_of_nonpos (pM' s hs.le).le (sub_nonpos.2 (c2 s hs.le))
    have h3 := mul_nonneg (h.L_pos s hs.le).le (mono s hs.le).1
    have h4 : L s * ((M s - M' s) * (c' s - c s)) = 0 := by linarith
    have h5 : M s * (Y' s - Y s - r s * (K' s - K s)) = 0 := by linarith
    exact ⟨(mono s hs.le).2 ((mul_eq_zero.1 h4).resolve_left (h.L_pos s hs.le).ne'),
      (mul_eq_zero.1 h5).resolve_left (pM s hs.le).ne'⟩
  have hK : ∀ s, 0 ≤ s → K' s = K s := by
    intro s hs
    have hc := constant_of_has_deriv_right_zero (f := fun u => M u * (K' u - K u)) (a := 0)
      (b := s) (fun u hu => ((dM u hu.1).mul ((dK' u hu.1).sub
        (dK u hu.1))).continuousAt.continuousWithinAt) (fun u hu => by
          have hd := (dM u hu.1).mul ((dK' u hu.1).sub (dK u hu.1))
          refine (hd.congr_deriv ?_).hasDerivWithinAt
          simp only [Pi.sub_apply]
          rcases hu.1.eq_or_lt with h0 | h0
          · -- at `0`: `K' = K` and, by continuity, `c' = c`
            subst h0
            have hc0 : c' 0 = c 0 := by
              have t1 := ((h'.euler 0 le_rfl).continuousAt.tendsto).mono_left
                (nhdsWithin_le_nhds (s := Ioi 0))
              have t2 := ((h.euler 0 le_rfl).continuousAt.tendsto).mono_left
                (nhdsWithin_le_nhds (s := Ioi 0))
              refine tendsto_nhds_unique (t1.congr' ?_) t2
              filter_upwards [self_mem_nhdsWithin] with u hu using (hzero u hu).1
            have h1 := c1 0 le_rfl
            have h2 := c2 0 le_rfl
            rw [hK0, sub_self, mul_zero] at h1 h2
            rw [hK0, hc0]
            have : Y' 0 = Y 0 := by linarith
            rw [this]; ring
          · obtain ⟨z1, z2⟩ := hzero u h0
            rw [z1]
            linear_combination M u * z2) s ⟨hs, le_rfl⟩
    simp only [hK0, sub_self, mul_zero] at hc
    exact sub_eq_zero.1 ((mul_eq_zero.1 hc).resolve_left (pM s hs).ne')
  have hc : c' t = c t := by
    rcases ht.eq_or_lt with h0 | h0
    · subst h0
      have t1 := ((h'.euler 0 le_rfl).continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      have t2 := ((h.euler 0 le_rfl).continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      refine tendsto_nhds_unique (t1.congr' ?_) t2
      filter_upwards [self_mem_nhdsWithin] with u hu using (hzero u hu).1
    · exact (hzero t h0).1
  have hKt := hK t ht
  have s1 := st' t ht
  rw [hKt] at s1
  have s2 := h.static t ht
  obtain ⟨e1, e2, e3, e4, -, -⟩ := acemogluGuerrieri_static_allocation_unique hv hε
    (h.A₁_pos t ht) (h.A₂_pos t ht) s1
  obtain ⟨g1, g2, g3, g4, -, -⟩ := acemogluGuerrieri_static_allocation_unique hv hε
    (h.A₁_pos t ht) (h.A₂_pos t ht) s2
  have f1 := e1.trans g1.symm
  have f2 := e2.trans g2.symm
  have f3 := e3.trans g3.symm
  have f4 := e4.trans g4.symm
  refine ⟨hKt, hc, f1, f2, f3, f4, ?_, ?_⟩
  · rw [s1.wage₁, s2.wage₁, f1, f2, f3, f4]
  · rw [s1.rent₁, s2.rent₁, f1, f2, f3, f4]

end Uniqueness

end AcemogluGuerrieriOptimality

end Acemoglu.StructuralChange
