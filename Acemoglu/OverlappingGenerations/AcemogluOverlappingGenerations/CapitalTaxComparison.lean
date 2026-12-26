/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.WorkBothPeriods

/-! # Exercise 9.31: capital-income taxation with infinitely lived agents and in OLG

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 9.31, MS pp. 380–381. Technology
`Y = AK^{1−α}L^α` with `L = 1`, so `Y(k) = Ak^{1−α}`, `w(k) = αAk^{1−α}`,
`R(k) = (1−α)Ak^{1−α}/k` (the marginal product `(1−α)Ak^{−α}` for `k > 0`), full depreciation.
Capital income is taxed at `τ < 1` (a subsidy if `τ < 0`) and the revenue is used for
government consumption.

* **Infinitely lived agents**, `Σ βᵗ ln c(t)`. The competitive equilibrium is described by the
  budget `k(t+1) = (1−τ)R(k(t))k(t) + w(k(t)) − c(t)`, the Euler equation
  `c(t+1) = β(1−τ)R(k(t+1))c(t)` and the transversality condition `βᵗk(t+1)/c(t) → 0`
  (`CapTaxRamseyEqm`). From every `k(0) > 0` the path with saving rate
  `σ = β(1−τ)(1−α)` out of output, `k(t+1) = σY(k(t))`, `c(t) = (1 − τ(1−α) − σ)Y(k(t))`, is
  such an equilibrium (`capTax_ramsey_exists`). It converges monotonically to
  `k* = (σA)^{1/α}` (`capTax_ramsey_steady`), and a higher tax lowers steady-state output
  (`capTax_ramsey_output_anti`) and output at every date `t ≥ 1` from the same `k(0)`
  (`capTax_ramsey_path_anti`).
* **Overlapping generations**, `ln c_y + β ln c_o`, working when young and consuming the
  after-tax return on saving when old. The household saves `βw/(1+β)` whatever the tax
  (`capTax_olg_optimal_iff`). In equilibrium `k(t+1) = βαAk(t)^{1−α}/(1+β)` (`capTax_olg_law`),
  so the equilibrium capital and output paths do not depend on `τ`
  (`capTax_olg_independent`). Equilibria exist (`capTax_olg_exists`), and the steady state is
  `k* = (βαA/(1+β))^{1/α}` for every `τ` (`capTax_olg_steady`).
* Exercise 9.31(1), both halves together (`exercise_9_31`). Part (2) asks for an interpretation
  and is not formalised.
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Solow1956.Neoclassical

section CapTax

/-- Output per worker `Y(k) = Ak^{1−α}`. -/
noncomputable def capTaxOutput (A α k : ℝ) : ℝ := A * k ^ (1 - α)

/-- The wage `w(k) = αAk^{1−α}`. -/
noncomputable def capTaxWage (A α k : ℝ) : ℝ := α * (A * k ^ (1 - α))

/-- The rental rate `R(k) = (1−α)Ak^{1−α}/k` (equal to `(1−α)Ak^{−α}` for `k > 0`). -/
noncomputable def capTaxRent (A α k : ℝ) : ℝ := (1 - α) * (A * k ^ (1 - α)) / k

/-- Exercise 9.31, infinitely lived agents: positive capital and consumption, the budget, the
Euler equation for `ln c` with after-tax return `(1−τ)R`, and the transversality condition. -/
def CapTaxRamseyEqm (A α β τ : ℝ) (k c : ℕ → ℝ) : Prop :=
  (∀ t, 0 < k t ∧ 0 < c t ∧
    k (t + 1) = (1 - τ) * capTaxRent A α (k t) * k t + capTaxWage A α (k t) - c t ∧
    c (t + 1) = β * (1 - τ) * capTaxRent A α (k (t + 1)) * c t) ∧
  Tendsto (fun t => β ^ t * k (t + 1) / c t) atTop (𝓝 0)

/-- The steady state of `k = Bk^{1−α}` is `B^{1/α}`. -/
theorem capTax_steady_iff {α B k : ℝ} (hα0 : 0 < α) (hB : 0 < B) (hk : 0 < k) :
    k = B * k ^ (1 - α) ↔ k = B ^ (1 / α) := by
  have h := workBoth_steady_iff (α := 1 - α) (by linarith) hB hk
  rwa [sub_sub_cancel] at h

/-- Exercise 9.31(1), infinitely lived agents: from every `k(0) > 0` the path
`k(t+1) = β(1−τ)(1−α)Y(k(t))`, `c(t) = (1 − τ(1−α) − β(1−τ)(1−α))Y(k(t))` is a competitive
equilibrium (budget, Euler equation and transversality condition hold). -/
theorem capTax_ramsey_exists {A α β τ k0 : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hτ1 : τ < 1) (hk0 : 0 < k0) :
    ∃ k c : ℕ → ℝ, CapTaxRamseyEqm A α β τ k c ∧ k 0 = k0 ∧
      ∀ t, k (t + 1) = β * (1 - τ) * (1 - α) * capTaxOutput A α (k t) ∧
        c t = (1 - τ * (1 - α) - β * (1 - τ) * (1 - α)) * capTaxOutput A α (k t) := by
  set σ := β * (1 - τ) * (1 - α) with hσ
  set θ := 1 - τ * (1 - α) - σ with hθ
  have h1α : 0 < 1 - α := by linarith
  have h1τ : 0 < 1 - τ := by linarith
  have hσp : 0 < σ := by positivity
  have hθp : 0 < θ := by
    have : τ + β * (1 - τ) < 1 := by nlinarith
    rw [hθ, hσ]; nlinarith
  set k : ℕ → ℝ := fun t => Nat.rec k0 (fun _ x => σ * capTaxOutput A α x) t with hkdef
  have hks : ∀ t, k (t + 1) = σ * capTaxOutput A α (k t) := fun t => rfl
  have hY : ∀ x, 0 < x → 0 < capTaxOutput A α x := fun x hx => by
    unfold capTaxOutput; exact mul_pos hA (Real.rpow_pos_of_pos hx _)
  have hkp : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hks]; exact mul_pos hσp (hY _ ih)
  refine ⟨k, fun t => θ * capTaxOutput A α (k t), ⟨fun t => ⟨hkp t, mul_pos hθp (hY _ (hkp t)),
    ?_, ?_⟩, ?_⟩, rfl, fun t => ⟨hks t, rfl⟩⟩
  · rw [hks]
    unfold capTaxRent capTaxWage capTaxOutput
    have := (hkp t).ne'
    field_simp
    rw [hθ, hσ]
    ring
  · have hYt := (hY _ (hkp t)).ne'
    have hkt := (hkp (t + 1)).ne'
    have e : capTaxRent A α (k (t + 1)) = (1 - α) * capTaxOutput A α (k (t + 1)) / k (t + 1) := by
      rfl
    rw [e, hks t]
    rw [hks t] at hkt
    field_simp
    rw [hσ]
    ring
  · have e : (fun t => β ^ t * k (t + 1) / (θ * capTaxOutput A α (k t))) =
        fun t => β ^ t * (σ / θ) := by
      funext t
      rw [hks]
      have := (hY _ (hkp t)).ne'
      field_simp
    rw [e]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (σ / θ)

/-- Exercise 9.31(1), infinitely lived agents: along `k(t+1) = σAk(t)^{1−α}` capital converges
monotonically to the unique steady state `k* = (σA)^{1/α}`. -/
theorem capTax_ramsey_steady {A α σ : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ)
    {k : ℕ → ℝ} (hk0 : 0 < k 0) (hk : ∀ t, k (t + 1) = σ * capTaxOutput A α (k t)) :
    (k 0 < (σ * A) ^ (1 / α) → StrictMono k) ∧ ((σ * A) ^ (1 / α) < k 0 → StrictAnti k) ∧
      Tendsto k atTop (𝓝 ((σ * A) ^ (1 / α))) := by
  have hB : 0 < σ * A := mul_pos hσ hA
  have hf := technology_rpow (α := 1 - α) (by linarith) (by linarith)
  obtain ⟨ks, hks, hfix, -⟩ := equation_9_29 hf hB
  have he : ks = (σ * A) ^ (1 / α) := (capTax_steady_iff hα0 hB hks).1 hfix
  have hk' : ∀ t, k (t + 1) = σ * A * k t ^ (1 - α) := fun t => by
    rw [hk, capTaxOutput]; ring
  obtain ⟨-, hlow, hhigh, hlim⟩ := proposition_9_9_aggregate hf hB hks hfix hk0 hk'
  rw [← he]
  exact ⟨fun h => (hlow h).1, fun h => (hhigh h).1, hlim⟩

/-- Exercise 9.31(1), infinitely lived agents: steady-state output
`Y* = A((β(1−τ)(1−α)A)^{1/α})^{1−α}` is strictly decreasing in the tax rate. -/
theorem capTax_ramsey_output_anti {A α β τ1 τ2 : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hτ : τ1 < τ2) (hτ2 : τ2 < 1) :
    capTaxOutput A α ((β * (1 - τ2) * (1 - α) * A) ^ (1 / α)) <
      capTaxOutput A α ((β * (1 - τ1) * (1 - α) * A) ^ (1 / α)) := by
  have h1α : 0 < 1 - α := by linarith
  have hlt : β * (1 - τ2) * (1 - α) * A < β * (1 - τ1) * (1 - α) * A := by
    have : 0 < β * (1 - α) * A := by positivity
    nlinarith
  have hpos : 0 ≤ β * (1 - τ2) * (1 - α) * A := by
    have : 0 < 1 - τ2 := by linarith
    positivity
  have hk := Real.rpow_lt_rpow hpos hlt (by positivity : (0 : ℝ) < 1 / α)
  unfold capTaxOutput
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Real.rpow_nonneg hpos _) hk h1α) hA

/-- Exercise 9.31(1), infinitely lived agents: from the same `k(0)`, a higher tax gives
strictly less capital, hence strictly less output, at every date `t ≥ 1`. -/
theorem capTax_ramsey_path_anti {A α β τ1 τ2 : ℝ} (hA : 0 < A) (hα1 : α < 1) (hβ : 0 < β)
    (hτ : τ1 < τ2) (hτ2 : τ2 < 1) {k1 k2 : ℕ → ℝ} (hk0 : k1 0 = k2 0) (hpos : ∀ t, 0 < k2 t)
    (h1 : ∀ t, k1 (t + 1) = β * (1 - τ1) * (1 - α) * capTaxOutput A α (k1 t))
    (h2 : ∀ t, k2 (t + 1) = β * (1 - τ2) * (1 - α) * capTaxOutput A α (k2 t)) :
    ∀ t, k2 (t + 1) < k1 (t + 1) ∧
      capTaxOutput A α (k2 (t + 1)) < capTaxOutput A α (k1 (t + 1)) := by
  have h1α : 0 < 1 - α := by linarith
  have hle : ∀ t, k2 t ≤ k1 t := by
    intro t
    induction t with
    | zero => rw [hk0]
    | succ t ih =>
      rw [h1, h2]
      unfold capTaxOutput
      have hp := Real.rpow_le_rpow (hpos t).le ih h1α.le
      have hq := Real.rpow_nonneg (hpos t).le (1 - α)
      have : 0 < 1 - τ2 := by linarith
      have hc : β * (1 - τ2) * (1 - α) ≤ β * (1 - τ1) * (1 - α) := by
        nlinarith [mul_lt_mul_of_pos_left hτ (mul_pos hβ h1α)]
      have hc0 : 0 ≤ β * (1 - τ2) * (1 - α) := by positivity
      calc β * (1 - τ2) * (1 - α) * (A * k2 t ^ (1 - α))
          ≤ β * (1 - τ2) * (1 - α) * (A * k1 t ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hA.le) hc0
        _ ≤ β * (1 - τ1) * (1 - α) * (A * k1 t ^ (1 - α)) :=
            mul_le_mul_of_nonneg_right hc (mul_nonneg hA.le (le_trans hq hp))
  intro t
  have hk : k2 (t + 1) < k1 (t + 1) := by
    rw [h1, h2]
    unfold capTaxOutput
    have hp := Real.rpow_le_rpow (hpos t).le (hle t) h1α.le
    have hq := Real.rpow_pos_of_pos (hpos t) (1 - α)
    have : 0 < 1 - τ2 := by linarith
    have hc : β * (1 - τ2) * (1 - α) < β * (1 - τ1) * (1 - α) := by
      nlinarith [mul_lt_mul_of_pos_left hτ (mul_pos hβ h1α)]
    have hc0 : 0 ≤ β * (1 - τ2) * (1 - α) := by positivity
    calc β * (1 - τ2) * (1 - α) * (A * k2 t ^ (1 - α))
        ≤ β * (1 - τ2) * (1 - α) * (A * k1 t ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hA.le) hc0
      _ < β * (1 - τ1) * (1 - α) * (A * k1 t ^ (1 - α)) :=
          mul_lt_mul_of_pos_right hc (mul_pos hA (lt_of_lt_of_le hq hp))
  refine ⟨hk, ?_⟩
  unfold capTaxOutput
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hpos _).le hk h1α) hA

/-- The OLG household's budget: `c_y + s ≤ w`, `c_o ≤ (1−τ)R′s`, positive consumption. -/
def CapTaxOLGFeasible (w Rn cy co s : ℝ) : Prop := cy + s ≤ w ∧ co ≤ Rn * s ∧ 0 < cy ∧ 0 < co

/-- An optimal OLG plan for `ln c_y + β ln c_o` (with `Rn = (1−τ)R(t+1)`). -/
def CapTaxOLGOptimal (β w Rn cy co s : ℝ) : Prop :=
  CapTaxOLGFeasible w Rn cy co s ∧ ∀ cy' co' s', CapTaxOLGFeasible w Rn cy' co' s' →
    Real.log cy' + β * Real.log co' ≤ Real.log cy + β * Real.log co

/-- Exercise 9.31(1), OLG: the unique optimum is `c_y = w/(1+β)`, `c_o = βRₙw/(1+β)`,
`s = βw/(1+β)`; saving does not depend on the after-tax return `Rₙ = (1−τ)R`. -/
theorem capTax_olg_optimal_iff {β w Rn cy co s : ℝ} (hβ : 0 < β) (hw : 0 < w) (hR : 0 < Rn) :
    CapTaxOLGOptimal β w Rn cy co s ↔
      cy = w / (1 + β) ∧ co = β * Rn * (w / (1 + β)) ∧ s = β * w / (1 + β) := by
  have hb : 0 < 1 + β := by linarith
  have bound : ∀ cy' co' s', CapTaxOLGFeasible w Rn cy' co' s' →
      Real.log cy' + β * Real.log co' ≤
        Real.log (w / (1 + β)) + β * Real.log (β * Rn * (w / (1 + β))) ∧
      ((cy' ≠ w / (1 + β) ∨ co' ≠ β * Rn * (w / (1 + β))) →
        Real.log cy' + β * Real.log co' <
          Real.log (w / (1 + β)) + β * Real.log (β * Rn * (w / (1 + β)))) := by
    intro cy' co' s' ⟨h1, h2, h3, h4⟩
    have hx : 0 < co' / Rn := div_pos h4 hR
    have hbud : cy' + co' / Rn ≤ w := by
      have : co' / Rn ≤ s' := by rw [div_le_iff₀ hR]; linarith
      linarith
    obtain ⟨hle, hlt⟩ := altruism_value_le one_pos hβ hw h3 hx hbud
    have e1 : Real.log co' = Real.log Rn + Real.log (co' / Rn) := by
      rw [← Real.log_mul hR.ne' hx.ne', mul_div_cancel₀ _ hR.ne']
    have e2 : Real.log (β * Rn * (w / (1 + β))) = Real.log Rn + Real.log (β * w / (1 + β)) := by
      rw [← Real.log_mul hR.ne' (by positivity)]; congr 1; ring
    have e3 : (1 : ℝ) * w / (1 + β) = w / (1 + β) := by ring
    rw [e3] at hle hlt
    rw [e1, e2]
    refine ⟨by nlinarith, fun hne => ?_⟩
    have hne' : cy' ≠ w / (1 + β) ∨ co' / Rn ≠ β * w / (1 + β) := by
      rcases hne with h | h
      · exact Or.inl h
      · right; intro h'; apply h; rw [div_eq_iff hR.ne'] at h'; rw [h']; ring
    have := hlt hne'
    nlinarith
  have hcand : CapTaxOLGFeasible w Rn (w / (1 + β)) (β * Rn * (w / (1 + β))) (β * w / (1 + β)) :=
    ⟨le_of_eq (by field_simp), le_of_eq (by ring), by positivity, by positivity⟩
  constructor
  · rintro ⟨hf, hmax⟩
    have hv := hmax _ _ _ hcand
    have hc : cy = w / (1 + β) ∧ co = β * Rn * (w / (1 + β)) := by
      by_contra hne
      rw [not_and_or] at hne
      have := (bound cy co s hf).2 hne
      linarith
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨h1, h2, -, -⟩ := hf
    refine ⟨hc1, hc2, ?_⟩
    rw [hc2] at h2
    rw [hc1] at h1
    have hs1 : s ≤ β * w / (1 + β) := by
      have : w - w / (1 + β) = β * w / (1 + β) := by field_simp; ring
      linarith
    have hs2 : β * w / (1 + β) ≤ s := by
      have e : β * Rn * (w / (1 + β)) = Rn * (β * w / (1 + β)) := by ring
      rw [e] at h2
      exact le_of_mul_le_mul_left h2 hR
    linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun cy' co' s' hf' => (bound cy' co' s' hf').1⟩

/-- Exercise 9.31, OLG: a competitive equilibrium with capital-income tax `τ`: positive capital,
optimal plans at `w(k(t))` and after-tax return `(1−τ)R(k(t+1))`, and `k(t+1) = s(t)`
(generations of size one; only the young work). -/
def CapTaxOLGEqm (A α β τ : ℝ) (k cy co s : ℕ → ℝ) : Prop :=
  ∀ t, 0 < k t ∧ CapTaxOLGOptimal β (capTaxWage A α (k t)) ((1 - τ) * capTaxRent A α (k (t + 1)))
    (cy t) (co (t + 1)) (s t) ∧ k (t + 1) = s t

/-- Exercise 9.31(1), OLG: in equilibrium `k(t+1) = βw(k(t))/(1+β) = βαAk(t)^{1−α}/(1+β)`,
for every tax rate `τ < 1`. -/
theorem capTax_olg_law {A α β τ : ℝ} {k cy co s : ℕ → ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hτ1 : τ < 1) (h : CapTaxOLGEqm A α β τ k cy co s) (t : ℕ) :
    k (t + 1) = β * α / (1 + β) * capTaxOutput A α (k t) := by
  obtain ⟨hk, hopt, hmk⟩ := h t
  have hw : 0 < capTaxWage A α (k t) := by
    unfold capTaxWage; exact mul_pos hα0 (mul_pos hA (Real.rpow_pos_of_pos hk _))
  have hk1 := (h (t + 1)).1
  have hR : 0 < (1 - τ) * capTaxRent A α (k (t + 1)) := by
    unfold capTaxRent
    have : 0 < 1 - α := by linarith
    have : 0 < 1 - τ := by linarith
    have := Real.rpow_pos_of_pos hk1 (1 - α)
    positivity
  rw [hmk, ((capTax_olg_optimal_iff hβ hw hR).1 hopt).2.2, capTaxWage, capTaxOutput]
  ring

/-- Exercise 9.31(1), OLG: equilibria exist for every tax rate `τ < 1` and `k(0) > 0`. -/
theorem capTax_olg_exists {A α β τ k0 : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hτ1 : τ < 1) (hk0 : 0 < k0) :
    ∃ k cy co s : ℕ → ℝ, CapTaxOLGEqm A α β τ k cy co s ∧ k 0 = k0 := by
  set k : ℕ → ℝ := fun t => Nat.rec k0 (fun _ x => β * capTaxWage A α x / (1 + β)) t with hkdef
  have hks : ∀ t, k (t + 1) = β * capTaxWage A α (k t) / (1 + β) := fun t => rfl
  have hw : ∀ x, 0 < x → 0 < capTaxWage A α x := fun x hx => by
    unfold capTaxWage; exact mul_pos hα0 (mul_pos hA (Real.rpow_pos_of_pos hx _))
  have hkp : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hks]; have := hw _ ih; positivity
  refine ⟨k, fun t => capTaxWage A α (k t) / (1 + β),
    fun t => if t = 0 then 1 else β * ((1 - τ) * capTaxRent A α (k t)) *
      (capTaxWage A α (k (t - 1)) / (1 + β)),
    fun t => β * capTaxWage A α (k t) / (1 + β), fun t => ⟨hkp t, ?_, hks t⟩, rfl⟩
  have hR : 0 < (1 - τ) * capTaxRent A α (k (t + 1)) := by
    unfold capTaxRent
    have : 0 < 1 - α := by linarith
    have : 0 < 1 - τ := by linarith
    have := Real.rpow_pos_of_pos (hkp (t + 1)) (1 - α)
    have := hkp (t + 1)
    positivity
  rw [capTax_olg_optimal_iff hβ (hw _ (hkp t)) hR]
  simp

/-- Exercise 9.31(1), OLG: from the same `k(0)`, equilibria under any two tax rates have the same
capital, hence the same output, at every date: the tax does not affect output. -/
theorem capTax_olg_independent {A α β τ1 τ2 : ℝ} {k cy co s k' cy' co' s' : ℕ → ℝ}
    (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hτ1 : τ1 < 1) (hτ2 : τ2 < 1)
    (h : CapTaxOLGEqm A α β τ1 k cy co s) (h' : CapTaxOLGEqm A α β τ2 k' cy' co' s')
    (h0 : k 0 = k' 0) : k = k' ∧ ∀ t, capTaxOutput A α (k t) = capTaxOutput A α (k' t) := by
  have hk : k = k' := by
    funext t
    induction t with
    | zero => exact h0
    | succ t ih =>
      rw [capTax_olg_law hA hα0 hα1 hβ hτ1 h, capTax_olg_law hA hα0 hα1 hβ hτ2 h', ih]
  exact ⟨hk, fun t => by rw [hk]⟩

/-- Exercise 9.31(1), OLG: for every tax rate the equilibrium converges monotonically to the
same steady state `k* = (βαA/(1+β))^{1/α}`. -/
theorem capTax_olg_steady {A α β τ : ℝ} {k cy co s : ℕ → ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hτ1 : τ < 1) (h : CapTaxOLGEqm A α β τ k cy co s) :
    Tendsto k atTop (𝓝 ((β * α / (1 + β) * A) ^ (1 / α))) := by
  have hσ : 0 < β * α / (1 + β) := by positivity
  exact (capTax_ramsey_steady hA hα0 hα1 hσ (h 0).1 (capTax_olg_law hA hα0 hα1 hβ hτ1 h)).2.2

/-- Acemoglu, Exercise 9.31(1), MS p. 381: (a) with infinitely lived agents there is an
equilibrium with saving rate `β(1−τ)(1−α)`, and a higher capital-income tax strictly lowers
steady-state output; (b) in the OLG economy every equilibrium follows
`k(t+1) = βαAk(t)^{1−α}/(1+β)`, so equilibrium capital and output do not depend on `τ`. -/
theorem exercise_9_31 {A α β : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    (∀ τ k0, τ < 1 → 0 < k0 → ∃ k c : ℕ → ℝ, CapTaxRamseyEqm A α β τ k c ∧ k 0 = k0 ∧
      ∀ t, k (t + 1) = β * (1 - τ) * (1 - α) * capTaxOutput A α (k t)) ∧
    (∀ τ1 τ2, τ1 < τ2 → τ2 < 1 →
      capTaxOutput A α ((β * (1 - τ2) * (1 - α) * A) ^ (1 / α)) <
        capTaxOutput A α ((β * (1 - τ1) * (1 - α) * A) ^ (1 / α))) ∧
    (∀ τ1 τ2 : ℝ, ∀ k cy co s k' cy' co' s' : ℕ → ℝ, τ1 < 1 → τ2 < 1 →
      CapTaxOLGEqm A α β τ1 k cy co s → CapTaxOLGEqm A α β τ2 k' cy' co' s' → k 0 = k' 0 →
        ∀ t, capTaxOutput A α (k t) = capTaxOutput A α (k' t)) := by
  refine ⟨fun τ k0 h1 hk0 => ?_, fun τ1 τ2 h h2 =>
    capTax_ramsey_output_anti hA hα0 hα1 hβ0 h h2,
    fun τ1 τ2 k cy co s k' cy' co' s' h1 h2 he he' h0 =>
      (capTax_olg_independent hA hα0 hα1 hβ0 h1 h2 he he' h0).2⟩
  obtain ⟨k, c, he, hk0', hl⟩ := capTax_ramsey_exists hA hα0 hα1 hβ0 hβ1 h1 hk0
  exact ⟨k, c, he, hk0', fun t => (hl t).1⟩

end CapTax

end Acemoglu.OverlappingGenerations
