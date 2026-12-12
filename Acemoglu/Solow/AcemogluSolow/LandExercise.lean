/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSolow.NeutralProgressUzawa
import Solow1956

/-!
# Exercise 2.10: the Solow model with land (Acemoglu Chapter 2)

Acemoglu, *Introduction to Modern Economic Growth* (2008 manuscript), Exercise 2.10, MS
pp. 81–82. Production `F(K, L, Z) = L^β K^α Z^{1-α-β}` with fixed land `Z`, `α, β > 0`,
`α + β < 1`, saving rate `s`, depreciation `δ`, continuous time.

* (1) Constant population: `exercise_2_10_1` (unique positive steady state of the capital-labour
  ratio, equal to the Cobb–Douglas closed form, and global convergence, from EconomicGrowth).
* (2) Population growth at `n > 0`: `exercise_2_10_2`. Writing `x = K^{1-α}` turns
  `K̇ = s F - δ K` into the linear equation `ẋ = (1-α)(s Z^{1-α-β} L^β - δ x)`, solved in closed
  form; hence the capital-labour ratio, output per worker and the wage tend to `0`, and the land
  rent tends to `+∞`. `exercise_2_10_factor_prices` identifies the wage `β Y/L` and rent
  `(1-α-β) Y/Z` as marginal products.
* (3) (whether `n` or `s` would change over time) is a discussion question, not formalised.
-/

open Set Filter Topology
open Solow1956.Neoclassical

namespace Acemoglu.Solow

section LandExercise

theorem landEx_exp_tendsto_zero {r : ℝ} (hr : r < 0) :
    Tendsto (fun t => Real.exp (r * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hr tendsto_id)

theorem landEx_exp_tendsto_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => Real.exp (r * t)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hr tendsto_id)

/-- `L^β K^α Z^γ = (s B)`-form: with constant `L`, output is `L B (K/L)^α`,
`B = L^{α+β-1} Z^{1-α-β}`. -/
theorem landEx_output_per_worker {α β K L Z : ℝ} (hK : 0 ≤ K) (hL : 0 < L) :
    L ^ β * K ^ α * Z ^ (1 - α - β) =
      L ^ (α + β - 1) * Z ^ (1 - α - β) * (L * (K / L) ^ α) := by
  rw [Real.div_rpow hK hL.le, Real.rpow_sub_one (ne_of_gt hL), Real.rpow_add hL]
  have : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  field_simp

/-- Acemoglu, Exercise 2.10(1), MS p. 82: with constant population `L` the capital-labour ratio
`k = K/L` obeys `k̇ = s B k^α - δ k` (`B = L^{α+β-1} Z^{1-α-β}`); its positive steady state is
unique, equals `(s B/δ)^{1/(1-α)}`, and every path converges to it. Only `0 < α < 1` is used
(the book's `β > 0`, `α + β < 1` are not needed here). -/
theorem exercise_2_10_1 {α β δ s L Z : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) (hδ : 0 < δ) (hL : 0 < L) (hZ : 0 < Z) {K : ℝ → ℝ} (hK0 : 0 < K 0)
    (hK : ∀ t, 0 ≤ t → 0 ≤ K t)
    (hKd : ∀ t, 0 ≤ t → HasDerivAt K (s * (L ^ β * K t ^ α * Z ^ (1 - α - β)) - δ * K t) t) :
    let h := technology_rpow hα hα1
    let B := L ^ (α + β - 1) * Z ^ (1 - α - β)
    (∃! k : ℝ, 0 < k ∧ rate (fun k => k ^ α) (s * B) δ k = 0) ∧
    steadyCapital h (s * B) δ = Solow1956.SolowSwan.CobbDouglas.steadyState (s * B) δ α ∧
    Tendsto (fun t => K t / L) atTop (𝓝 (steadyCapital h (s * B) δ)) := by
  intro h B
  have hB : 0 < s * B := mul_pos hs (mul_pos (Real.rpow_pos_of_pos hL _)
    (Real.rpow_pos_of_pos hZ _))
  refine ⟨existsUnique_steadyState h hB hδ, ?_, ?_⟩
  · exact steadyCapital_eq h hB hδ (Solow1956.SolowSwan.CobbDouglas.steadyState_pos hB hδ)
      (Solow1956.SolowSwan.CobbDouglas.rate_steadyState hB hδ hα1)
  · have := effective_labour_convergence h (E := fun _ => L) (Y := fun t => L * (K t / L) ^ α)
      (δ := δ) (n := 0) (g := 0) hB (by linarith) hK0 hK (fun _ _ => hL)
      (fun t ht => (hKd t ht).congr_deriv (by
        rw [landEx_output_per_worker (hK t ht) hL]; simp only [B]; ring))
      (fun t _ => by simpa using hasDerivAt_const t L) (fun t _ => rfl)
    simpa only [zero_add] using this

/-- Acemoglu, Exercise 2.10(2), MS p. 82: competitive factor prices. The wage
`∂F/∂L = β F/L` and the land rent `∂F/∂Z = (1-α-β) F/Z`. -/
theorem exercise_2_10_factor_prices {α β K L Z : ℝ} (hL : 0 < L) (hZ : 0 < Z) :
    HasDerivAt (fun l => l ^ β * K ^ α * Z ^ (1 - α - β))
      (β * (L ^ β * K ^ α * Z ^ (1 - α - β)) / L) L ∧
    HasDerivAt (fun z => L ^ β * K ^ α * z ^ (1 - α - β))
      ((1 - α - β) * (L ^ β * K ^ α * Z ^ (1 - α - β)) / Z) Z := by
  constructor
  · refine (((Real.hasDerivAt_rpow_const (p := β) (Or.inl (ne_of_gt hL))).mul_const
      (K ^ α)).mul_const (Z ^ (1 - α - β))).congr_deriv ?_
    rw [Real.rpow_sub_one (ne_of_gt hL)]
    field_simp
  · refine ((Real.hasDerivAt_rpow_const (p := 1 - α - β) (Or.inl (ne_of_gt hZ))).const_mul
      (L ^ β * K ^ α)).congr_deriv ?_
    rw [Real.rpow_sub_one (ne_of_gt hZ)]
    field_simp

/-- Acemoglu, Exercise 2.10(2), MS p. 82: with population growth `L = L₀ e^{nt}`, `n > 0`,
`δ ≥ 0`, along any positive solution of `K̇ = s L^β K^α Z^{1-α-β} - δ K`: the capital-labour
ratio, output per worker and the wage `β Y/L` tend to `0`, and the land rent `(1-α-β) Y/Z`
tends to `+∞`. -/
theorem exercise_2_10_2 {α β δ s n L0 Z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hs : 0 < s) (hδ : 0 ≤ δ) (hn : 0 < n) (hL0 : 0 < L0) (hZ : 0 < Z) {K : ℝ → ℝ}
    (hKpos : ∀ t, 0 ≤ t → 0 < K t)
    (hKd : ∀ t, 0 ≤ t → HasDerivAt K
      (s * ((L0 * Real.exp (n * t)) ^ β * K t ^ α * Z ^ (1 - α - β)) - δ * K t) t) :
    let L := fun t => L0 * Real.exp (n * t)
    let Y := fun t => L t ^ β * K t ^ α * Z ^ (1 - α - β)
    Tendsto (fun t => K t / L t) atTop (𝓝 0) ∧ Tendsto (fun t => Y t / L t) atTop (𝓝 0) ∧
    Tendsto (fun t => β * Y t / L t) atTop (𝓝 0) ∧
    Tendsto (fun t => (1 - α - β) * Y t / Z) atTop atTop := by
  intro L Y
  have hp : 0 < 1 - α := by linarith
  have hZγ : 0 < Z ^ (1 - α - β) := Real.rpow_pos_of_pos hZ _
  have hLpos : ∀ t, 0 < L t := fun t => mul_pos hL0 (Real.exp_pos _)
  obtain ⟨b, hb⟩ : ∃ b, b = (1 - α) * δ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - α) * δ + β * n := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = (1 - α) * s * Z ^ (1 - α - β) * L0 ^ β := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hρpos : 0 < ρ := by rw [hρ]; nlinarith
  have ha0pos : 0 < a0 := by rw [ha0]; have := Real.rpow_pos_of_pos hL0 β; positivity
  -- `x = K^{1-α}` solves a linear equation
  have hxd : ∀ t, 0 ≤ t → HasDerivAt (fun u => K u ^ (1 - α))
      (a0 * Real.exp (β * n * t) - b * K t ^ (1 - α)) t := by
    intro t ht
    have hK := hKpos t ht
    refine ((hKd t ht).rpow_const (p := 1 - α) (Or.inl (ne_of_gt hK))).congr_deriv ?_
    have h1 : K t ^ α * K t ^ (1 - α - 1) = 1 := by
      rw [← Real.rpow_add hK, show α + (1 - α - 1) = 0 by ring, Real.rpow_zero]
    have h2 : K t * K t ^ (1 - α - 1) = K t ^ (1 - α) := by
      rw [Real.rpow_sub_one (ne_of_gt hK)]; field_simp
    have hLβ : (L0 * Real.exp (n * t)) ^ β = L0 ^ β * Real.exp (β * n * t) := by
      rw [Real.mul_rpow hL0.le (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
    rw [ha0, hb]
    linear_combination (1 - α) * s * (L0 * Real.exp (n * t)) ^ β * Z ^ (1 - α - β) * h1 -
      (1 - α) * δ * h2 + (1 - α) * s * Z ^ (1 - α - β) * hLβ
  -- the integrating factor gives a closed form
  have hΦd : ∀ t, 0 ≤ t → HasDerivAt
      (fun u => K u ^ (1 - α) * Real.exp (b * u) - a0 / ρ * Real.exp (ρ * u)) 0 t := by
    intro t ht
    have he : HasDerivAt (fun u => Real.exp (b * u)) (Real.exp (b * t) * (b * 1)) t :=
      ((hasDerivAt_id t).const_mul b).exp
    have hr : HasDerivAt (fun u => Real.exp (ρ * u)) (Real.exp (ρ * t) * (ρ * 1)) t :=
      ((hasDerivAt_id t).const_mul ρ).exp
    refine (((hxd t ht).mul he).sub (hr.const_mul (a0 / ρ))).congr_deriv ?_
    have hE : Real.exp (β * n * t) * Real.exp (b * t) = Real.exp (ρ * t) := by
      rw [← Real.exp_add, hρ, hb]; ring_nf
    have hc : a0 / ρ * (Real.exp (ρ * t) * (ρ * 1)) = a0 * Real.exp (ρ * t) := by
      field_simp
    rw [hc]
    linear_combination a0 * hE
  set Φ0 := K 0 ^ (1 - α) - a0 / ρ with hΦ0
  have hΦ : ∀ t, 0 ≤ t → K t ^ (1 - α) * Real.exp (b * t) - a0 / ρ * Real.exp (ρ * t) = Φ0 := by
    intro t ht
    have := constant_of_has_deriv_right_zero
      (f := fun u => K u ^ (1 - α) * Real.exp (b * u) - a0 / ρ * Real.exp (ρ * u))
      (a := 0) (b := t) (HasDerivAt.continuousOn fun u hu => hΦd u hu.1)
      (fun u hu => (hΦd u hu.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    simpa using this
  have hx : ∀ t, 0 ≤ t → K t ^ (1 - α) =
      Φ0 * Real.exp (-(b * t)) + a0 / ρ * Real.exp (β * n * t) := by
    intro t ht
    have heb : Real.exp (b * t) * Real.exp (-(b * t)) = 1 := by
      rw [← Real.exp_add]; simp
    have hE : Real.exp (ρ * t) = Real.exp (b * t) * Real.exp (β * n * t) := by
      rw [← Real.exp_add, hρ, hb]; ring_nf
    have h := hΦ t ht
    rw [hE] at h
    linear_combination Real.exp (-(b * t)) * h -
      (K t ^ (1 - α) - a0 / ρ * Real.exp (β * n * t)) * heb
  -- (a) the capital-labour ratio
  have hLp : ∀ t, L t ^ (1 - α) = L0 ^ (1 - α) * Real.exp (n * t * (1 - α)) := fun t => by
    simp only [L]; rw [Real.mul_rpow hL0.le (Real.exp_pos _).le, ← Real.exp_mul]
  have hL0p : 0 < L0 ^ (1 - α) := Real.rpow_pos_of_pos hL0 _
  have hkp : Tendsto (fun t => (K t / L t) ^ (1 - α)) atTop (𝓝 0) := by
    have hE1 := landEx_exp_tendsto_zero (r := -(b + (1 - α) * n)) (by nlinarith)
    have hE2 := landEx_exp_tendsto_zero (r := (α + β - 1) * n) (by nlinarith)
    have hG := ((hE1.const_mul Φ0).add (hE2.const_mul (a0 / ρ))).div_const (L0 ^ (1 - α))
    simp only [mul_zero, add_zero, zero_div] at hG
    apply hG.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.div_rpow (hKpos t ht).le (hLpos t).le, hLp t, hx t ht,
      div_eq_div_iff (ne_of_gt hL0p) (ne_of_gt (mul_pos hL0p (Real.exp_pos _)))]
    have e1 : Real.exp (-(b + (1 - α) * n) * t) * Real.exp (n * t * (1 - α)) =
        Real.exp (-(b * t)) := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp ((α + β - 1) * n * t) * Real.exp (n * t * (1 - α)) =
        Real.exp (β * n * t) := by rw [← Real.exp_add]; ring_nf
    linear_combination (L0 ^ (1 - α) * Φ0) * e1 + (L0 ^ (1 - α) * (a0 / ρ)) * e2
  have hk : Tendsto (fun t => K t / L t) atTop (𝓝 0) := by
    have := hkp.rpow_const (p := (1 - α)⁻¹) (Or.inr (inv_nonneg.mpr hp.le))
    rw [Real.zero_rpow (ne_of_gt (inv_pos.mpr hp))] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact Real.rpow_rpow_inv (div_nonneg (hKpos t ht).le (hLpos t).le) (ne_of_gt hp)
  -- (b) output per worker
  have hLq : Tendsto (fun t => L t ^ (α + β - 1)) atTop (𝓝 0) := by
    have := (landEx_exp_tendsto_zero (r := (α + β - 1) * n) (by nlinarith)).const_mul
      (L0 ^ (α + β - 1))
    rw [mul_zero] at this
    apply this.congr'
    filter_upwards with t
    simp only [L]
    rw [Real.mul_rpow hL0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have hy : Tendsto (fun t => Y t / L t) atTop (𝓝 0) := by
    have hka := hk.rpow_const (p := α) (Or.inr hα.le)
    rw [Real.zero_rpow (ne_of_gt hα)] at hka
    have := (hka.mul hLq).mul_const (Z ^ (1 - α - β))
    rw [zero_mul, zero_mul] at this
    apply this.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hLt := hLpos t
    simp only [Y]
    rw [Real.div_rpow (hKpos t ht).le hLt.le, Real.rpow_sub_one (ne_of_gt hLt),
      Real.rpow_add hLt]
    have : 0 < L t ^ α := Real.rpow_pos_of_pos hLt α
    field_simp
  refine ⟨hk, hy, by simpa [mul_div_assoc] using hy.const_mul β, ?_⟩
  -- (d) the land rent
  have hxlow : ∀ t, 0 ≤ t → a0 / ρ * Real.exp (β * n * t) - |Φ0| ≤ K t ^ (1 - α) := by
    intro t ht
    rw [hx t ht]
    have hle : Real.exp (-(b * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpos := Real.exp_pos (-(b * t))
    have : -|Φ0| ≤ Φ0 * Real.exp (-(b * t)) := by
      rcases le_total 0 Φ0 with h | h
      · nlinarith [abs_nonneg Φ0]
      · rw [abs_of_nonpos h]; nlinarith
    linarith
  have hxtop : Tendsto (fun t => K t ^ (1 - α)) atTop atTop := by
    have hlow : Tendsto (fun t => a0 / ρ * Real.exp (β * n * t) - |Φ0|) atTop atTop := by
      have := (landEx_exp_tendsto_atTop (r := β * n) (by positivity)).const_mul_atTop
        (div_pos ha0pos hρpos)
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-|Φ0|) this
    apply tendsto_atTop_mono' atTop _ hlow
    filter_upwards [eventually_ge_atTop 0] with t ht using hxlow t ht
  have hKtop : Tendsto K atTop atTop := by
    apply ((tendsto_rpow_atTop (inv_pos.mpr hp)).comp hxtop).congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact Real.rpow_rpow_inv (hKpos t ht).le (ne_of_gt hp)
  have hLtop : Tendsto L atTop atTop := by
    have := (landEx_exp_tendsto_atTop (r := n) hn).const_mul_atTop hL0
    simpa [L] using this
  have hYtop : Tendsto Y atTop atTop :=
    (((tendsto_rpow_atTop hβ).comp hLtop).atTop_mul_atTop₀
      ((tendsto_rpow_atTop hα).comp hKtop)).atTop_mul_const hZγ
  have hγ : 0 < (1 - α - β) / Z := div_pos (by linarith) hZ
  apply (hYtop.atTop_mul_const hγ).congr
  intro t
  ring

end LandExercise

end Acemoglu.Solow
