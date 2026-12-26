/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTradeAndGrowth.ArmingtonSteadyState

/-! # Global stability of the Acemoglu–Ventura world economy (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, Proposition 19.10 (stability
part), MS pp. 777–778, and Exercise 19.14, MS p. 803. The state is the cross-section of capital
stocks; the rental rates `r_j(t)` are pinned down by the trade balance (19.35) (here assumed
differentiable in `t`, as the book does when it differentiates along the path).

* Pointwise identities along any AK world path (`armington_log_derivative_identities`): with
  `x_j = ṙ_j/r_j`, `s_j = μ_j r_j^{1−ε}`, `g_j = K̇_j/K_j` and `L = Ẏ/Y`,
  `ε x_j = L − g_j` and `Σ s_j x_j = 0`, so `L = Σ s_j g_j`
  (`armington_world_growth_weighted`).
* Lyapunov function for every `J` (Exercise 19.14): `V(t) = Σ_j s_j* log r_j(t)`
  (`s_j*` the steady-state shares) has `V̇ = ε^{−1} Σ_j (s_j − s_j*)(g_j − g*)`, every term
  non-positive and negative unless `r_j = r_j*` (`exercise_19_14_lyapunov`); `V ≥ V*`
  (Gibbs, `armington_lyapunov_lower_bound`).
* Global stability for `J = 2` (`armington_global_stability_two`): the growth gap
  `ψ = g_1 − g_2` obeys `ψ̇ = −λψ` with `λ` bounded below, so it decays exponentially
  (`armington_two_gap_decay`); the growth rates bracket `g*` (`armington_two_bracket`), so
  `g_j(t) → g*` and `r_j(t) → r_j*`.
* `armingtonGlobalStability`: the stability claim of Proposition 19.10 for `J` countries, stated
  as a proposition; proved for `J = 2` (`proposition_19_10_stability_two`,
  `exercise_19_14_two`). The general-`J` convergence is deferred (programme decision 6); the
  Lyapunov monotonicity above is the analytic core.
* General model (Proposition 19.12, Exercise 19.18): identities with income `K_j h_j(r_j)`
  (`armington_general_log_derivative_identities`), the gap equation
  (`armington_general_two_gap_algebra`), and global stability for `J = 2`
  (`armingtonGeneralGlobalStability`, `armington_general_global_stability_two`,
  `exercise_19_18_stability_two`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology Set Real

section ArmingtonStability

/-- A function equal to a constant near `t` has derivative `0` there. -/
theorem armington_deriv_zero_of_eventually_const {f : ℝ → ℝ} {f' c t : ℝ}
    (hf : HasDerivAt f f' t) (hc : f =ᶠ[𝓝 t] fun _ => c) : f' = 0 :=
  hf.unique ((hasDerivAt_const t c).congr_of_eventuallyEq hc)

/-- The trade balance (19.35) in the form `K_j r_j^ε = μ_j Y`. -/
theorem armington_trade_rpow {r K μ Y ε : ℝ} (hr : 0 < r)
    (h : r * K = μ * r ^ (1 - ε) * Y) : K * r ^ ε = μ * Y := by
  have h1 : r ^ (ε - 1) * r = r ^ ε := by
    rw [← Real.rpow_add_one hr.ne']; ring_nf
  have h2 : r ^ (ε - 1) * r ^ (1 - ε) = 1 := by
    rw [← Real.rpow_add hr]; simp
  calc K * r ^ ε = r ^ (ε - 1) * (r * K) := by rw [← h1]; ring
    _ = r ^ (ε - 1) * r ^ (1 - ε) * μ * Y := by rw [h]; ring
    _ = μ * Y := by rw [h2]; ring

/-- Acemoglu, MS pp. 777–778 (the identities behind the stability argument): along an AK
world path with differentiable rental rates, at every `t > 0`, with `Y = Σ r_i K_i` and
`Ẏ = Σ (ṙ_i K_i + r_i K̇_i)`, (i) `ε ṙ_j/r_j = Ẏ/Y − g_j` for every `j`
(logarithmic derivative of `K_j r_j^ε = μ_j Y`), and (ii) `Σ_j μ_j r_j^{1−ε} ṙ_j/r_j = 0`
(derivative of (19.31)). -/
theorem armington_log_derivative_identities {J : ℕ} {μ : Fin J → ℝ} {ε : ℝ}
    {φ r K r' : Fin J → ℝ → ℝ} (hw : ArmingtonWorld J μ ε φ (fun _ x => x) r K)
    (hr' : ∀ j t, 0 ≤ t → HasDerivAt (r j) (r' j t) t) (hμ : ∀ j, 0 < μ j) (hJ : 0 < J)
    (hε : 1 < ε) {t : ℝ} (ht : 0 < t) :
    (∀ j, ε * (r' j t / r j t) =
      (∑ i, (r' i t * K i t + r i t * (K i t * φ i (r i t)))) / (∑ i, r i t * K i t) -
        φ j (r j t)) ∧
    ∑ j, μ j * r j t ^ (1 - ε) * (r' j t / r j t) = 0 := by
  have hh : ∀ (j : Fin J) (x : ℝ), 0 < x → 0 < (fun (_ : Fin J) (x : ℝ) => x) j x :=
    fun _ _ hx => hx
  have hY : 0 < ∑ i, r i t * K i t := by
    have := armington_world_income_pos hw hh hJ ht.le
    simpa [mul_comm] using this
  have hnear : ∀ᶠ u in 𝓝 t, 0 < u := Ioi_mem_nhds ht
  have hYd : HasDerivAt (fun u => ∑ i, r i u * K i u)
      (∑ i, (r' i t * K i t + r i t * (K i t * φ i (r i t)))) t :=
    HasDerivAt.fun_sum fun i _ => (hr' i t ht.le).mul (hw.law i t ht.le)
  refine ⟨fun j => ?_, ?_⟩
  · have hrj := hw.r_pos j t ht.le
    have hKj := hw.K_pos j t ht.le
    have hd : HasDerivAt (fun u => K j u * r j u ^ ε - μ j * ∑ i, r i u * K i u)
        ((K j t * φ j (r j t)) * r j t ^ ε + K j t * (r' j t * ε * r j t ^ (ε - 1)) -
          μ j * ∑ i, (r' i t * K i t + r i t * (K i t * φ i (r i t)))) t :=
      ((hw.law j t ht.le).mul ((hr' j t ht.le).rpow_const (Or.inl hrj.ne'))).sub
        (hYd.const_mul (μ j))
    have hc : (fun u => K j u * r j u ^ ε - μ j * ∑ i, r i u * K i u) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hnear] with u hu
      have := hw.trade j u hu.le
      have e : ∑ i, K i u * r i u = ∑ i, r i u * K i u :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e, mul_comm (K j u)] at this
      rw [armington_trade_rpow (hw.r_pos j u hu.le) this, sub_self]
    have h0 := armington_deriv_zero_of_eventually_const hd hc
    have htr : K j t * r j t ^ ε = μ j * ∑ i, r i t * K i t := by
      have := hw.trade j t ht.le
      have e : ∑ i, K i t * r i t = ∑ i, r i t * K i t :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e, mul_comm (K j t)] at this
      exact armington_trade_rpow hrj this
    have hre : r j t ^ (ε - 1) = r j t ^ ε / r j t := by
      rw [Real.rpow_sub hrj, Real.rpow_one]
    rw [hre] at h0
    set Y' := ∑ i, (r' i t * K i t + r i t * (K i t * φ i (r i t)))
    set Y := ∑ i, r i t * K i t
    have h0' : μ j * Y' = (K j t * r j t ^ ε) * (φ j (r j t) + ε * (r' j t / r j t)) := by
      linear_combination -h0
    rw [htr, mul_assoc] at h0'
    have h1 := mul_left_cancel₀ (hμ j).ne' h0'
    rw [h1, mul_div_cancel_left₀ _ hY.ne']
    ring
  · have hN : HasDerivAt (fun u => ∑ j, μ j * r j u ^ (1 - ε))
        (∑ j, μ j * (r' j t * (1 - ε) * r j t ^ (1 - ε - 1))) t :=
      HasDerivAt.fun_sum fun j _ =>
        ((hr' j t ht.le).rpow_const (Or.inl (hw.r_pos j t ht.le).ne')).const_mul (μ j)
    have hc : (fun u => ∑ j, μ j * r j u ^ (1 - ε)) =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [hnear] with u hu
      exact armington_world_normalisation hw hh hJ hu.le
    have h0 := armington_deriv_zero_of_eventually_const hN hc
    have e : ∀ j, μ j * (r' j t * (1 - ε) * r j t ^ (1 - ε - 1)) =
        (1 - ε) * (μ j * r j t ^ (1 - ε) * (r' j t / r j t)) := by
      intro j
      have hrj := hw.r_pos j t ht.le
      rw [Real.rpow_sub hrj, Real.rpow_one]
      field_simp
    simp only [e] at h0
    rw [← Finset.mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by linarith)

/-- Acemoglu, MS p. 778: world income grows at the share-weighted average of the countries'
growth rates, `Ẏ/Y = Σ_j s_j g_j`, `s_j = μ_j r_j^{1−ε}` (from the identities of
`armington_log_derivative_identities` and `Σ s_j = 1`). -/
theorem armington_world_growth_weighted {J : ℕ} {μ : Fin J → ℝ} {ε : ℝ}
    {φ r K r' : Fin J → ℝ → ℝ} (hw : ArmingtonWorld J μ ε φ (fun _ x => x) r K)
    (hr' : ∀ j t, 0 ≤ t → HasDerivAt (r j) (r' j t) t) (hμ : ∀ j, 0 < μ j) (hJ : 0 < J)
    (hε : 1 < ε) {t : ℝ} (ht : 0 < t) :
    (∑ i, (r' i t * K i t + r i t * (K i t * φ i (r i t)))) / (∑ i, r i t * K i t) =
      ∑ j, μ j * r j t ^ (1 - ε) * φ j (r j t) := by
  obtain ⟨hB, hA⟩ := armington_log_derivative_identities hw hr' hμ hJ hε ht
  set L := (∑ i, (r' i t * K i t + r i t * (K i t * φ i (r i t)))) / (∑ i, r i t * K i t)
  have hnorm := armington_world_normalisation hw (fun _ _ hx => hx) hJ ht.le
  have h1 : ∑ j, μ j * r j t ^ (1 - ε) * (ε * (r' j t / r j t)) = 0 := by
    rw [show (∑ j, μ j * r j t ^ (1 - ε) * (ε * (r' j t / r j t))) =
      ε * ∑ j, μ j * r j t ^ (1 - ε) * (r' j t / r j t) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hA, mul_zero]
  simp only [hB, mul_sub, Finset.sum_sub_distrib] at h1
  rw [← Finset.sum_mul, hnorm, one_mul] at h1
  linarith

/-- The sign of a term of the Lyapunov derivative: for `ε > 1`, `τ > 0`, `ζ > 0`, `r, r* > 0`,
`(μ r^{1−ε} − μ r*^{1−ε})(r^τ/ζ − r*^τ/ζ) ≤ 0`, strictly when `r ≠ r*`. -/
theorem armington_lyapunov_term {μ ζ τ ε x y : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ) (hτ : 0 < τ)
    (hε : 1 < ε) (hx : 0 < x) (hy : 0 < y) :
    (μ * x ^ (1 - ε) - μ * y ^ (1 - ε)) * (x ^ τ / ζ - y ^ τ / ζ) ≤ 0 ∧
      (x ≠ y → (μ * x ^ (1 - ε) - μ * y ^ (1 - ε)) * (x ^ τ / ζ - y ^ τ / ζ) < 0) := by
  have he : 1 - ε < 0 := by linarith
  have key : x ≠ y → (μ * x ^ (1 - ε) - μ * y ^ (1 - ε)) * (x ^ τ / ζ - y ^ τ / ζ) < 0 := by
    intro hne
    rcases lt_or_gt_of_ne hne with h | h
    · have a := Real.rpow_lt_rpow_of_neg hx h he
      have b := Real.rpow_lt_rpow hx.le h hτ
      have : x ^ τ / ζ < y ^ τ / ζ := div_lt_div_of_pos_right b hζ
      exact mul_neg_of_pos_of_neg (by nlinarith) (by linarith)
    · have a := Real.rpow_lt_rpow_of_neg hy h he
      have b := Real.rpow_lt_rpow hy.le h hτ
      have : y ^ τ / ζ < x ^ τ / ζ := div_lt_div_of_pos_right b hζ
      exact mul_neg_of_neg_of_pos (by nlinarith) (by linarith)
  refine ⟨?_, key⟩
  rcases eq_or_ne x y with h | h
  · rw [h]; simp
  · exact (key h).le

/-- Acemoglu, Exercise 19.14, MS p. 803 (the Lyapunov function, any `J`): let `g*` solve
(19.37), `r_j* = [ζ_j(ρ_j+g*)]^{1/τ}` and `s_j* = μ_j r_j*^{1−ε}`. Along any AK world path
with differentiable rental rates, `V(t) = Σ_j s_j* log r_j(t)` satisfies, at every `t > 0`,
`V̇ = ε^{−1} Σ_j (s_j − s_j*)(g_j − g*)`, `s_j = μ_j r_j^{1−ε}`, `g_j = r_j^τ/ζ_j − ρ_j`; every
term is `≤ 0`, and `< 0` unless `r_j(t) = r_j*`. So `V` falls strictly outside the steady
state. -/
theorem exercise_19_14_lyapunov {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε g : ℝ}
    {r K r' : Fin J → ℝ → ℝ}
    (hw : ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x) r K)
    (hr' : ∀ j t, 0 ≤ t → HasDerivAt (r j) (r' j t) t) (hμ : ∀ j, 0 < μ j)
    (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hJ : 0 < J) (hε : 1 < ε) (hg : ∀ j, 0 < ρ j + g)
    (hF : armingtonF μ ζ ρ τ ε g = 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => ∑ j, μ j * armingtonSteadyRate ζ ρ τ g j ^ (1 - ε) * Real.log (r j u))
      (ε⁻¹ * ∑ j, (μ j * r j t ^ (1 - ε) - μ j * armingtonSteadyRate ζ ρ τ g j ^ (1 - ε)) *
        (armingtonAKGrowth ζ ρ τ j (r j t) - g)) t ∧
    (∀ j, (μ j * r j t ^ (1 - ε) - μ j * armingtonSteadyRate ζ ρ τ g j ^ (1 - ε)) *
        (armingtonAKGrowth ζ ρ τ j (r j t) - g) ≤ 0) ∧
    (∀ j, r j t ≠ armingtonSteadyRate ζ ρ τ g j →
      (μ j * r j t ^ (1 - ε) - μ j * armingtonSteadyRate ζ ρ τ g j ^ (1 - ε)) *
        (armingtonAKGrowth ζ ρ τ j (r j t) - g) < 0) := by
  set rs := armingtonSteadyRate ζ ρ τ g
  have hrs : ∀ j, 0 < rs j := fun j => Real.rpow_pos_of_pos (mul_pos (hζ j) (hg j)) _
  have hgs : ∀ j, g = rs j ^ τ / ζ j - ρ j := fun j =>
    (armington_steady_rate_growth (hζ j) hτ (hg j)).symm
  have hterm : ∀ j, armingtonAKGrowth ζ ρ τ j (r j t) - g = r j t ^ τ / ζ j - rs j ^ τ / ζ j :=
    fun j => by rw [armingtonAKGrowth, hgs j]; ring
  have hsum_s : ∑ j, μ j * rs j ^ (1 - ε) = 1 := by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hF
    rw [show rs j = (ζ j * (ρ j + g)) ^ (1 / τ) from rfl,
      armington_steady_rate_share (hζ j) (hg j)]
  refine ⟨?_, fun j => ?_, fun j hne => ?_⟩
  · have hd : HasDerivAt (fun u => ∑ j, μ j * rs j ^ (1 - ε) * Real.log (r j u))
        (∑ j, μ j * rs j ^ (1 - ε) * (r' j t / r j t)) t :=
      HasDerivAt.fun_sum fun j _ =>
        ((hr' j t ht.le).log (hw.r_pos j t ht.le).ne').const_mul _
    refine hd.congr_deriv ?_
    obtain ⟨hB, -⟩ := armington_log_derivative_identities hw hr' hμ hJ hε ht
    have hL := armington_world_growth_weighted hw hr' hμ hJ hε ht
    have hεne : ε ≠ 0 := by linarith
    have hx : ∀ j, r' j t / r j t = ε⁻¹ * (∑ i, μ i * r i t ^ (1 - ε) *
        armingtonAKGrowth ζ ρ τ i (r i t) - armingtonAKGrowth ζ ρ τ j (r j t)) := by
      intro j
      rw [← hL, ← hB j]
      field_simp
    simp only [hx]
    have hnorm := armington_world_normalisation hw (fun _ _ hx => hx) hJ ht.le
    -- both sides are `ε⁻¹ (Σ s_i g_i − Σ s*_j g_j)`
    have lhs : ∑ j, μ j * rs j ^ (1 - ε) * (ε⁻¹ * (∑ i, μ i * r i t ^ (1 - ε) *
        armingtonAKGrowth ζ ρ τ i (r i t) - armingtonAKGrowth ζ ρ τ j (r j t))) =
        ε⁻¹ * ((∑ i, μ i * r i t ^ (1 - ε) * armingtonAKGrowth ζ ρ τ i (r i t)) -
          ∑ j, μ j * rs j ^ (1 - ε) * armingtonAKGrowth ζ ρ τ j (r j t)) := by
      have : ∀ j, μ j * rs j ^ (1 - ε) * (ε⁻¹ * (∑ i, μ i * r i t ^ (1 - ε) *
          armingtonAKGrowth ζ ρ τ i (r i t) - armingtonAKGrowth ζ ρ τ j (r j t))) =
          ε⁻¹ * (∑ i, μ i * r i t ^ (1 - ε) * armingtonAKGrowth ζ ρ τ i (r i t)) *
            (μ j * rs j ^ (1 - ε)) -
          ε⁻¹ * (μ j * rs j ^ (1 - ε) * armingtonAKGrowth ζ ρ τ j (r j t)) := fun j => by ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_s]
      ring
    have rhs : ∑ j, (μ j * r j t ^ (1 - ε) - μ j * rs j ^ (1 - ε)) *
        (armingtonAKGrowth ζ ρ τ j (r j t) - g) =
        (∑ i, μ i * r i t ^ (1 - ε) * armingtonAKGrowth ζ ρ τ i (r i t)) -
          ∑ j, μ j * rs j ^ (1 - ε) * armingtonAKGrowth ζ ρ τ j (r j t) := by
      have : ∀ j, (μ j * r j t ^ (1 - ε) - μ j * rs j ^ (1 - ε)) *
          (armingtonAKGrowth ζ ρ τ j (r j t) - g) =
          μ j * r j t ^ (1 - ε) * armingtonAKGrowth ζ ρ τ j (r j t) -
            μ j * rs j ^ (1 - ε) * armingtonAKGrowth ζ ρ τ j (r j t) -
            (μ j * r j t ^ (1 - ε) - μ j * rs j ^ (1 - ε)) * g := fun j => by ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, hsum_s]
      ring
    rw [lhs, rhs]
  · rw [hterm j]
    exact (armington_lyapunov_term (hμ j) (hζ j) hτ hε (hw.r_pos j t ht.le) (hrs j)).1
  · rw [hterm j]
    exact (armington_lyapunov_term (hμ j) (hζ j) hτ hε (hw.r_pos j t ht.le) (hrs j)).2 hne

/-- Acemoglu, Exercise 19.14 (the Lyapunov function is bounded below by its steady-state
value): if the shares `s_j = μ_j r_j^{1−ε}` and `s_j* = μ_j r_j*^{1−ε}` are positive and both
sum to one, then `Σ_j s_j* log r_j ≥ Σ_j s_j* log r_j*` (Gibbs' inequality, `ε > 1`). -/
theorem armington_lyapunov_lower_bound {J : ℕ} {μ x y : Fin J → ℝ} {ε : ℝ} (hε : 1 < ε)
    (hμ : ∀ j, 0 < μ j) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j)
    (hsx : ∑ j, μ j * x j ^ (1 - ε) = 1) (hsy : ∑ j, μ j * y j ^ (1 - ε) = 1) :
    ∑ j, μ j * y j ^ (1 - ε) * Real.log (y j) ≤ ∑ j, μ j * y j ^ (1 - ε) * Real.log (x j) := by
  have hratio : ∀ j, Real.log ((μ j * x j ^ (1 - ε)) / (μ j * y j ^ (1 - ε))) =
      (1 - ε) * (Real.log (x j) - Real.log (y j)) := by
    intro j
    rw [mul_div_mul_left _ _ (hμ j).ne', Real.log_div (Real.rpow_pos_of_pos (hx j) _).ne'
      (Real.rpow_pos_of_pos (hy j) _).ne', Real.log_rpow (hx j), Real.log_rpow (hy j)]
    ring
  have hgibbs : ∑ j, μ j * y j ^ (1 - ε) *
      Real.log ((μ j * x j ^ (1 - ε)) / (μ j * y j ^ (1 - ε))) ≤ 0 := by
    calc ∑ j, μ j * y j ^ (1 - ε) * Real.log ((μ j * x j ^ (1 - ε)) / (μ j * y j ^ (1 - ε)))
        ≤ ∑ j, μ j * y j ^ (1 - ε) * ((μ j * x j ^ (1 - ε)) / (μ j * y j ^ (1 - ε)) - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := hx j
          have := hy j
          have := hμ j
          exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
            (by positivity)
      _ = ∑ j, (μ j * x j ^ (1 - ε) - μ j * y j ^ (1 - ε)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have := (mul_pos (hμ j) (Real.rpow_pos_of_pos (hy j) (1 - ε))).ne'
          rw [mul_sub, mul_div_cancel₀ _ this, mul_one]
      _ = 0 := by rw [Finset.sum_sub_distrib, hsx, hsy, sub_self]
  simp only [hratio] at hgibbs
  have e : ∑ j, μ j * y j ^ (1 - ε) * ((1 - ε) * (Real.log (x j) - Real.log (y j))) =
      (1 - ε) * (∑ j, μ j * y j ^ (1 - ε) * Real.log (x j) -
        ∑ j, μ j * y j ^ (1 - ε) * Real.log (y j)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e] at hgibbs
  have : 0 ≤ ∑ j, μ j * y j ^ (1 - ε) * Real.log (x j) -
      ∑ j, μ j * y j ^ (1 - ε) * Real.log (y j) := by
    by_contra hneg
    have : 0 < (1 - ε) * (∑ j, μ j * y j ^ (1 - ε) * Real.log (x j) -
        ∑ j, μ j * y j ^ (1 - ε) * Real.log (y j)) := mul_pos_of_neg_of_neg (by linarith)
          (by linarith)
    linarith
  linarith

/-- The growth rate `g_j = r_j^τ/ζ_j − ρ_j` along a differentiable rental rate:
`ġ_j = τ (r_j^τ/ζ_j)(ṙ_j/r_j)`. -/
theorem armington_growth_hasDerivAt {ζ ρ τ t r' : ℝ} {r : ℝ → ℝ} (hr : 0 < r t)
    (hd : HasDerivAt r r' t) :
    HasDerivAt (fun u => r u ^ τ / ζ - ρ) (τ * (r t ^ τ / ζ) * (r' / r t)) t := by
  refine ((hd.rpow_const (Or.inl hr.ne')).div_const ζ).sub_const ρ |>.congr_deriv ?_
  rw [Real.rpow_sub hr, Real.rpow_one]
  have := hr.ne'
  field_simp

/-- For `μ r^{1−ε} ≤ 1` (an income share), `r^τ ≥ μ^{τ/(ε−1)}`: rental rates are bounded
below along every path. -/
theorem armington_rpow_tau_lower {μ r ε τ : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hε : 1 < ε)
    (hτ : 0 ≤ τ) (hs : μ * r ^ (1 - ε) ≤ 1) : μ ^ (τ / (ε - 1)) ≤ r ^ τ := by
  have hpos : 0 < r ^ (ε - 1) := Real.rpow_pos_of_pos hr _
  have h1 : μ ≤ r ^ (ε - 1) := by
    have e : r ^ (1 - ε) = (r ^ (ε - 1))⁻¹ := by
      rw [← Real.rpow_neg hr.le]; ring_nf
    rw [e, ← div_eq_mul_inv, div_le_one hpos] at hs
    exact hs
  calc μ ^ (τ / (ε - 1)) ≤ (r ^ (ε - 1)) ^ (τ / (ε - 1)) :=
        Real.rpow_le_rpow hμ.le h1 (div_nonneg hτ (by linarith))
    _ = r ^ τ := by
        rw [← Real.rpow_mul hr.le]
        congr 1
        field_simp [show ε - 1 ≠ 0 by linarith]

/-- Exponential decay of a gap: if `ψ̇ = −λψ` on `(0, ∞)` with `λ ≥ λ₀`, and `ψ` is continuous
on `[0, ∞)`, then `ψ(t)² ≤ ψ(0)² e^{−2λ₀t}`. -/
theorem armington_gap_decay {ψ lam : ℝ → ℝ} {l0 : ℝ} (hc : ContinuousOn ψ (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt ψ (-(lam t) * ψ t) t) (hl : ∀ t, 0 < t → l0 ≤ lam t) :
    ∀ t, 0 ≤ t → ψ t ^ 2 ≤ ψ 0 ^ 2 * Real.exp (-(2 * l0) * t) := by
  set W : ℝ → ℝ := fun t => ψ t ^ 2 * Real.exp (2 * l0 * t) with hW
  have hWd : ∀ t, 0 < t → HasDerivAt W
      (2 * ψ t * (-(lam t) * ψ t) * Real.exp (2 * l0 * t) +
        ψ t ^ 2 * (Real.exp (2 * l0 * t) * (2 * l0))) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (2 * l0 * s)) (Real.exp (2 * l0 * t) * (2 * l0)) t :=
      by simpa using ((hasDerivAt_id t).const_mul (2 * l0)).exp
    have h2 := (hd t ht).pow 2
    refine (h2.mul hE).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  have hanti : AntitoneOn W (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (hc.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)
        |>.continuousOn)
    · rw [interior_Ici]
      exact fun t ht => (hWd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hWd t ht).deriv]
      have hE := Real.exp_pos (2 * l0 * t)
      have hl' := hl t ht
      have : 2 * ψ t * (-(lam t) * ψ t) * Real.exp (2 * l0 * t) +
          ψ t ^ 2 * (Real.exp (2 * l0 * t) * (2 * l0)) =
          2 * Real.exp (2 * l0 * t) * ψ t ^ 2 * (l0 - lam t) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  intro t ht
  have h := hanti (a := 0) (b := t) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [hW, mul_zero, Real.exp_zero, mul_one] at h
  have hE := Real.exp_pos (2 * l0 * t)
  have e : Real.exp (-(2 * l0) * t) = (Real.exp (2 * l0 * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [e, ← div_eq_mul_inv, le_div_iff₀ hE]
  exact h

/-- A gap with `ψ(t)² ≤ ψ(0)² e^{−2λ₀t}`, `λ₀ > 0`, tends to zero. -/
theorem armington_gap_tendsto {ψ : ℝ → ℝ} {l0 : ℝ} (hl0 : 0 < l0)
    (h : ∀ t, 0 ≤ t → ψ t ^ 2 ≤ ψ 0 ^ 2 * Real.exp (-(2 * l0) * t)) :
    Tendsto ψ atTop (𝓝 0) := by
  have hE : Tendsto (fun t => ψ 0 ^ 2 * Real.exp (-(2 * l0) * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by linarith : 0 < 2 * l0))
    have := this.const_mul (ψ 0 ^ 2)
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    simp [neg_mul]
  have hsq : Tendsto (fun t => ψ t ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (Eventually.of_forall fun t => sq_nonneg _)
      (by filter_upwards [eventually_ge_atTop 0] with t ht using h t ht)
  have habs : Tendsto (fun t => |ψ t|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at this
    exact this.congr fun t => Real.sqrt_sq_eq_abs _
  exact (tendsto_zero_iff_abs_tendsto_zero ψ).mpr habs

/-- The two-country gap equation: with `ε x_j = L − g_j`, `L = s_0 g_0 + s_1 g_1`,
`s_0 + s_1 = 1`, `A_0 x_0 − A_1 x_1 = −ε^{−1}(A_0 s_1 + A_1 s_0)(g_0 − g_1)`. -/
theorem armington_two_gap_algebra {ε x0 x1 L g0 g1 s0 s1 A0 A1 : ℝ} (hε : ε ≠ 0)
    (h0 : ε * x0 = L - g0) (h1 : ε * x1 = L - g1) (hL : L = s0 * g0 + s1 * g1)
    (hs : s0 + s1 = 1) :
    A0 * x0 - A1 * x1 = -(ε⁻¹ * (A0 * s1 + A1 * s0)) * (g0 - g1) := by
  have e0 : x0 = (L - g0) / ε := by rw [eq_div_iff hε]; linarith
  have e1 : x1 = (L - g1) / ε := by rw [eq_div_iff hε]; linarith
  rw [e0, e1, hL]
  have : s0 = 1 - s1 := by linarith
  rw [this]
  field_simp
  ring

/-- The growth rates of the two countries bracket `g*`: if `g` solves (19.37) for `J = 2` and
the shares `μ_j r_j^{1−ε}` sum to one, then `|g_j − g| ≤ |g_0 − g_1|` for both `j`, where
`g_j = r_j^τ/ζ_j − ρ_j`. -/
theorem armington_two_bracket {μ ζ ρ : Fin 2 → ℝ} {τ ε g : ℝ} {r0 r1 : ℝ} (hμ : ∀ j, 0 < μ j)
    (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) (hg : ∀ j, 0 < ρ j + g)
    (hF : armingtonF μ ζ ρ τ ε g = 1) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hn : μ 0 * r0 ^ (1 - ε) + μ 1 * r1 ^ (1 - ε) = 1) :
    |armingtonAKGrowth ζ ρ τ 0 r0 - g| ≤
        |armingtonAKGrowth ζ ρ τ 0 r0 - armingtonAKGrowth ζ ρ τ 1 r1| ∧
      |armingtonAKGrowth ζ ρ τ 1 r1 - g| ≤
        |armingtonAKGrowth ζ ρ τ 0 r0 - armingtonAKGrowth ζ ρ τ 1 r1| := by
  have he : (1 - ε) / τ < 0 := div_neg_of_neg_of_pos (by linarith) hτ
  have h0 := equation_19_38 (ε := ε) (hζ 0) hτ hr0
    (show r0 ^ τ / ζ 0 - ρ 0 = armingtonAKGrowth ζ ρ τ 0 r0 from rfl)
  have h1 := equation_19_38 (ε := ε) (hζ 1) hτ hr1
    (show r1 ^ τ / ζ 1 - ρ 1 = armingtonAKGrowth ζ ρ τ 1 r1 from rfl)
  set a := armingtonAKGrowth ζ ρ τ 0 r0
  set b := armingtonAKGrowth ζ ρ τ 1 r1
  have hn' : μ 0 * (ζ 0 * (ρ 0 + a)) ^ ((1 - ε) / τ) + μ 1 * (ζ 1 * (ρ 1 + b)) ^ ((1 - ε) / τ)
      = 1 := by rw [← h0.2.2, ← h1.2.2]; exact hn
  unfold armingtonF at hF
  rw [Fin.sum_univ_two] at hF
  -- comparison of each term with its value at `g`
  have cmp : ∀ (j : Fin 2) (x : ℝ), 0 < ρ j + x →
      (g < x → μ j * (ζ j * (ρ j + x)) ^ ((1 - ε) / τ) <
        μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ)) ∧
      (x < g → μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) <
        μ j * (ζ j * (ρ j + x)) ^ ((1 - ε) / τ)) := by
    intro j x hx
    refine ⟨fun hlt => mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg
      (mul_pos (hζ j) (hg j)) (mul_lt_mul_of_pos_left (by linarith) (hζ j)) he) (hμ j),
      fun hlt => mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg
      (mul_pos (hζ j) hx) (mul_lt_mul_of_pos_left (by linarith) (hζ j)) he) (hμ j)⟩
  have up : a ≤ g ∨ b ≤ g := by
    by_contra hc
    push Not at hc
    have := (cmp 0 a h0.1).1 hc.1
    have := (cmp 1 b h1.1).1 hc.2
    linarith
  have lo : g ≤ a ∨ g ≤ b := by
    by_contra hc
    push Not at hc
    have := (cmp 0 a h0.1).2 hc.1
    have := (cmp 1 b h1.1).2 hc.2
    linarith
  constructor <;> rw [abs_le] <;> constructor <;> rcases up with u | u <;>
    rcases lo with l | l <;>
    linarith [abs_nonneg (a - b), le_abs_self (a - b), neg_le_abs (a - b), neg_abs_le (a - b)]

/-- Acemoglu, Proposition 19.10 (global stability) and Exercise 19.14, MS pp. 777–778, 803: the
claim for `J` countries — along every AK world path with differentiable rental rates, every
rental rate converges to its steady-state value (19.38) and every country's growth rate
`K̇_j/K_j = r_j^τ/ζ_j − ρ_j` converges to `g*`, the root of (19.37). -/
def armingtonGlobalStability (J : ℕ) (μ ζ ρ : Fin J → ℝ) (τ ε : ℝ) : Prop :=
  ∀ r K r' : Fin J → ℝ → ℝ,
    ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x) r K →
    (∀ j t, 0 ≤ t → HasDerivAt (r j) (r' j t) t) →
    ∃ g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 ∧
      ∀ j, Tendsto (r j) atTop (𝓝 (armingtonSteadyRate ζ ρ τ g j)) ∧
        Tendsto (fun t => armingtonAKGrowth ζ ρ τ j (r j t)) atTop (𝓝 g)

/-- Acemoglu, Proposition 19.10 (global stability), proved for two countries: the growth gap
`ψ = g_0 − g_1` satisfies `ψ̇ = −λψ` with
`λ = (τ/ε)(s_1 r_0^τ/ζ_0 + s_0 r_1^τ/ζ_1) ≥ (τ/ε) min_j μ_j^{τ/(ε−1)}/ζ_j > 0`
(`armington_rpow_tau_lower`), so `ψ → 0` exponentially (`armington_gap_decay`); since the
two growth rates bracket `g*` (`armington_two_bracket`), both converge to `g*`, and the rental
rates converge to (19.38). -/
theorem armington_global_stability_two {μ ζ ρ : Fin 2 → ℝ} {τ ε : ℝ} (hμ : ∀ j, 0 < μ j)
    (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) : armingtonGlobalStability 2 μ ζ ρ τ ε := by
  intro r K r' hw hr'
  have hJ : 0 < 2 := two_pos
  obtain ⟨g, hg, hF⟩ := armingtonF_root_exists (ρ := ρ) hJ hμ hζ hτ hε
  have hεne : ε ≠ 0 := by linarith
  set ψ : ℝ → ℝ := fun u => armingtonAKGrowth ζ ρ τ 0 (r 0 u) - armingtonAKGrowth ζ ρ τ 1 (r 1 u)
    with hψ
  set s : Fin 2 → ℝ → ℝ := fun j u => μ j * r j u ^ (1 - ε) with hs
  set lam : ℝ → ℝ := fun u => ε⁻¹ * (τ * (r 0 u ^ τ / ζ 0) * s 1 u + τ * (r 1 u ^ τ / ζ 1) * s 0 u)
    with hlam
  set c : Fin 2 → ℝ := fun j => μ j ^ (τ / (ε - 1)) / ζ j with hc
  set l0 := ε⁻¹ * τ * min (c 0) (c 1) with hl0
  have hnorm : ∀ u, 0 ≤ u → s 0 u + s 1 u = 1 := fun u hu => by
    have := armington_world_normalisation hw (fun _ _ hx => hx) hJ hu
    rwa [Fin.sum_univ_two] at this
  have hspos : ∀ j u, 0 ≤ u → 0 < s j u := fun j u hu =>
    mul_pos (hμ j) (Real.rpow_pos_of_pos (hw.r_pos j u hu) _)
  have hgrowth : ∀ j u, 0 ≤ u → HasDerivAt (fun v => armingtonAKGrowth ζ ρ τ j (r j v))
      (τ * (r j u ^ τ / ζ j) * (r' j u / r j u)) u := fun j u hu =>
    armington_growth_hasDerivAt (hw.r_pos j u hu) (hr' j u hu)
  -- the gap equation
  have hgap : ∀ u, 0 < u → HasDerivAt ψ (-(lam u) * ψ u) u := by
    intro u hu
    refine ((hgrowth 0 u hu.le).sub (hgrowth 1 u hu.le)).congr_deriv ?_
    obtain ⟨hB, -⟩ := armington_log_derivative_identities hw hr' hμ hJ hε hu
    have hL := armington_world_growth_weighted hw hr' hμ hJ hε hu
    exact armington_two_gap_algebra hεne (hB 0) (hB 1) (hL.trans (Fin.sum_univ_two _))
      (hnorm u hu.le)
  -- the lower bound on the decay rate
  have hlam : ∀ u, 0 < u → l0 ≤ lam u := by
    intro u hu
    have hsle : ∀ j, s j u ≤ 1 := by
      intro j
      have := hnorm u hu.le
      have := hspos 0 u hu.le
      have := hspos 1 u hu.le
      fin_cases j
      · change s 0 u ≤ 1
        linarith
      · change s 1 u ≤ 1
        linarith
    have hb : ∀ j, c j ≤ r j u ^ τ / ζ j := fun j =>
      div_le_div_of_nonneg_right (armington_rpow_tau_lower (hμ j) (hw.r_pos j u hu.le) hε hτ.le
        (hsle j)) (hζ j).le
    have hm0 : min (c 0) (c 1) ≤ r 0 u ^ τ / ζ 0 := (min_le_left _ _).trans (hb 0)
    have hm1 : min (c 0) (c 1) ≤ r 1 u ^ τ / ζ 1 := (min_le_right _ _).trans (hb 1)
    have hs0 := (hspos 0 u hu.le).le
    have hs1 := (hspos 1 u hu.le).le
    have hsum := hnorm u hu.le
    have hετ : 0 ≤ ε⁻¹ * τ := by positivity
    have : min (c 0) (c 1) ≤ r 0 u ^ τ / ζ 0 * s 1 u + r 1 u ^ τ / ζ 1 * s 0 u := by
      have hms : min (c 0) (c 1) * (s 0 u + s 1 u) = min (c 0) (c 1) := by rw [hsum, mul_one]
      nlinarith [mul_nonneg (sub_nonneg.2 hm0) hs1, mul_nonneg (sub_nonneg.2 hm1) hs0]
    calc l0 = ε⁻¹ * τ * min (c 0) (c 1) := rfl
      _ ≤ ε⁻¹ * τ * (r 0 u ^ τ / ζ 0 * s 1 u + r 1 u ^ τ / ζ 1 * s 0 u) :=
          mul_le_mul_of_nonneg_left this hετ
      _ = lam u := by simp only [hlam]; ring
  have hl0pos : 0 < l0 := by
    have : 0 < min (c 0) (c 1) := lt_min (by have := hμ 0; have := hζ 0; positivity)
      (by have := hμ 1; have := hζ 1; positivity)
    have := inv_pos.mpr (show (0 : ℝ) < ε by linarith)
    positivity
  have hψc : ContinuousOn ψ (Ici 0) := fun u hu =>
    ((hgrowth 0 u hu).sub (hgrowth 1 u hu)).continuousAt.continuousWithinAt
  have hψlim := armington_gap_tendsto hl0pos (armington_gap_decay hψc hgap hlam)
  -- both growth rates converge to `g`
  have hgj : ∀ j, Tendsto (fun t => armingtonAKGrowth ζ ρ τ j (r j t)) atTop (𝓝 g) := by
    intro j
    have hb : ∀ t, 0 ≤ t → |armingtonAKGrowth ζ ρ τ j (r j t) - g| ≤ |ψ t| := by
      intro t ht
      have hn := hnorm t ht
      have hbr := armington_two_bracket hμ hζ hτ hε hg hF (hw.r_pos 0 t ht) (hw.r_pos 1 t ht) hn
      fin_cases j
      · exact hbr.1
      · exact hbr.2
    have habs : Tendsto (fun t => |ψ t|) atTop (𝓝 0) := by
      have := hψlim.abs
      rwa [abs_zero] at this
    have : Tendsto (fun t => armingtonAKGrowth ζ ρ τ j (r j t) - g) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds habs
        (Eventually.of_forall fun t => abs_nonneg _)
        (by filter_upwards [eventually_ge_atTop 0] with t ht using hb t ht)
    have := this.add_const g
    simpa using this
  refine ⟨g, hg, hF, fun j => ⟨?_, hgj j⟩⟩
  -- the rental rates converge to (19.38)
  have hcont : ContinuousAt (fun x => (ζ j * (ρ j + x)) ^ (1 / τ)) g :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).rpow_const
      (Or.inl (mul_pos (hζ j) (hg j)).ne')
  have := hcont.tendsto.comp (hgj j)
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact ((equation_19_38 (ε := ε) (hζ j) hτ (hw.r_pos j t ht) rfl).2.1).symm

/-- Acemoglu, Proposition 19.10, MS p. 777 (global stability), two countries
(`armington_global_stability_two`); the `J`-country statement `armingtonGlobalStability` is
deferred beyond `J = 2` (its analytic core is `exercise_19_14_lyapunov`). -/
theorem proposition_19_10_stability_two {μ ζ ρ : Fin 2 → ℝ} {τ ε : ℝ} (hμ : ∀ j, 0 < μ j)
    (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) : armingtonGlobalStability 2 μ ζ ρ τ ε :=
  armington_global_stability_two hμ hζ hτ hε

/-- Acemoglu, Exercise 19.14, MS p. 803: a rigorous proof of the global stability in
Proposition 19.10 for two countries (`armington_global_stability_two`). -/
theorem exercise_19_14_two {μ ζ ρ : Fin 2 → ℝ} {τ ε : ℝ} (hμ : ∀ j, 0 < μ j)
    (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) : armingtonGlobalStability 2 μ ζ ρ τ ε :=
  armington_global_stability_two hμ hζ hτ hε

/-- The derivative of the general model's income per unit of capital,
`h(x) = x + β x^{1−τ}`: `h'(x) = 1 + β(1−τ)x^{−τ}`. -/
theorem armington_general_income_hasDerivAt {J : ℕ} {β : Fin J → ℝ} {τ x : ℝ} (j : Fin J)
    (hx : 0 < x) :
    HasDerivAt (armingtonGeneralIncome β τ j) (1 + β j * ((1 - τ) * x ^ (-τ))) x := by
  have h := (hasDerivAt_id x).add ((Real.hasDerivAt_rpow_const (p := 1 - τ)
    (Or.inl hx.ne')).const_mul (β j))
  refine h.congr_deriv ?_
  rw [show (1 : ℝ) - τ - 1 = -τ by ring]

/-- Acemoglu, MS pp. 782–783 (the identities of the general model): along a world path with
income `Y_j = K_j h_j(r_j)` (`h_j > 0` differentiable) and differentiable rental rates, at every
`t > 0`, (i) `(ε − 1 + r_j h_j'(r_j)/h_j(r_j)) ṙ_j/r_j = Ẏ/Y − g_j` and
(ii) `Σ_j μ_j r_j^{1−ε} ṙ_j/r_j = 0`. -/
theorem armington_general_log_derivative_identities {J : ℕ} {μ : Fin J → ℝ} {ε : ℝ}
    {φ h h' r K r' : Fin J → ℝ → ℝ} (hw : ArmingtonWorld J μ ε φ h r K)
    (hh : ∀ j x, 0 < x → 0 < h j x) (hhd : ∀ j x, 0 < x → HasDerivAt (h j) (h' j x) x)
    (hr' : ∀ j t, 0 ≤ t → HasDerivAt (r j) (r' j t) t) (hμ : ∀ j, 0 < μ j) (hJ : 0 < J)
    (hε : 1 < ε) {t : ℝ} (ht : 0 < t) :
    (∀ j, (ε - 1 + r j t * h' j (r j t) / h j (r j t)) * (r' j t / r j t) =
      (∑ i, (K i t * φ i (r i t) * h i (r i t) + K i t * (h' i (r i t) * r' i t))) /
        (∑ i, K i t * h i (r i t)) - φ j (r j t)) ∧
    ∑ j, μ j * r j t ^ (1 - ε) * (r' j t / r j t) = 0 := by
  have hY := armington_world_income_pos hw hh hJ ht.le
  have hnear : ∀ᶠ u in 𝓝 t, 0 < u := Ioi_mem_nhds ht
  have hcomp : ∀ i, HasDerivAt (fun u => h i (r i u)) (h' i (r i t) * r' i t) t := fun i =>
    (hhd i _ (hw.r_pos i t ht.le)).comp t (hr' i t ht.le)
  have hYd : HasDerivAt (fun u => ∑ i, K i u * h i (r i u))
      (∑ i, (K i t * φ i (r i t) * h i (r i t) + K i t * (h' i (r i t) * r' i t))) t :=
    HasDerivAt.fun_sum fun i _ => (hw.law i t ht.le).mul (hcomp i)
  refine ⟨fun j => ?_, ?_⟩
  · have hrj := hw.r_pos j t ht.le
    have hhj := hh j _ hrj
    have hd : HasDerivAt (fun u => K j u * h j (r j u) * r j u ^ (ε - 1) -
        μ j * ∑ i, K i u * h i (r i u))
        ((K j t * φ j (r j t) * h j (r j t) + K j t * (h' j (r j t) * r' j t)) *
            r j t ^ (ε - 1) + K j t * h j (r j t) * (r' j t * (ε - 1) * r j t ^ (ε - 1 - 1)) -
          μ j * ∑ i, (K i t * φ i (r i t) * h i (r i t) + K i t * (h' i (r i t) * r' i t))) t :=
      (((hw.law j t ht.le).mul (hcomp j)).mul ((hr' j t ht.le).rpow_const
        (Or.inl hrj.ne'))).sub (hYd.const_mul (μ j))
    have htr : ∀ u, 0 < u → K j u * h j (r j u) * r j u ^ (ε - 1) =
        μ j * ∑ i, K i u * h i (r i u) := by
      intro u hu
      have e := hw.trade j u hu.le
      have hru := hw.r_pos j u hu.le
      have h2 : r j u ^ (1 - ε) * r j u ^ (ε - 1) = 1 := by
        rw [← Real.rpow_add hru]; simp
      rw [e]
      calc μ j * r j u ^ (1 - ε) * (∑ i, K i u * h i (r i u)) * r j u ^ (ε - 1)
          = μ j * (∑ i, K i u * h i (r i u)) * (r j u ^ (1 - ε) * r j u ^ (ε - 1)) := by ring
        _ = _ := by rw [h2, mul_one]
    have hc : (fun u => K j u * h j (r j u) * r j u ^ (ε - 1) - μ j * ∑ i, K i u * h i (r i u))
        =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hnear] with u hu
      rw [htr u hu, sub_self]
    have h0 := armington_deriv_zero_of_eventually_const hd hc
    have hre : r j t ^ (ε - 1 - 1) = r j t ^ (ε - 1) / r j t := by
      rw [Real.rpow_sub hrj, Real.rpow_one]
    rw [hre] at h0
    set Y' := ∑ i, (K i t * φ i (r i t) * h i (r i t) + K i t * (h' i (r i t) * r' i t))
    set Y := ∑ i, K i t * h i (r i t)
    have h0' : μ j * Y' = (K j t * h j (r j t) * r j t ^ (ε - 1)) * (φ j (r j t) +
        (ε - 1 + r j t * h' j (r j t) / h j (r j t)) * (r' j t / r j t)) := by
      have key : K j t * h j (r j t) * r j t ^ (ε - 1) *
          ((ε - 1 + r j t * h' j (r j t) / h j (r j t)) * (r' j t / r j t)) =
          K j t * h j (r j t) * (r' j t * (ε - 1) * (r j t ^ (ε - 1) / r j t)) +
            K j t * (h' j (r j t) * r' j t) * r j t ^ (ε - 1) := by
        have := hrj.ne'
        have := hhj.ne'
        field_simp
      rw [mul_add, key]
      linear_combination -h0
    rw [htr t ht, mul_assoc] at h0'
    have h1 := mul_left_cancel₀ (hμ j).ne' h0'
    rw [h1, mul_div_cancel_left₀ _ hY.ne']
    ring
  · have hN : HasDerivAt (fun u => ∑ j, μ j * r j u ^ (1 - ε))
        (∑ j, μ j * (r' j t * (1 - ε) * r j t ^ (1 - ε - 1))) t :=
      HasDerivAt.fun_sum fun j _ =>
        ((hr' j t ht.le).rpow_const (Or.inl (hw.r_pos j t ht.le).ne')).const_mul (μ j)
    have hc : (fun u => ∑ j, μ j * r j u ^ (1 - ε)) =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [hnear] with u hu
      exact armington_world_normalisation hw hh hJ hu.le
    have h0 := armington_deriv_zero_of_eventually_const hN hc
    have e : ∀ j, μ j * (r' j t * (1 - ε) * r j t ^ (1 - ε - 1)) =
        (1 - ε) * (μ j * r j t ^ (1 - ε) * (r' j t / r j t)) := by
      intro j
      have hrj := hw.r_pos j t ht.le
      rw [Real.rpow_sub hrj, Real.rpow_one]
      field_simp
    simp only [e] at h0
    rw [← Finset.mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by linarith)

/-- The two-country gap equation of the general model: with `e_j x_j = L − g_j`, `e_j > 0`,
`s_j > 0`, `s_0 x_0 + s_1 x_1 = 0`,
`A_0 x_0 − A_1 x_1 = −((A_0 s_1 + A_1 s_0)/(e_1 s_0 + e_0 s_1))(g_0 − g_1)`. -/
theorem armington_general_two_gap_algebra {e0 e1 x0 x1 L g0 g1 s0 s1 A0 A1 : ℝ} (he0 : 0 < e0)
    (he1 : 0 < e1) (hs0 : 0 < s0) (hs1 : 0 < s1) (h0 : e0 * x0 = L - g0)
    (h1 : e1 * x1 = L - g1) (hA : s0 * x0 + s1 * x1 = 0) :
    A0 * x0 - A1 * x1 = -((A0 * s1 + A1 * s0) / (e1 * s0 + e0 * s1)) * (g0 - g1) := by
  have hD : 0 < e1 * s0 + e0 * s1 := by positivity
  have e0' : x0 = (L - g0) / e0 := by rw [eq_div_iff he0.ne']; linarith
  have e1' : x1 = (L - g1) / e1 := by rw [eq_div_iff he1.ne']; linarith
  rw [e0', e1'] at hA ⊢
  have hL : L * (e1 * s0 + e0 * s1) = e1 * s0 * g0 + e0 * s1 * g1 := by
    field_simp at hA
    linarith
  have hLv : L = (e1 * s0 * g0 + e0 * s1 * g1) / (e1 * s0 + e0 * s1) := by
    rw [eq_div_iff hD.ne']; exact hL
  rw [hLv]
  field_simp
  ring

/-- Acemoglu, Proposition 19.12 (global stability), MS p. 782, as a proposition for `J`
countries in the general model with income `Y_j = K_j(r_j + β_j r_j^{1−τ})`: along every
world path with differentiable rental rates, rental rates converge to (19.38) and growth rates
to `g*`. -/
def armingtonGeneralGlobalStability (J : ℕ) (μ ζ ρ β : Fin J → ℝ) (τ ε : ℝ) : Prop :=
  ∀ r K r' : Fin J → ℝ → ℝ,
    ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (armingtonGeneralIncome β τ) r K →
    (∀ j t, 0 ≤ t → HasDerivAt (r j) (r' j t) t) →
    ∃ g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 ∧
      ∀ j, Tendsto (r j) atTop (𝓝 (armingtonSteadyRate ζ ρ τ g j)) ∧
        Tendsto (fun t => armingtonAKGrowth ζ ρ τ j (r j t)) atTop (𝓝 g)

/-- Acemoglu, Proposition 19.12 (global stability) and Exercise 19.18, proved for two
countries: as in `armington_global_stability_two`, the growth gap obeys `ψ̇ = −λψ`, now with
`λ = (A_0 s_1 + A_1 s_0)/(e_1 s_0 + e_0 s_1)`, `A_j = τ r_j^τ/ζ_j`, `e_j = ε − 1 + η_j`,
`η_j = r h_j'/h_j ∈ (0, 1]`; hence `λ ≥ (τ/ε) min_j μ_j^{τ/(ε−1)}/ζ_j` and the same bracketing
argument applies. -/
theorem armington_general_global_stability_two {μ ζ ρ β : Fin 2 → ℝ} {τ ε : ℝ}
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hε : 1 < ε) : armingtonGeneralGlobalStability 2 μ ζ ρ β τ ε := by
  intro r K r' hw hr'
  have hJ : 0 < 2 := two_pos
  have hh : ∀ j x, 0 < x → 0 < armingtonGeneralIncome β τ j x := fun j x hx => by
    unfold armingtonGeneralIncome
    have := hβ j
    positivity
  set h' : Fin 2 → ℝ → ℝ := fun j x => 1 + β j * ((1 - τ) * x ^ (-τ)) with hh'
  have hhd : ∀ j x, 0 < x → HasDerivAt (armingtonGeneralIncome β τ j) (h' j x) x :=
    fun j x hx => armington_general_income_hasDerivAt j hx
  obtain ⟨g, hg, hF⟩ := armingtonF_root_exists (ρ := ρ) hJ hμ hζ hτ hε
  set ψ : ℝ → ℝ := fun u => armingtonAKGrowth ζ ρ τ 0 (r 0 u) - armingtonAKGrowth ζ ρ τ 1 (r 1 u)
    with hψ
  set s : Fin 2 → ℝ → ℝ := fun j u => μ j * r j u ^ (1 - ε) with hs
  set e : Fin 2 → ℝ → ℝ := fun j u =>
    ε - 1 + r j u * h' j (r j u) / armingtonGeneralIncome β τ j (r j u) with he
  set A : Fin 2 → ℝ → ℝ := fun j u => τ * (r j u ^ τ / ζ j) with hA
  set lam : ℝ → ℝ := fun u => (A 0 u * s 1 u + A 1 u * s 0 u) / (e 1 u * s 0 u + e 0 u * s 1 u)
    with hlam
  set c : Fin 2 → ℝ := fun j => μ j ^ (τ / (ε - 1)) / ζ j with hc
  set l0 := ε⁻¹ * τ * min (c 0) (c 1) with hl0
  have hnorm : ∀ u, 0 ≤ u → s 0 u + s 1 u = 1 := fun u hu => by
    have := armington_world_normalisation hw hh hJ hu
    rwa [Fin.sum_univ_two] at this
  have hspos : ∀ j u, 0 ≤ u → 0 < s j u := fun j u hu =>
    mul_pos (hμ j) (Real.rpow_pos_of_pos (hw.r_pos j u hu) _)
  have heb : ∀ j u, 0 ≤ u → 0 < e j u ∧ e j u ≤ ε := by
    intro j u hu
    have hr := hw.r_pos j u hu
    have hb := hβ j
    have hx : 0 < r j u ^ (1 - τ) := Real.rpow_pos_of_pos hr _
    have hhpos := hh j _ hr
    have hη : r j u * h' j (r j u) = r j u + β j * (1 - τ) * r j u ^ (1 - τ) := by
      simp only [hh']
      rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_neg hr.le]
      have := (Real.rpow_pos_of_pos hr τ).ne'
      field_simp
    have hηpos : 0 < r j u * h' j (r j u) / armingtonGeneralIncome β τ j (r j u) := by
      rw [hη]
      have : 0 < 1 - τ := by linarith
      positivity
    have hηle : r j u * h' j (r j u) / armingtonGeneralIncome β τ j (r j u) ≤ 1 := by
      rw [hη, div_le_one hhpos]
      unfold armingtonGeneralIncome
      nlinarith [mul_pos hb hx]
    simp only [he]
    constructor <;> linarith
  have hgrowth : ∀ j u, 0 ≤ u → HasDerivAt (fun v => armingtonAKGrowth ζ ρ τ j (r j v))
      (τ * (r j u ^ τ / ζ j) * (r' j u / r j u)) u := fun j u hu =>
    armington_growth_hasDerivAt (hw.r_pos j u hu) (hr' j u hu)
  have hgap : ∀ u, 0 < u → HasDerivAt ψ (-(lam u) * ψ u) u := by
    intro u hu
    refine ((hgrowth 0 u hu.le).sub (hgrowth 1 u hu.le)).congr_deriv ?_
    obtain ⟨hB, hA0⟩ := armington_general_log_derivative_identities hw hh hhd hr' hμ hJ hε hu
    rw [Fin.sum_univ_two] at hA0
    exact armington_general_two_gap_algebra (heb 0 u hu.le).1 (heb 1 u hu.le).1
      (hspos 0 u hu.le) (hspos 1 u hu.le) (hB 0) (hB 1) hA0
  have hlam : ∀ u, 0 < u → l0 ≤ lam u := by
    intro u hu
    have hsle : ∀ j, s j u ≤ 1 := by
      intro j
      have := hnorm u hu.le
      have := hspos 0 u hu.le
      have := hspos 1 u hu.le
      fin_cases j
      · change s 0 u ≤ 1
        linarith
      · change s 1 u ≤ 1
        linarith
    have hb : ∀ j, τ * c j ≤ A j u := fun j =>
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (armington_rpow_tau_lower (hμ j)
        (hw.r_pos j u hu.le) hε hτ.le (hsle j)) (hζ j).le) hτ.le
    have hm0 : τ * min (c 0) (c 1) ≤ A 0 u :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hτ.le).trans (hb 0)
    have hm1 : τ * min (c 0) (c 1) ≤ A 1 u :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hτ.le).trans (hb 1)
    have hs0 := hspos 0 u hu.le
    have hs1 := hspos 1 u hu.le
    have hsum := hnorm u hu.le
    obtain ⟨he0, he0ε⟩ := heb 0 u hu.le
    obtain ⟨he1, he1ε⟩ := heb 1 u hu.le
    have hD : 0 < e 1 u * s 0 u + e 0 u * s 1 u := by positivity
    have hDle : e 1 u * s 0 u + e 0 u * s 1 u ≤ ε := by nlinarith
    have hnum : τ * min (c 0) (c 1) ≤ A 0 u * s 1 u + A 1 u * s 0 u := by
      have hms : τ * min (c 0) (c 1) * (s 0 u + s 1 u) = τ * min (c 0) (c 1) := by
        rw [hsum, mul_one]
      nlinarith [mul_le_mul_of_nonneg_right hm0 hs1.le, mul_le_mul_of_nonneg_right hm1 hs0.le]
    have hmpos : 0 ≤ τ * min (c 0) (c 1) := by
      have : 0 < min (c 0) (c 1) := lt_min (by have := hμ 0; have := hζ 0; positivity)
        (by have := hμ 1; have := hζ 1; positivity)
      positivity
    calc l0 = τ * min (c 0) (c 1) / ε := by simp only [hl0]; field_simp
      _ ≤ τ * min (c 0) (c 1) / (e 1 u * s 0 u + e 0 u * s 1 u) :=
          div_le_div_of_nonneg_left hmpos hD hDle
      _ ≤ lam u := div_le_div_of_nonneg_right hnum hD.le
  have hl0pos : 0 < l0 := by
    have : 0 < min (c 0) (c 1) := lt_min (by have := hμ 0; have := hζ 0; positivity)
      (by have := hμ 1; have := hζ 1; positivity)
    have := inv_pos.mpr (show (0 : ℝ) < ε by linarith)
    positivity
  have hψc : ContinuousOn ψ (Ici 0) := fun u hu =>
    ((hgrowth 0 u hu).sub (hgrowth 1 u hu)).continuousAt.continuousWithinAt
  have hψlim := armington_gap_tendsto hl0pos (armington_gap_decay hψc hgap hlam)
  have hgj : ∀ j, Tendsto (fun t => armingtonAKGrowth ζ ρ τ j (r j t)) atTop (𝓝 g) := by
    intro j
    have hb : ∀ t, 0 ≤ t → |armingtonAKGrowth ζ ρ τ j (r j t) - g| ≤ |ψ t| := by
      intro t ht
      have hbr := armington_two_bracket hμ hζ hτ hε hg hF (hw.r_pos 0 t ht) (hw.r_pos 1 t ht)
        (hnorm t ht)
      fin_cases j
      · exact hbr.1
      · exact hbr.2
    have habs : Tendsto (fun t => |ψ t|) atTop (𝓝 0) := by
      have := hψlim.abs
      rwa [abs_zero] at this
    have : Tendsto (fun t => armingtonAKGrowth ζ ρ τ j (r j t) - g) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds habs
        (Eventually.of_forall fun t => abs_nonneg _)
        (by filter_upwards [eventually_ge_atTop 0] with t ht using hb t ht)
    have := this.add_const g
    simpa using this
  refine ⟨g, hg, hF, fun j => ⟨?_, hgj j⟩⟩
  have hcont : ContinuousAt (fun x => (ζ j * (ρ j + x)) ^ (1 / τ)) g :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).rpow_const
      (Or.inl (mul_pos (hζ j) (hg j)).ne')
  have := hcont.tendsto.comp (hgj j)
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact ((equation_19_38 (ε := ε) (hζ j) hτ (hw.r_pos j t ht) rfl).2.1).symm

/-- Acemoglu, Exercise 19.18, MS p. 803 (stability part of Proposition 19.12), two countries
(`armington_general_global_stability_two`). -/
theorem exercise_19_18_stability_two {μ ζ ρ β : Fin 2 → ℝ} {τ ε : ℝ}
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hε : 1 < ε) : armingtonGeneralGlobalStability 2 μ ζ ρ β τ ε :=
  armington_general_global_stability_two hμ hζ hβ hτ hτ1 hε

end ArmingtonStability

end Acemoglu.TradeAndGrowth
