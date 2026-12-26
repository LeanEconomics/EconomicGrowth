/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.BlanchardAggregation
import AcemogluOverlappingGenerations.BlanchardSteadyState

/-! # Exercises 9.25 and 9.29: technological progress and non-Ricardian taxes (Acemoglu §9.8)

Acemoglu, Exercises 9.25 and 9.29, MS p. 380.

* Exercise 9.25 (labour-augmenting progress at rate `g`, variables per effective worker):
  `exercise_9_25_detrend` (detrended individual consumption grows at `r − ρ − g`, detrended human
  wealth satisfies `Ω̇ = (r + ν − g)Ω − ŵ`), `exercise_9_25_euler` (the detrended (9.49)
  `ċ = (f'(k) − δ − ρ − g)c − (ρ + ν)nk` with `k̇ = f(k) − (n − ν + δ + g)k − c`),
  `exercise_9_25_steady_state` (the system is (9.43), (9.49) with `δ + g` for `δ`: unique steady
  state), `exercise_9_25_growth_effect` (faster progress lowers `k*` per effective worker).
* Exercise 9.29 (government spending `G`, lump-sum taxes `T`, debt `b`): `exercise_9_29`
  (`ċ = (f'(k) − δ − ρ)c − (ρ + ν)n(k + b)`: taxes enter only through debt),
  `exercise_9_29_nonricardian` (at the same `(k, c)`, economies with different debt — i.e.
  different tax timing — have different consumption dynamics iff `n ≠ 0`; with `n = 0` the debt
  drops out, the Ricardian case).
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Set

section Exercises

/-- Acemoglu, Exercise 9.25, MS p. 380: detrending by `e^{gt}`. If individual consumption follows
(9.44) `ċ = (r − ρ)c`, then `ĉ = e^{−gt}c` grows at `r − ρ − g`; if human wealth satisfies
`ω̇ = (r + ν)ω − e^{gt}ŵ`, then `Ω̂ = e^{−gt}ω` satisfies `Ω̂' = (r + ν − g)Ω̂ − ŵ`. -/
theorem exercise_9_25_detrend {ρ ν g r t ŵ : ℝ} {c ω : ℝ → ℝ}
    (hc : HasDerivAt c ((r - ρ) * c t) t)
    (hω : HasDerivAt ω ((r + ν) * ω t - Real.exp (g * t) * ŵ) t) :
    HasDerivAt (fun s => Real.exp (-g * s) * c s) ((r - ρ - g) * (Real.exp (-g * t) * c t)) t ∧
      HasDerivAt (fun s => Real.exp (-g * s) * ω s)
        ((r + ν - g) * (Real.exp (-g * t) * ω t) - ŵ) t := by
  have hE : HasDerivAt (fun s => Real.exp (-g * s)) (Real.exp (-g * t) * (-g)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-g)).exp
  have he : Real.exp (-g * t) * Real.exp (g * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  refine ⟨?_, ?_⟩
  · convert hE.mul hc using 1
    ring
  · convert hE.mul hω using 1
    linear_combination ŵ * he

/-- Acemoglu, Exercise 9.25, MS p. 380: per effective worker, with
`c = (ρ + ν)(k + Ω)` at all dates, `k̇ = f(k) − (n − ν + δ + g)k − c` and
`Ω̇ = (f'(k) − δ + ν − g)Ω − (f(k) − kf'(k))`: `ċ = (f'(k) − δ − ρ − g)c − (ρ + ν)nk`. -/
theorem exercise_9_25_euler {ρ ν n δ g t : ℝ} {f f' k Ω c : ℝ → ℝ}
    (h947 : ∀ s, c s = (ρ + ν) * (k s + Ω s))
    (hk : HasDerivAt k (f (k t) - (n - ν + δ + g) * k t - c t) t)
    (hΩ : HasDerivAt Ω ((f' (k t) - δ + ν - g) * Ω t - (f (k t) - k t * f' (k t))) t) :
    HasDerivAt c ((f' (k t) - δ - ρ - g) * c t - (ρ + ν) * n * k t) t := by
  convert equation_9_48 h947 hk hΩ using 1
  rw [h947 t]
  ring

/-- Acemoglu, Exercise 9.25, MS p. 380: the detrended steady state is unique (Proposition 9.10's
steady-state part with `δ + g ≥ 0` in place of `δ`). -/
theorem exercise_9_25_steady_state (T : BlanchardTechnology) {ρ ν n δ g : ℝ} (hρ : 0 < ρ)
    (hν : 0 < ν) (hn : ν < n) (hδg : 0 ≤ δ + g) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ T.f p.1 - (n - ν + (δ + g)) * p.1 - p.2 = 0 ∧
      (T.df p.1 - (δ + g) - ρ) * p.2 - (ρ + ν) * n * p.1 = 0 :=
  proposition_9_10_steady_state T hρ hν hn hδg

/-- Acemoglu, Exercise 9.25, MS p. 380 (impact of faster progress): if `k₁`, `k₂` are detrended
steady states for `g₁ < g₂` (roots of (9.51) with `δ + gᵢ`, with `f'(k₂) > ρ + δ + g₂`), then
`k₂ < k₁`. -/
theorem exercise_9_25_growth_effect (T : BlanchardTechnology) {ρ ν n δ g₁ g₂ k₁ k₂ : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (hn : ν < n) (hg : g₁ < g₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hd₂ : ρ + (δ + g₂) < T.df k₂)
    (h₁ : blanchard_steadyGap T ρ ν n (δ + g₁) k₁ = 0)
    (h₂ : blanchard_steadyGap T ρ ν n (δ + g₂) k₂ = 0) : k₂ < k₁ := by
  by_contra hcon
  push Not at hcon
  have havg : T.f k₂ / k₂ ≤ T.f k₁ / k₁ := (blanchard_avg_strictAnti T).antitoneOn hk₁ hk₂ hcon
  have hdf : T.df k₂ ≤ T.df k₁ := T.df_anti.antitoneOn hk₁ hk₂ hcon
  have hA : 0 < (ρ + ν) * n := mul_pos (by linarith) (by linarith)
  have h3 : (ρ + ν) * n / (T.df k₁ - (δ + g₁) - ρ) < (ρ + ν) * n / (T.df k₂ - (δ + g₂) - ρ) :=
    div_lt_div_of_pos_left hA (by linarith) (by linarith)
  simp only [blanchard_steadyGap] at h₁ h₂
  linarith

/-- Acemoglu, Exercise 9.29, MS p. 380: with per-capita government spending `G`, lump-sum taxes
`T` and debt `b`, (9.47) becomes `c = (ρ + ν)(k + b + ω)` with human wealth net of taxes
`ω̇ = (r + ν)ω − (w − T)`; with `k̇ = f(k) − (n − ν + δ)k − c − G` and the government budget
`ḃ = (r − (n − ν))b + G − T`, consumption follows `ċ = (f'(k) − δ − ρ)c − (ρ + ν)n(k + b)`. -/
theorem exercise_9_29 {ρ ν n δ t G : ℝ} {f f' k b ω c Tx : ℝ → ℝ}
    (h947 : ∀ s, c s = (ρ + ν) * ((k s + b s) + ω s))
    (hk : HasDerivAt k (f (k t) - (n - ν + δ) * k t - c t - G) t)
    (hb : HasDerivAt b ((f' (k t) - δ - (n - ν)) * b t + G - Tx t) t)
    (hω : HasDerivAt ω ((f' (k t) - δ + ν) * ω t - (f (k t) - k t * f' (k t) - Tx t)) t) :
    HasDerivAt c ((f' (k t) - δ - ρ) * c t - (ρ + ν) * n * (k t + b t)) t := by
  convert equation_9_48 (a := fun s => k s + b s) h947 (hk.add hb) hω using 1
  rw [h947 t]
  ring

/-- Acemoglu, Exercise 9.29, MS p. 380 (non-Ricardian): two economies at the same `(k, c)` whose
tax histories left different debt `b₁ ≠ b₂` have different consumption dynamics iff `n ≠ 0`
(`ρ + ν ≠ 0`): with births the timing of taxes matters; with `n = 0` the debt term vanishes
(Ricardian equivalence, as with infinitely lived households). -/
theorem exercise_9_29_nonricardian {ρ ν n δ k c dfk b₁ b₂ : ℝ} (hρν : ρ + ν ≠ 0) :
    (dfk - δ - ρ) * c - (ρ + ν) * n * (k + b₁) ≠ (dfk - δ - ρ) * c - (ρ + ν) * n * (k + b₂) ↔
      n ≠ 0 ∧ b₁ ≠ b₂ := by
  constructor
  · intro h
    refine ⟨fun hn => h (by rw [hn]; ring), fun hb => h (by rw [hb])⟩
  · rintro ⟨hn, hb⟩ h
    have : (ρ + ν) * n * (b₂ - b₁) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hρν h2
      · exact hn h2
    · exact hb (by linarith)

end Exercises

end Acemoglu.OverlappingGenerations
