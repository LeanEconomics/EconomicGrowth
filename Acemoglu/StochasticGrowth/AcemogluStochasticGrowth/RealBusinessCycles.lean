/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticGrowth.BrockMirmanLog
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The real-business-cycle model (Acemoglu, §17.3: (17.22), (17.23), Example 17.2,
Exercises 17.18–17.19)

* `rbc_logBellman`: the Bellman equation (17.22) with `u(C, L) = ln C + h(L)`,
  `F = zK^αL^{1−α}`, `δ = 1`, a finite chain and `L ∈ (0, L̄]`.
* `rbc_logBellman_of`: `V(K, z) = A(z) + α/(1 − αβ) ln K` solves (17.22) when `L*` maximises
  `(1 − α)/(1 − αβ) ln L + h(L)` and `A` solves a linear system; the maximisers are exactly
  `(L, K′)` with `L` a maximiser and `K′ = αβzK^αL^{1−α}`.
* `example_17_2`: `h(L) = −γL`: the policies `π^k = αβzK^αL^{1−α}` and
  `π^l = (1 − α)/(γ(1 − αβ))` (constant hours) are the unique maximisers;
  `example_17_2_euler` (the Euler equation in (17.23) holds for any chain),
  `example_17_2_B` (the guess `BzK^αL^{1−α}` forces `B = αβ`), `example_17_2_labour` (the
  intratemporal condition in (17.23) holds exactly at `π^l`).
* `exercise_17_19`: for `h` continuous, decreasing and concave on `[0, L̄]`, a maximiser `L*`
  exists, it is unique, and optimal labour equals `L*` at every `(K, z)`.
* `equation_17_23_labour`, `equation_17_23_euler`: the two conditions (17.23) in general.
* `exercise_17_18_*`: labour-augmenting growth `A(t + 1) = (1 + g)A(t)`: the detrended resource
  constraint, and the discount factor `β(1 + g)^{1−σ}` for utilities homogeneous of degree `1 − σ`
  in `C` (and an additive constant for `ln C + h(L)`).
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology
open Acemoglu.StochasticDynamicProgramming

section RBCLog

variable {N : ℕ} {α β : ℝ}

/-- The right-hand side of (17.22) with `u(C, L) = ln C + h(L)`, `F(K, L, z) = zK^αL^{1−α}`,
`δ = 1`: `ln(zK^αL^{1−α} − K′) + h(L) + βE[V(K′, z′) | z]`. -/
noncomputable def rbc_logRHS (q : Fin N → Fin N → ℝ) (zv : Fin N → ℝ) (α β : ℝ) (h : ℝ → ℝ)
    (V : ℝ → Fin N → ℝ) (K : ℝ) (j' : Fin N) (L K' : ℝ) : ℝ :=
  Real.log (zv j' * K ^ α * L ^ (1 - α) - K') + h L + β * finiteChain_E q (fun j => V K' j) j'

/-- **Acemoglu, (17.22), MS p. 660, with `u = ln C + h(L)`, Cobb–Douglas, `δ = 1`:** for `K > 0`,
`V(K, z)` is the maximum of `rbc_logRHS` over `L ∈ (0, L̄]` and `K′ ∈ (0, zK^αL^{1−α})`. -/
def rbc_logBellman (q : Fin N → Fin N → ℝ) (zv : Fin N → ℝ) (α β : ℝ) (h : ℝ → ℝ) (Lbar : ℝ)
    (V : ℝ → Fin N → ℝ) : Prop :=
  ∀ K, 0 < K → ∀ j',
    (∀ L, 0 < L → L ≤ Lbar → ∀ K', 0 < K' → K' < zv j' * K ^ α * L ^ (1 - α) →
      rbc_logRHS q zv α β h V K j' L K' ≤ V K j') ∧
    ∃ L K', 0 < L ∧ L ≤ Lbar ∧ 0 < K' ∧ K' < zv j' * K ^ α * L ^ (1 - α) ∧
      V K j' = rbc_logRHS q zv α β h V K j' L K'

/-- The saving step of Example 17.1 in closed form: with `s = βα/(1 − αβ)`,
`ln(x/(1 + s)) + s ln(sx/(1 + s)) = C(α, β) + ln x/(1 − αβ)` and `sx/(1 + s) = αβx`. -/
theorem rbc_log_identity (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {x : ℝ}
    (hx : 0 < x) :
    Real.log (x / (1 + β * StokeyLucasPrescott.DeterministicDP.coefB α β)) +
        β * StokeyLucasPrescott.DeterministicDP.coefB α β *
          Real.log (β * StokeyLucasPrescott.DeterministicDP.coefB α β * x /
            (1 + β * StokeyLucasPrescott.DeterministicDP.coefB α β)) =
      StokeyLucasPrescott.DeterministicDP.coefC α β + Real.log x / (1 - α * β) ∧
    β * StokeyLucasPrescott.DeterministicDP.coefB α β * x /
        (1 + β * StokeyLucasPrescott.DeterministicDP.coefB α β) = α * β * x := by
  have hab : α * β < 1 := by nlinarith
  have hab0 : 0 < α * β := mul_pos hα0 hβ0
  have h1 : 1 - α * β ≠ 0 := by linarith
  have h1' : 1 - β * α ≠ 0 := by rwa [mul_comm]
  have hsum : 1 + β * StokeyLucasPrescott.DeterministicDP.coefB α β = 1 / (1 - α * β) := by
    rw [StokeyLucasPrescott.DeterministicDP.coefB]; field_simp; ring
  have e2 : β * StokeyLucasPrescott.DeterministicDP.coefB α β * x /
      (1 + β * StokeyLucasPrescott.DeterministicDP.coefB α β) = α * β * x := by
    rw [hsum, StokeyLucasPrescott.DeterministicDP.coefB]; field_simp
  refine ⟨?_, e2⟩
  rw [e2, hsum, show x / (1 / (1 - α * β)) = (1 - α * β) * x by field_simp,
    Real.log_mul h1 hx.ne', Real.log_mul hab0.ne' hx.ne']
  simp only [StokeyLucasPrescott.DeterministicDP.coefB, StokeyLucasPrescott.DeterministicDP.coefC]
  field_simp
  ring

/-- **Verification of the log RBC value function.** Let `a = (1 − α)/(1 − αβ)`, let `L* ∈ (0, L̄]`
maximise `a ln L + h(L)` on `(0, L̄]`, and let `A` solve
`A(z) = ln z/(1 − αβ) + C + a ln L* + h(L*) + βE[A(z′) | z]`. Then
`V(K, z) = A(z) + α/(1 − αβ) ln K` solves (17.22), and `(L, K′)` attains the maximum iff
`a ln L + h(L) = a ln L* + h(L*)` and `K′ = αβzK^αL^{1−α}`. -/
theorem rbc_logBellman_of {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {h : ℝ → ℝ} {Lbar Lstar : ℝ} (hL0 : 0 < Lstar) (hL1 : Lstar ≤ Lbar)
    (hL : ∀ L, 0 < L → L ≤ Lbar → (1 - α) / (1 - α * β) * Real.log L + h L ≤
      (1 - α) / (1 - α * β) * Real.log Lstar + h Lstar)
    {A : Fin N → ℝ} (hA : ∀ j', A j' = Real.log (zv j') / (1 - α * β) +
      StokeyLucasPrescott.DeterministicDP.coefC α β +
      ((1 - α) / (1 - α * β) * Real.log Lstar + h Lstar) + β * finiteChain_E q A j') :
    rbc_logBellman q zv α β h Lbar
        (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K) ∧
      ∀ K, 0 < K → ∀ j' L K', 0 < L → L ≤ Lbar → 0 < K' → K' < zv j' * K ^ α * L ^ (1 - α) →
        (rbc_logRHS q zv α β h
            (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K)
            K j' L K' = A j' + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K ↔
        ((1 - α) / (1 - α * β) * Real.log L + h L =
            (1 - α) / (1 - α * β) * Real.log Lstar + h Lstar ∧
          K' = α * β * (zv j' * K ^ α * L ^ (1 - α)))) := by
  have hab : α * β < 1 := by nlinarith
  have h1 : 1 - α * β ≠ 0 := by linarith
  set B := StokeyLucasPrescott.DeterministicDP.coefB α β with hBdef
  set a := (1 - α) / (1 - α * β)
  have hs : 0 < β * B := mul_pos hβ0 (StokeyLucasPrescott.DeterministicDP.coefB_pos hα0 hα1 hβ1)
  set V : ℝ → Fin N → ℝ := fun K j => A j + B * Real.log K
  have hx : ∀ K L j', 0 < K → 0 < L → 0 < zv j' * K ^ α * L ^ (1 - α) := fun K L j' hK hL => by
    have := hz j'; have := Real.rpow_pos_of_pos hK α; have := Real.rpow_pos_of_pos hL (1 - α)
    positivity
  have hlogx : ∀ K L j', 0 < K → 0 < L → Real.log (zv j' * K ^ α * L ^ (1 - α)) =
      Real.log (zv j') + α * Real.log K + (1 - α) * Real.log L := fun K L j' hK hL => by
    have := hz j'; have := Real.rpow_pos_of_pos hK α; have := Real.rpow_pos_of_pos hL (1 - α)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hK, Real.log_rpow hL]
  have hrhs : ∀ K j' L K', rbc_logRHS q zv α β h V K j' L K' =
      (Real.log (zv j' * K ^ α * L ^ (1 - α) - K') + β * B * Real.log K') + h L +
        β * finiteChain_E q A j' := fun K j' L K' => by
    simp only [rbc_logRHS, V, brockMirman_E_affine, finiteChain_E_const hq]
    ring
  -- the value after the optimal saving choice
  have hbound : ∀ K j' L, 0 < K → 0 < L →
      Real.log (zv j' * K ^ α * L ^ (1 - α) / (1 + β * B)) +
        β * B * Real.log (β * B * (zv j' * K ^ α * L ^ (1 - α)) / (1 + β * B)) + h L +
        β * finiteChain_E q A j' =
      V K j' - (a * Real.log Lstar + h Lstar) + (a * Real.log L + h L) := fun K j' L hK hL => by
    rw [(rbc_log_identity hα0 hα1 hβ0 hβ1 (hx K L j' hK hL)).1, hlogx K L j' hK hL]
    simp only [V, hA j', hBdef, StokeyLucasPrescott.DeterministicDP.coefB, a]
    field_simp
    ring
  have hopt : ∀ K j', 0 < K → β * B * (zv j' * K ^ α * Lstar ^ (1 - α)) / (1 + β * B) =
      α * β * (zv j' * K ^ α * Lstar ^ (1 - α)) := fun K j' hK =>
    (rbc_log_identity hα0 hα1 hβ0 hβ1 (hx K Lstar j' hK hL0)).2
  refine ⟨fun K hK j' => ⟨fun L hL0' hL1' K' hK0 hK1 => ?_, ?_⟩,
    fun K hK j' L K' hL0' hL1' hK0 hK1 => ⟨fun heq => ?_, ?_⟩⟩
  · have hsav := brockMirman_logSaving (hx K L j' hK hL0') hs hK0 hK1
    rw [hrhs]
    have := hbound K j' L hK hL0'
    have := hL L hL0' hL1'
    linarith
  · obtain ⟨hy0, hy1⟩ := brockMirman_logSaving_mem (hx K Lstar j' hK hL0) hs
    refine ⟨Lstar, _, hL0, hL1, hy0, hy1, ?_⟩
    rw [hrhs, brockMirman_logSaving_cons hs]
    have := hbound K j' Lstar hK hL0
    linarith
  · have hlab := hL L hL0' hL1'
    have hb := hbound K j' L hK hL0'
    rw [hrhs] at heq
    have hsav := brockMirman_logSaving (hx K L j' hK hL0') hs hK0 hK1
    have hK' : K' = β * B * (zv j' * K ^ α * L ^ (1 - α)) / (1 + β * B) := by
      by_contra hne
      have := brockMirman_logSaving_lt (hx K L j' hK hL0') hs hK0 hK1 hne
      change _ = V K j' at heq
      linarith
    refine ⟨?_, hK'.trans (rbc_log_identity hα0 hα1 hβ0 hβ1 (hx K L j' hK hL0')).2⟩
    change _ = V K j' at heq
    linarith
  · rintro ⟨hlab, hK'⟩
    rw [hrhs, ← (rbc_log_identity hα0 hα1 hβ0 hβ1 (hx K L j' hK hL0')).2] at *
    rw [hK', brockMirman_logSaving_cons hs]
    have := hbound K j' L hK hL0'
    change _ = V K j'
    linarith

/-- **The labour step.** For `a, γ > 0`, `a ln L − γL ≤ a ln(a/γ) − a` for every `L > 0`, with
equality only at `L = a/γ`. -/
theorem rbc_labour {a γ L : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hL : 0 < L) :
    a * Real.log L - γ * L ≤ a * Real.log (a / γ) - γ * (a / γ) ∧
      (a * Real.log L - γ * L = a * Real.log (a / γ) - γ * (a / γ) → L = a / γ) := by
  have hs : 0 < a / γ := div_pos ha hγ
  have key : a * (L / (a / γ) - 1) = γ * L - γ * (a / γ) := by field_simp
  refine ⟨?_, fun heq => ?_⟩
  · have h := Real.log_le_sub_one_of_pos (div_pos hL hs)
    rw [Real.log_div hL.ne' hs.ne'] at h
    nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  · by_contra hne
    have hne' : L / (a / γ) ≠ 1 := fun e => hne ((div_eq_one_iff_eq hs.ne').1 e)
    have h := Real.log_lt_sub_one_of_pos (div_pos hL hs) hne'
    rw [Real.log_div hL.ne' hs.ne'] at h
    nlinarith [mul_lt_mul_of_pos_left h ha]

/-- The linear system for `A(z)` in Example 17.2 (`h(L) = −γL`, `L* = (1 − α)/(γ(1 − αβ))`). -/
def rbc_logSystem (q : Fin N → Fin N → ℝ) (zv : Fin N → ℝ) (α β : ℝ) (h : ℝ → ℝ) (Lstar : ℝ)
    (A : Fin N → ℝ) : Prop :=
  ∀ j', A j' = Real.log (zv j') / (1 - α * β) + StokeyLucasPrescott.DeterministicDP.coefC α β +
    ((1 - α) / (1 - α * β) * Real.log Lstar + h Lstar) + β * finiteChain_E q A j'

/-- **Acemoglu, Example 17.2, MS pp. 662–663.** With `u(C, L) = ln C − γL`, `F = zK^αL^{1−α}`,
`δ = 1`, any Markov chain on positive `z` and `L* = (1 − α)/(γ(1 − αβ)) ≤ L̄`: the system for `A`
has a unique solution, `V(K, z) = A(z) + α/(1 − αβ) ln K` solves (17.22), and the **unique**
maximisers are `π^l(K, z) = (1 − α)/(γ(1 − αβ))` (labour supply constant) and
`π^k(K, z) = αβzK^α(π^l)^{1−α}`, as in Example 17.1. -/
theorem example_17_2 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {γ Lbar : ℝ} (hγ : 0 < γ)
    (hLbar : (1 - α) / (γ * (1 - α * β)) ≤ Lbar) :
    (∃! A, rbc_logSystem q zv α β (fun L => -(γ * L)) ((1 - α) / (γ * (1 - α * β))) A) ∧
      ∀ A, rbc_logSystem q zv α β (fun L => -(γ * L)) ((1 - α) / (γ * (1 - α * β))) A →
        rbc_logBellman q zv α β (fun L => -(γ * L)) Lbar
          (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K) ∧
        ∀ K, 0 < K → ∀ j' L K', 0 < L → L ≤ Lbar → 0 < K' → K' < zv j' * K ^ α * L ^ (1 - α) →
          (rbc_logRHS q zv α β (fun L => -(γ * L))
              (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K)
              K j' L K' = A j' + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K ↔
            L = (1 - α) / (γ * (1 - α * β)) ∧ K' = α * β * zv j' * K ^ α * L ^ (1 - α)) := by
  have hab : α * β < 1 := by nlinarith
  have ha : 0 < (1 - α) / (1 - α * β) := div_pos (by linarith) (by linarith)
  have hLs : (1 - α) / (γ * (1 - α * β)) = (1 - α) / (1 - α * β) / γ := by
    field_simp
  have hL0 : 0 < (1 - α) / (γ * (1 - α * β)) := by rw [hLs]; exact div_pos ha hγ
  refine ⟨brockMirman_linear_system hq hβ0.le hβ1 _, fun A hA => ?_⟩
  have hlab : ∀ L, 0 < L → L ≤ Lbar →
      (1 - α) / (1 - α * β) * Real.log L + -(γ * L) ≤
        (1 - α) / (1 - α * β) * Real.log ((1 - α) / (γ * (1 - α * β))) +
          -(γ * ((1 - α) / (γ * (1 - α * β)))) := fun L hL _ => by
    have := (rbc_labour ha hγ hL).1
    rw [hLs]; linarith
  obtain ⟨hb, hmax⟩ := rbc_logBellman_of hq hα0 hα1 hβ0 hβ1 hz hL0 hLbar hlab hA
  refine ⟨hb, fun K hK j' L K' hL0' hL1' hK0 hK1 => ?_⟩
  rw [hmax K hK j' L K' hL0' hL1' hK0 hK1]
  constructor
  · rintro ⟨hl, hk⟩
    have hL : L = (1 - α) / (γ * (1 - α * β)) := by
      rw [hLs]; exact (rbc_labour ha hγ hL0').2 (by rw [← hLs]; linarith)
    exact ⟨hL, by rw [hk]; ring⟩
  · rintro ⟨rfl, hk⟩
    exact ⟨rfl, by rw [hk]; ring⟩

/-- **Acemoglu, (17.23) for Example 17.2, MS p. 662: the Euler equation.** With constant hours `L`
and `π^k(K, z) = αβzK^αL^{1−α}`, consumption `C = (1 − αβ)zK^αL^{1−α}` satisfies
`1/C = βE[R(π^k, z′)/C′ | z]` with `R = αz′(π^k)^{α−1}L^{1−α}`, for any chain. -/
theorem example_17_2_euler {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (j' : Fin N) :
    1 / (zv j' * K ^ α * L ^ (1 - α) - α * β * zv j' * K ^ α * L ^ (1 - α)) =
      β * finiteChain_E q (fun j =>
        α * zv j * (α * β * zv j' * K ^ α * L ^ (1 - α)) ^ (α - 1) * L ^ (1 - α) /
          (zv j * (α * β * zv j' * K ^ α * L ^ (1 - α)) ^ α * L ^ (1 - α) -
            α * β * zv j * (α * β * zv j' * K ^ α * L ^ (1 - α)) ^ α * L ^ (1 - α))) j' := by
  have hab : α * β < 1 := by nlinarith
  have h1 : 1 - α * β ≠ 0 := by linarith
  have hKa := Real.rpow_pos_of_pos hK α
  have hLa := Real.rpow_pos_of_pos hL (1 - α)
  set p := α * β * zv j' * K ^ α * L ^ (1 - α) with hp
  have hp0 : 0 < p := by have := hz j'; have := mul_pos hα0 hβ0; positivity
  have hpa := Real.rpow_pos_of_pos hp0 α
  have hterm : ∀ j, α * zv j * p ^ (α - 1) * L ^ (1 - α) /
      (zv j * p ^ α * L ^ (1 - α) - α * β * zv j * p ^ α * L ^ (1 - α)) =
      α / ((1 - α * β) * p) := fun j => by
    have := hz j
    have e : zv j * p ^ α * L ^ (1 - α) - α * β * zv j * p ^ α * L ^ (1 - α) =
        (1 - α * β) * (zv j * p ^ α * L ^ (1 - α)) := by ring
    rw [e, Real.rpow_sub_one hp0.ne']
    field_simp
  simp only [hterm, finiteChain_E_const hq]
  have e : zv j' * K ^ α * L ^ (1 - α) - p = (1 - α * β) * (zv j' * K ^ α * L ^ (1 - α)) := by
    rw [hp]; ring
  rw [e, hp]
  have := hz j'
  field_simp

/-- **Acemoglu, Example 17.2, MS p. 662: `B = αβ`.** With constant hours `L > 0` and the guess
`π^k = BzK^αL^{1−α}` (`0 < B < 1`), the Euler equation at one `(K, z)` forces `B = αβ`. -/
theorem example_17_2_B {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    {zv : Fin N → ℝ} (hz : ∀ j, 0 < zv j) {B K L : ℝ} (hB0 : 0 < B) (hB1 : B < 1) (hK : 0 < K)
    (hL : 0 < L) {j' : Fin N}
    (h : 1 / (zv j' * K ^ α * L ^ (1 - α) - B * zv j' * K ^ α * L ^ (1 - α)) =
      β * finiteChain_E q (fun j =>
        α * zv j * (B * zv j' * K ^ α * L ^ (1 - α)) ^ (α - 1) * L ^ (1 - α) /
          (zv j * (B * zv j' * K ^ α * L ^ (1 - α)) ^ α * L ^ (1 - α) -
            B * zv j * (B * zv j' * K ^ α * L ^ (1 - α)) ^ α * L ^ (1 - α))) j') :
    B = α * β := by
  have h1 : 1 - B ≠ 0 := by linarith
  have hKa := Real.rpow_pos_of_pos hK α
  have hLa := Real.rpow_pos_of_pos hL (1 - α)
  set x := zv j' * K ^ α * L ^ (1 - α) with hx
  have hx0 : 0 < x := by have := hz j'; positivity
  have hp : B * zv j' * K ^ α * L ^ (1 - α) = B * x := by rw [hx]; ring
  rw [hp] at h
  have hp0 : 0 < B * x := mul_pos hB0 hx0
  have hpa := Real.rpow_pos_of_pos hp0 α
  have hterm : ∀ j, α * zv j * (B * x) ^ (α - 1) * L ^ (1 - α) /
      (zv j * (B * x) ^ α * L ^ (1 - α) - B * zv j * (B * x) ^ α * L ^ (1 - α)) =
      α / ((1 - B) * (B * x)) := fun j => by
    have := hz j
    have e : zv j * (B * x) ^ α * L ^ (1 - α) - B * zv j * (B * x) ^ α * L ^ (1 - α) =
        (1 - B) * (zv j * (B * x) ^ α * L ^ (1 - α)) := by ring
    rw [e, Real.rpow_sub_one hp0.ne']
    field_simp
  simp only [hterm, finiteChain_E_const hq] at h
  have e : x - B * x = (1 - B) * x := by ring
  rw [e] at h
  field_simp at h
  nlinarith [mul_pos (sub_pos.2 hB1) hx0]

/-- **Acemoglu, (17.23) for Example 17.2, MS p. 663: the intratemporal condition.** With
`C = (1 − B)zK^αL^{1−α}` and wage `w = (1 − α)zK^αL^{−α}`, `w·u_c = −u_l` reads
`(1 − α)zK^αL^{−α}/((1 − B)zK^αL^{1−α}) = γ`, which holds iff `L = (1 − α)/(γ(1 − B))`; with
`B = αβ`, `π^l = (1 − α)/(γ(1 − αβ))`. -/
theorem example_17_2_labour (hα1 : α < 1) {B γ z K L : ℝ} (hB1 : B < 1) (hγ : 0 < γ) (hz : 0 < z)
    (hK : 0 < K) (hL : 0 < L) :
    (1 - α) * z * K ^ α * L ^ (-α) / ((1 - B) * z * K ^ α * L ^ (1 - α)) = γ ↔
      L = (1 - α) / (γ * (1 - B)) := by
  have h1 : 1 - B ≠ 0 := by linarith
  have h2 : 1 - α ≠ 0 := by linarith
  have hKa := Real.rpow_pos_of_pos hK α
  have e1 : L ^ (1 - α) = L * L ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hL, Real.rpow_one]
  have hLa := Real.rpow_pos_of_pos hL (-α)
  rw [e1]
  have e2 : (1 - α) * z * K ^ α * L ^ (-α) / ((1 - B) * z * K ^ α * (L * L ^ (-α))) =
      (1 - α) / ((1 - B) * L) := by field_simp
  rw [e2]
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp

/-- A maximiser of `a ln L + h(L)` on `(0, L̄]` exists when `a > 0`, `L̄ > 0` and `h` is continuous
and nonincreasing on `[0, L̄]` (`a ln L → −∞` as `L → 0`). -/
theorem rbc_labour_exists {a Lbar : ℝ} {h : ℝ → ℝ} (ha : 0 < a) (hLbar : 0 < Lbar)
    (hc : ContinuousOn h (Icc 0 Lbar)) (hanti : AntitoneOn h (Icc 0 Lbar)) :
    ∃ Lstar, 0 < Lstar ∧ Lstar ≤ Lbar ∧
      ∀ L, 0 < L → L ≤ Lbar → a * Real.log L + h L ≤ a * Real.log Lstar + h Lstar := by
  set M := a * Real.log Lbar + h Lbar
  set ε := min Lbar (Real.exp ((M - h 0) / a)) / 2
  have hε0 : 0 < ε := by positivity
  have hεL : ε < Lbar := by
    have := min_le_left Lbar (Real.exp ((M - h 0) / a)); simp only [ε]; linarith
  have hεe : ε < Real.exp ((M - h 0) / a) := by
    have := min_le_right Lbar (Real.exp ((M - h 0) / a))
    have := Real.exp_pos ((M - h 0) / a)
    simp only [ε]; linarith
  have hcont : ContinuousOn (fun L => a * Real.log L + h L) (Icc ε Lbar) :=
    (continuousOn_const.mul (Real.continuousOn_log.mono fun L hL => by
      exact ne_of_gt (hε0.trans_le hL.1))).add
      (hc.mono fun L hL => ⟨hε0.le.trans hL.1, hL.2⟩)
  obtain ⟨Lstar, hLs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨Lbar, hεL.le, le_rfl⟩ hcont
  refine ⟨Lstar, hε0.trans_le hLs.1, hLs.2, fun L hL0 hL1 => ?_⟩
  have hbar : M ≤ a * Real.log Lstar + h Lstar := hmax ⟨hεL.le, le_rfl⟩
  rcases le_or_gt ε L with hεL' | hLε
  · exact hmax ⟨hεL', hL1⟩
  · have hlog : Real.log L < (M - h 0) / a := by
      rw [← Real.log_exp ((M - h 0) / a)]
      exact Real.log_lt_log hL0 (hLε.trans hεe)
    have hh : h L ≤ h 0 := hanti ⟨le_rfl, hLbar.le⟩ ⟨hL0.le, hL1⟩ hL0.le
    have : a * Real.log L < M - h 0 := by
      have := mul_lt_mul_of_pos_left hlog ha
      rwa [mul_div_cancel₀ _ ha.ne'] at this
    linarith

/-- The maximiser of `a ln L + h(L)` on `(0, L̄]` is unique when `h` is concave there. -/
theorem rbc_labour_unique {a Lbar : ℝ} {h : ℝ → ℝ} (ha : 0 < a)
    (hconc : ConcaveOn ℝ (Icc 0 Lbar) h) {Lstar L : ℝ} (hLs0 : 0 < Lstar) (hLs1 : Lstar ≤ Lbar)
    (hmax : ∀ L, 0 < L → L ≤ Lbar → a * Real.log L + h L ≤ a * Real.log Lstar + h Lstar)
    (hL0 : 0 < L) (hL1 : L ≤ Lbar) (heq : a * Real.log L + h L = a * Real.log Lstar + h Lstar) :
    L = Lstar := by
  by_contra hne
  have hM0 : 0 < (L + Lstar) / 2 := by positivity
  have hM1 : (L + Lstar) / 2 ≤ Lbar := by linarith
  have hlog := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 hL0) (mem_Ioi.2 hLs0) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hh := hconc.2 ⟨hL0.le, hL1⟩ ⟨hLs0.le, hLs1⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlog hh
  have hm : (1 / 2 : ℝ) * L + 1 / 2 * Lstar = (L + Lstar) / 2 := by ring
  rw [hm] at hlog hh
  have := hmax _ hM0 hM1
  nlinarith [mul_lt_mul_of_pos_left hlog ha]

/-- **Acemoglu, Exercise 17.19, MS p. 694.** With `u(C, L) = ln C + h(L)`, `h` continuous,
nonincreasing and concave on `[0, L̄]` (`L̄ > 0`), Cobb–Douglas and `δ = 1`: there is a unique
`L* ∈ (0, L̄]` maximising `(1 − α)/(1 − αβ) ln L + h(L)`; with `A` solving the linear system,
`V = A(z) + α/(1 − αβ) ln K` solves (17.22), and `(L, K′)` is optimal at `(K, z)` iff `L = L*`
and `K′ = αβzK^α(L*)^{1−α}`: labour supply is the same at every capital stock and shock. -/
theorem exercise_17_19 {q : Fin N → Fin N → ℝ} (hq : finiteChain_IsTransition q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {zv : Fin N → ℝ}
    (hz : ∀ j, 0 < zv j) {h : ℝ → ℝ} {Lbar : ℝ} (hLbar : 0 < Lbar)
    (hc : ContinuousOn h (Icc 0 Lbar)) (hanti : AntitoneOn h (Icc 0 Lbar))
    (hconc : ConcaveOn ℝ (Icc 0 Lbar) h) :
    ∃ Lstar, 0 < Lstar ∧ Lstar ≤ Lbar ∧ (∃! A, rbc_logSystem q zv α β h Lstar A) ∧
      ∀ A, rbc_logSystem q zv α β h Lstar A →
        rbc_logBellman q zv α β h Lbar
          (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K) ∧
        ∀ K, 0 < K → ∀ j' L K', 0 < L → L ≤ Lbar → 0 < K' → K' < zv j' * K ^ α * L ^ (1 - α) →
          (rbc_logRHS q zv α β h
              (fun K j => A j + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K)
              K j' L K' = A j' + StokeyLucasPrescott.DeterministicDP.coefB α β * Real.log K ↔
            L = Lstar ∧ K' = α * β * zv j' * K ^ α * Lstar ^ (1 - α)) := by
  have hab : α * β < 1 := by nlinarith
  have ha : 0 < (1 - α) / (1 - α * β) := div_pos (by linarith) (by linarith)
  obtain ⟨Lstar, hL0, hL1, hmax⟩ := rbc_labour_exists ha hLbar hc hanti
  refine ⟨Lstar, hL0, hL1, brockMirman_linear_system hq hβ0.le hβ1 _, fun A hA => ?_⟩
  obtain ⟨hb, hm⟩ := rbc_logBellman_of hq hα0 hα1 hβ0 hβ1 hz hL0 hL1 hmax hA
  refine ⟨hb, fun K hK j' L K' hL0' hL1' hK0 hK1 => ?_⟩
  rw [hm K hK j' L K' hL0' hL1' hK0 hK1]
  constructor
  · rintro ⟨hl, hk⟩
    have hL := rbc_labour_unique ha hconc hL0 hL1 hmax hL0' hL1' hl
    subst hL
    exact ⟨rfl, by rw [hk]; ring⟩
  · rintro ⟨rfl, hk⟩
    exact ⟨rfl, by rw [hk]; ring⟩

end RBCLog

section GeneralFOC

variable {N : ℕ}

/-- **Acemoglu, (17.23), MS p. 661: the intratemporal condition.** If hours `L₀ ∈ (L₀ − ε,
L₀ + ε)` maximise `L ↦ u(C(L), L)` locally, where `C(L) = F(K, L, z) + (1 − δ)K − K′` has
derivative `w = F_L` at `L₀` and `u` has partial derivatives `u_c`, `u_l` at `(C(L₀), L₀)`, then
`w·u_c = −u_l`. -/
theorem equation_17_23_labour {u : ℝ × ℝ → ℝ} {C : ℝ → ℝ} {L₀ w uc ul : ℝ}
    (hu : HasFDerivAt u (uc • ContinuousLinearMap.fst ℝ ℝ ℝ + ul • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (C L₀, L₀))
    (hC : HasDerivAt C w L₀) (hmax : IsLocalMax (fun L => u (C L, L)) L₀) :
    w * uc = -ul := by
  have hd := HasFDerivAt.comp_hasDerivAt (f := fun L => (C L, L)) L₀ hu
    (HasDerivAt.prodMk hC (hasDerivAt_id' L₀))
  have h0 := hmax.hasDerivAt_eq_zero hd
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one] at h0
  linarith

/-- **Acemoglu, (17.23), MS p. 661: the Euler equation.** With consumption and labour policies
`π^c, π^l`, the first-order condition `u_c(π^c, π^l)(K, z) = βE[V_K(π^k(K, z), z′) | z]` and the
envelope condition `V_K(K, z) = u_c(π^c, π^l)(K, z)·R(K, z)`, `R = F_K + 1 − δ`, give
`u_c(K, z) = βE[R(π^k(K, z), z′)u_c(π^k(K, z), z′) | z]`. Here `uc K z` stands for
`u_c(π^c(K, z), π^l(K, z))`. -/
theorem equation_17_23_euler {β : ℝ} {q : Fin N → Fin N → ℝ} {polk uc VK R : ℝ → Fin N → ℝ}
    (hfoc : ∀ K z, uc K z = β * finiteChain_E q (fun j => VK (polk K z) j) z)
    (henv : ∀ K z, VK K z = uc K z * R K z) (K : ℝ) (z : Fin N) :
    uc K z = β * finiteChain_E q (fun j => R (polk K z) j * uc (polk K z) j) z := by
  rw [hfoc]
  congr 2
  funext j
  rw [henv, mul_comm]

end GeneralFOC

section Detrending

/-- **Acemoglu, Exercise 17.18, MS p. 693: the detrended resource constraint.** With `F`
homogeneous of degree one, labour-augmenting productivity `zA`, `A′ = (1 + g)A > 0`, and
detrended `k̂ = K/A`, `ĉ = C/A`: `K′ ≤ F(K, zAL) + (1 − δ)K − C` iff
`(1 + g)k̂′ ≤ F(k̂, zL) + (1 − δ)k̂ − ĉ`. -/
theorem exercise_17_18_resources {F : ℝ → ℝ → ℝ}
    (hF : ∀ c K X, 0 < c → F (c * K) (c * X) = c * F K X) {A g δ z L kh kh' ch : ℝ}
    (hA : 0 < A) :
    (1 + g) * A * kh' ≤ F (A * kh) (z * A * L) + (1 - δ) * (A * kh) - A * ch ↔
      (1 + g) * kh' ≤ F kh (z * L) + (1 - δ) * kh - ch := by
  rw [show z * A * L = A * (z * L) by ring, hF A kh (z * L) hA]
  constructor
  · intro h
    have : A * ((1 + g) * kh') ≤ A * (F kh (z * L) + (1 - δ) * kh - ch) := by linarith
    exact le_of_mul_le_mul_left this hA
  · intro h
    have := mul_le_mul_of_nonneg_left h hA.le
    linarith

/-- **Acemoglu, Exercise 17.18, MS pp. 693–694: the detrended objective.** If `U(cC, L) =
c^{1−σ}U(C, L)` for `c > 0`, `C ≥ 0` (the balanced-growth class), then along `A(t) = (1 + g)ᵗA₀`
with detrended consumption `ĉ(t) ≥ 0`, `∑_{t<T} βᵗU(A(t)ĉ(t), L(t)) =
A₀^{1−σ} ∑_{t<T} (β(1 + g)^{1−σ})ᵗ U(ĉ(t), L(t))`: the detrended problem is stationary with
discount factor `β(1 + g)^{1−σ}` (which must be `< 1`). -/
theorem exercise_17_18_utility {U : ℝ → ℝ → ℝ} {σ : ℝ}
    (hU : ∀ c C L, 0 < c → 0 ≤ C → U (c * C) L = c ^ (1 - σ) * U C L) {A₀ g β : ℝ}
    (hA₀ : 0 < A₀) (hg : 0 < 1 + g) (ch Ls : ℕ → ℝ) (hch : ∀ t, 0 ≤ ch t) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * U ((1 + g) ^ t * A₀ * ch t) (Ls t) =
      A₀ ^ (1 - σ) * ∑ t ∈ Finset.range T, (β * (1 + g) ^ (1 - σ)) ^ t * U (ch t) (Ls t) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc : 0 < (1 + g) ^ t * A₀ := by positivity
  have e : ((1 + g) ^ t) ^ (1 - σ) = ((1 + g) ^ (1 - σ)) ^ t :=
    calc ((1 + g) ^ t) ^ (1 - σ) = ((1 + g) ^ (t : ℝ)) ^ (1 - σ) := by rw [Real.rpow_natCast]
      _ = (1 + g) ^ ((t : ℝ) * (1 - σ)) := by rw [Real.rpow_mul hg.le]
      _ = (1 + g) ^ ((1 - σ) * (t : ℝ)) := by rw [mul_comm]
      _ = ((1 + g) ^ (1 - σ)) ^ (t : ℝ) := by rw [Real.rpow_mul hg.le]
      _ = ((1 + g) ^ (1 - σ)) ^ t := by rw [Real.rpow_natCast]
  rw [hU _ _ _ hc (hch t), Real.mul_rpow (by positivity) hA₀.le, e, mul_pow]
  ring

/-- The King–Plosser–Rebelo utilities `U(C, L) = C^{1−σ}v(L)/(1 − σ)` satisfy the homogeneity
hypothesis of `exercise_17_18_utility`. -/
theorem exercise_17_18_kpr {σ : ℝ} (v : ℝ → ℝ) :
    ∀ c C L : ℝ, 0 < c → 0 ≤ C → (c * C) ^ (1 - σ) * v L / (1 - σ) =
      c ^ (1 - σ) * (C ^ (1 - σ) * v L / (1 - σ)) := fun c C L hc hC => by
  rw [Real.mul_rpow hc.le hC]
  ring

/-- **Acemoglu, Exercise 17.18: the logarithmic case.** With `U(C, L) = ln C + h(L)` and `ĉ > 0`,
`∑_{t<T} βᵗU(A(t)ĉ(t), L(t)) = ∑_{t<T} βᵗ ln A(t) + ∑_{t<T} βᵗU(ĉ(t), L(t))`: detrending adds a
constant, so the detrended problem has discount factor `β`. -/
theorem exercise_17_18_log {h : ℝ → ℝ} {β : ℝ} (A ch Ls : ℕ → ℝ) (hA : ∀ t, 0 < A t)
    (hch : ∀ t, 0 < ch t) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * (Real.log (A t * ch t) + h (Ls t)) =
      ∑ t ∈ Finset.range T, β ^ t * Real.log (A t) +
        ∑ t ∈ Finset.range T, β ^ t * (Real.log (ch t) + h (Ls t)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Real.log_mul (hA t).ne' (hch t).ne']
  ring

end Detrending

end Acemoglu.StochasticGrowth
