/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluHumanCapital.PhysicalHuman

/-!
# Exercises 10.12–10.14 (Acemoglu §10.4)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 10.12–10.14, MS pp. 415–416.
(Exercise 10.15 is `equation_10_25` in `AcemogluHumanCapital.PhysicalHuman`.)

* **Exercise 10.12** (competitive equilibrium):
  * firm side: with prices `R_k = f_k`, `R_h = f_h`, `w = f − k f_k − h f_h` at the planner's
    allocation, per-worker profit `f(k', h') − R_k k' − R_h h' − w` is at most `0` for every
    `(k', h')` and `0` at the allocation (`physHumanEx_firm`);
  * no-arbitrage `R_k − δ_k = R_h − δ_h` with the firm conditions gives (10.24)
    (`physHumanEx_noArbitrage`), and the household budget `ȧ = r a + w − c` with `a = k + h`
    is then the resource constraint (`physHumanEx_budget_eq_resource`);
  * decentralisation (`exercise_10_12`): the planner's path of Proposition 10.1 with these
    prices and `r = f_k − δ_k` is household-optimal (Chapter 8's `household_sufficiency`) and
    satisfies the firm and no-arbitrage conditions, so the competitive equilibrium coincides
    with the optimum.
* **Exercise 10.13** (labour-augmenting progress `A = e^{gt}`): detrended laws of motion
  (`physHumanEx_detrend`), detrended CRRA Euler equation (`physHumanEx_detrend_euler`), the
  steady-state conditions `f_k = ρ + δ_k + θg`, `f_h = ρ + δ_h + θg` (`exercise_10_13_steady`)
  and growth of every aggregate stock at rate `g` on a balanced growth path
  (`exercise_10_13_bgp`; this answers part (4): human capital grows at rate `g`).
* **Exercise 10.14** (irreversible investment), the parts that need no maximum principle:
  with `i_k, i_h ≥ 0` the stocks fall at most at the depreciation rates
  (`exercise_10_14_lower_bound`), so an initial imbalance cannot be removed at once
  (`exercise_10_14_persistence`); and maximising the Hamiltonian over `i_k, i_h ≥ 0` with given
  total investment puts everything in the stock with the higher shadow price
  (`exercise_10_14_corner`).
-/

namespace Acemoglu.HumanCapital

open MeasureTheory Set Filter Topology RamseyCassKoopmans

section PhysicalHumanExercises

/-- Exercise 10.12 (firm side): with `R_k = f_k(p)`, `R_h = f_h(p)` and
`w = f(p) − k f_k(p) − h f_h(p)` at an interior point `p = (k, h)` of a concave `f`, profit
`f(k', h') − R_k k' − R_h h' − w` is nonpositive on the quadrant and zero at `p`. -/
theorem physHumanEx_firm {f fk fh : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ConcaveOn ℝ (Ici 0 ×ˢ Ici 0) f) (hp1 : 0 < p.1) (hp2 : 0 < p.2)
    (hd : HasFDerivAt f (fk p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fh p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) :
    (∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 → f q - fk p * q.1 - fh p * q.2 -
      (f p - p.1 * fk p - p.2 * fh p) ≤ 0) ∧
      f p - fk p * p.1 - fh p * p.2 - (f p - p.1 * fk p - p.2 * fh p) = 0 := by
  refine ⟨fun q hq1 hq2 => ?_, by ring⟩
  have := physHuman_tangent hf (p := p) (q := q) ⟨mem_Ici.mpr hp1.le, mem_Ici.mpr hp2.le⟩
    ⟨mem_Ici.mpr hq1, mem_Ici.mpr hq2⟩ hd
  simp only [physHuman_clm_apply, Prod.fst_sub, Prod.snd_sub] at this
  linarith

/-- Exercise 10.12: if households hold both assets, their net returns are equal,
`R_k − δ_k = R_h − δ_h`; with the firm conditions `R_k = f_k`, `R_h = f_h` this is (10.24). -/
theorem physHumanEx_noArbitrage {Rk Rh fk fh δk δh : ℝ} (hk : Rk = fk) (hh : Rh = fh)
    (harb : Rk - δk = Rh - δh) : fk - fh = δk - δh := by
  subst hk hh
  linarith

/-- Exercise 10.12: with `a = k + h`, `r = f_k − δ_k`, `w = f − k f_k − h f_h` and (10.24), the
household budget `r a + w − c` equals the resource constraint `f − δ_k k − δ_h h − c`. -/
theorem physHumanEx_budget_eq_resource {fv fk fh k h c δk δh : ℝ}
    (hbal : fk - fh = δk - δh) :
    (fk - δk) * (k + h) + (fv - k * fk - h * fh) - c = fv - δk * k - δh * h - c := by
  have : fh = fk - (δk - δh) := by linarith
  rw [this]
  ring

/-- Acemoglu, Exercise 10.12, MS p. 415 (decentralisation). Under the hypotheses of
Proposition 10.1 (without `ξ'`), from `k(0) > 0`, `h(0) ≥ 0` there is a path `W = k + h`,
`k = κ(W)`, `h = ξ(k)`, `c`, solving the planner's first-order system (and so optimal by
`proposition_10_1`), such that with the prices `R_k = f_k`, `R_h = f_h`,
`w = f − k f_k − h f_h` and the household interest rate `r = f_k − δ_k` (extended to `t < 0` by
its value at `0`): `(W, c)` is optimal for the household of Chapter 8 (Definition 8.2 with
`n = 0`, assets `a = W`) and satisfies the strict no-Ponzi condition; firms maximise profit at
each date; and the two assets earn the same net return (no arbitrage). -/
theorem exercise_10_12 {f fk fh : ℝ × ℝ → ℝ} {ξ κ u : ℝ → ℝ} {δk δh ρ m k0 h0 : ℝ}
    (H : PhysHumanPrimitives f fk fh ξ κ δk δh)
    (P : CassPrimitives (physHuman_reduced f ξ κ δk δh m) u ρ m)
    (hu : Tendsto (deriv u) atTop (𝓝 0)) (hk0 : 0 < k0) (hh0 : 0 ≤ h0) :
    ∃ W c μ : ℝ → ℝ, W 0 = k0 + h0 ∧
      AKMM.ContinuousTime.ramseyPhaseSolution (physHuman_reduced f ξ κ δk δh m) u ρ m W c μ ∧
      (∀ t, 0 ≤ t → 0 < W t) ∧
      Acemoglu.NeoclassicalGrowth.HouseholdOptimal ρ 0 u
        (fun t => fk (κ (W (max t 0)), ξ (κ (W (max t 0)))) - δk)
        (fun t => f (κ (W t), ξ (κ (W t))) - κ (W t) * fk (κ (W t), ξ (κ (W t))) -
          ξ (κ (W t)) * fh (κ (W t), ξ (κ (W t)))) (k0 + h0) W c ∧
      (∀ t, 0 ≤ t → ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 →
        f q - fk (κ (W t), ξ (κ (W t))) * q.1 - fh (κ (W t), ξ (κ (W t))) * q.2 -
          (f (κ (W t), ξ (κ (W t))) - κ (W t) * fk (κ (W t), ξ (κ (W t))) -
            ξ (κ (W t)) * fh (κ (W t), ξ (κ (W t)))) ≤ 0) ∧
      ∀ t, 0 ≤ t → fk (κ (W t), ξ (κ (W t))) - δk = fh (κ (W t), ξ (κ (W t))) - δh := by
  set ft := physHuman_reduced f ξ κ δk δh m with hft
  have hW0 : 0 < k0 + h0 := by linarith
  obtain ⟨W, c, μ, h0W, hsol, hWpos, htvc, -, -, -, -, -, -, -⟩ :=
    Acemoglu.NeoclassicalGrowth.saddle_exists P hu hW0
  obtain ⟨hcpos, hccont, hWd, hμdef, hμd⟩ := hsol
  have henv : ∀ t, 0 ≤ t → deriv ft (W t) = fk (κ (W t), ξ (κ (W t))) - δk + m :=
    fun t ht => physHuman_reduced_deriv H (hWpos t ht) (P.f_diff _ (hWpos t ht))
  have hWc : ContinuousOn W (Ici 0) := fun t ht => (hWd t ht).continuousAt.continuousWithinAt
  set r : ℝ → ℝ := fun t => fk (κ (W (max t 0)), ξ (κ (W (max t 0)))) - δk with hr
  have hr' : r = fun t => deriv ft (W (max t 0)) - m := by
    funext t
    simp only [hr, henv _ (le_max_right t 0)]
    ring
  have hrc : Continuous r := by
    rw [hr']
    have hm : Continuous fun t : ℝ => W (max t 0) :=
      hWc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
    exact (P.f_prime_cont.comp_continuous hm fun t => hWpos _ (le_max_right t 0)).sub
      continuous_const
  have hkW : ∀ t, 0 ≤ t → 0 < κ (W t) ∧ κ (W t) + ξ (κ (W t)) = W t :=
    fun t ht => ⟨H.kappa_pos _ (hWpos t ht), H.kappa_inv _ (hWpos t ht)⟩
  have hbal : ∀ t, 0 ≤ t → fk (κ (W t), ξ (κ (W t))) - fh (κ (W t), ξ (κ (W t))) = δk - δh :=
    fun t ht => H.balance _ (hkW t ht).1
  -- the household's current-value costate `q = u'(c) = e^{ρt} μ`
  set q : ℝ → ℝ := fun t => Real.exp (ρ * t) * μ t with hq
  have hqd : ∀ t, 0 ≤ t → HasDerivAt q (-(r t - ρ) * q t) t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (ρ * s)) (Real.exp (ρ * t) * ρ) t := by
      simpa using ((hasDerivAt_id t).const_mul ρ).exp
    refine (hE.mul (hμd t ht)).congr_deriv ?_
    simp only [hq, hr, max_eq_left ht]
    rw [henv t ht]
    ring
  have hq813 : ∀ t, 0 ≤ t → q t = deriv u (c t) := by
    intro t ht
    simp only [hq, hμdef t ht, ← mul_assoc, ← Real.exp_add]
    simp
  have hqtvc : Tendsto (fun t => Real.exp (-(ρ - 0) * t) * q t * W t) atTop (𝓝 0) := by
    refine htvc.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hq813 t ht]
    ring_nf
  have hbud : ∀ t, 0 ≤ t → HasDerivAt W ((r t - 0) * W t +
      (f (κ (W t), ξ (κ (W t))) - κ (W t) * fk (κ (W t), ξ (κ (W t))) -
        ξ (κ (W t)) * fh (κ (W t), ξ (κ (W t)))) - c t) t := by
    intro t ht
    refine (hWd t ht).congr_deriv ?_
    have hWt : W t = κ (W t) + ξ (κ (W t)) := (hkW t ht).2.symm
    have e : ft (W t) = f (κ (W t), ξ (κ (W t))) - δh * ξ (κ (W t)) - δk * κ (W t) +
      m * W t := rfl
    simp only [hr, max_eq_left ht, sub_zero]
    rw [e]
    linear_combination (δk - fk (κ (W t), ξ (κ (W t)))) * hWt - ξ (κ (W t)) * hbal t ht
  have hhh := Acemoglu.NeoclassicalGrowth.household_sufficiency (n := 0) hrc P.U_conc.concaveOn
    (fun y hy => (P.U_diff y hy).hasDerivAt) P.U_prime_pos h0W hcpos hccont hbud hq813 hqd hqtvc
  refine ⟨W, c, μ, h0W, ⟨hcpos, hccont, hWd, hμdef, hμd⟩, hWpos, hhh.2, fun t ht => ?_,
    fun t ht => by linarith [hbal t ht]⟩
  have hξ := H.xi_pos _ (hkW t ht).1
  exact (physHumanEx_firm H.conc (hkW t ht).1 hξ (H.grad _ (hkW t ht).1 hξ)).1

/-- Exercise 10.13: detrending. If `K̇ = I − δK` and `A(t) = e^{gt}`, then `k̂ = K/A` satisfies
`k̂̇ = I/A − (δ + g) k̂`. -/
theorem physHumanEx_detrend {K I : ℝ → ℝ} {δ g t : ℝ} (hK : HasDerivAt K (I t - δ * K t) t) :
    HasDerivAt (fun s => K s / Real.exp (g * s))
      (I t / Real.exp (g * t) - (δ + g) * (K t / Real.exp (g * t))) t := by
  have hE : HasDerivAt (fun s => Real.exp (g * s)) (Real.exp (g * t) * g) t := by
    simpa using ((hasDerivAt_id t).const_mul g).exp
  refine (hK.div hE (Real.exp_pos _).ne').congr_deriv ?_
  have := Real.exp_pos (g * t)
  field_simp
  ring

/-- Exercise 10.13: with CRRA utility (`ε_u = θ`) the Euler equation `ċ = c(r − ρ)/θ` becomes, for
`ĉ = c e^{−gt}`, `ĉ̇ = ĉ (r − ρ − θg)/θ`. -/
theorem physHumanEx_detrend_euler {c : ℝ → ℝ} {r ρ θ g t : ℝ} (hθ : θ ≠ 0)
    (hc : HasDerivAt c (c t * ((r - ρ) / θ)) t) :
    HasDerivAt (fun s => c s * Real.exp (-g * s))
      (c t * Real.exp (-g * t) * ((r - ρ - θ * g) / θ)) t := by
  have hE : HasDerivAt (fun s => Real.exp (-g * s)) (Real.exp (-g * t) * (-g)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-g)).exp
  refine (hc.mul hE).congr_deriv ?_
  field_simp
  ring

/-- Acemoglu, Exercise 10.13 (3), MS p. 415: at a steady state of the detrended economy
(`ĉ̇ = 0` with `ĉ > 0`, so `r = f_k − δ_k = ρ + θg`) with (10.24),
`f_k = ρ + δ_k + θg` and `f_h = ρ + δ_h + θg`. -/
theorem exercise_10_13_steady {fk fh ρ δk δh θ g ch : ℝ} (hθ : θ ≠ 0) (hch : 0 < ch)
    (hss : ch * ((fk - δk - ρ - θ * g) / θ) = 0) (hbal : fk - fh = δk - δh) :
    fk = ρ + δk + θ * g ∧ fh = ρ + δh + θ * g := by
  rcases mul_eq_zero.mp hss with h | h
  · exact absurd h hch.ne'
  · rw [div_eq_zero_iff] at h
    rcases h with h | h
    · constructor <;> linarith
    · exact absurd h hθ

/-- Acemoglu, Exercise 10.13 (2) and (4), MS pp. 415–416: on a balanced growth path the
detrended stocks are constant, `K = k̂ L e^{gt}`, `H = ĥ L e^{gt}`, `C = ĉ L e^{gt}`, so every
aggregate (human capital included) grows at the rate `g` of technology: faster technological
progress means faster accumulation of human capital. -/
theorem exercise_10_13_bgp (xhat L g t : ℝ) :
    HasDerivAt (fun s => xhat * L * Real.exp (g * s)) (g * (xhat * L * Real.exp (g * t))) t := by
  have hE : HasDerivAt (fun s => Real.exp (g * s)) (Real.exp (g * t) * g) t := by
    simpa using ((hasDerivAt_id t).const_mul g).exp
  refine (hE.const_mul (xhat * L)).congr_deriv ?_
  ring

/-- Acemoglu, Exercise 10.14, MS p. 416 (irreversibility): if `k̇ = i_k − δ_k k` with `i_k ≥ 0`
on `[0, ∞)`, then `k(t) ≥ k(0) e^{−δ_k t}`: a stock can fall at most at its depreciation rate.
(The same applies to `h`.) -/
theorem exercise_10_14_lower_bound {k ik : ℝ → ℝ} {δ : ℝ}
    (hk : ∀ t, 0 ≤ t → HasDerivAt k (ik t - δ * k t) t) (hik : ∀ t, 0 ≤ t → 0 ≤ ik t) {t : ℝ}
    (ht : 0 ≤ t) : k 0 * Real.exp (-δ * t) ≤ k t := by
  set F : ℝ → ℝ := fun s => k s * Real.exp (δ * s) with hF
  have hFd : ∀ s, 0 ≤ s → HasDerivAt F (ik s * Real.exp (δ * s)) s := by
    intro s hs
    have hE : HasDerivAt (fun s => Real.exp (δ * s)) (Real.exp (δ * s) * δ) s := by
      simpa using ((hasDerivAt_id s).const_mul δ).exp
    refine ((hk s hs).mul hE).congr_deriv ?_
    ring
  have hmono : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hFd s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ici] at hs
      exact (hFd s (le_of_lt hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [(hFd s (le_of_lt hs)).deriv]
      exact mul_nonneg (hik s (le_of_lt hs)) (Real.exp_pos _).le
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [hF, mul_zero, Real.exp_zero, mul_one] at h
  have he : Real.exp (-δ * t) * Real.exp (δ * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-δ * t)
  calc k 0 * Real.exp (-δ * t) ≤ k t * Real.exp (δ * t) * Real.exp (-δ * t) :=
        mul_le_mul_of_nonneg_right h hpos.le
    _ = k t := by rw [mul_assoc, mul_comm (Real.exp (δ * t)), he, mul_one]

/-- Exercise 10.14: with irreversible investment an initial imbalance cannot be corrected at
once. If the balance function `G = f_k − f_h − (δ_k − δ_h)` is continuous and nonzero at
`(k(0), h(0))`, and the stocks are continuous, then the economy is out of balance on a whole
interval `[0, ε)`. (Without the constraint, Proposition 10.1's path restores balance at `0⁺` by
jumps.) -/
theorem exercise_10_14_persistence {G : ℝ × ℝ → ℝ} {k h : ℝ → ℝ}
    (hG : ContinuousAt G (k 0, h 0)) (hk : ContinuousAt k 0) (hh : ContinuousAt h 0)
    (hne : G (k 0, h 0) ≠ 0) : ∃ ε > 0, ∀ t ∈ Ico 0 ε, G (k t, h t) ≠ 0 := by
  have hc : ContinuousAt (fun t => G (k t, h t)) 0 :=
    ContinuousAt.comp (f := fun t => (k t, h t)) hG (hk.prodMk hh)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_ne hne)
  refine ⟨ε, hε, fun t ht => hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2

/-- Exercise 10.14: the Hamiltonian (10.23) depends on the split of a given total investment
`I = i_k + i_h ≥ 0` only through `μ_k i_k + μ_h i_h`; with `μ_k < μ_h` it is maximised over
`i_k, i_h ≥ 0` exactly at `i_k = 0`: invest only in the stock with the higher shadow price. -/
theorem exercise_10_14_corner {μk μh I ik ih : ℝ} (hμ : μk < μh) (hik : 0 ≤ ik)
    (hI : ik + ih = I) : μk * ik + μh * ih ≤ μk * 0 + μh * I ∧
      (μk * ik + μh * ih = μk * 0 + μh * I → ik = 0) := by
  subst hI
  refine ⟨by nlinarith, fun h => ?_⟩
  nlinarith

end PhysicalHumanExercises

end Acemoglu.HumanCapital
