/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluEndogenousGrowth.AKUniqueness

/-! # The AK model revisited (Acemoglu, §11.1)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.1 (MS pp. 418–423). The
household of Chapter 8 (CRRA utility (11.1), budget (11.2), no-Ponzi-game condition (11.3)) and
the technology `Y = AK`, so `f(k) = Ak` (11.6). The growth rate is `g* = (A − δ − ρ)/θ`
(`AKMM.Growth.akG A δ ρ θ`).

* Firms: `R = A`, `r = A − δ`, `w = f(k) − kf'(k) = 0` (`equation_11_6_11_7`).
* Euler equation (11.4) from the Hamiltonian conditions (`equation_11_4`) and (11.9)
  (`equation_11_9`); the budget (11.8) and the TVC (11.10) with `r = A − δ`, `w = 0`
  (`equation_11_8_11_10`); (11.11) `c(t) = c(0)e^{g*t}` (`equation_11_11`).
* (11.12) `A > ρ + δ > (1 − θ)(A − δ) + θn + δ` iff `g* > 0` and
  `(A − δ)(θ − 1)/θ + ρ/θ − n = A − δ − n − g* > 0` (`equation_11_12`).
* (11.13)–(11.14): every solution of `k̇ = (A − δ − n)k − c(0)e^{g*t}` is
  `κe^{(A−δ−n)t} + c(0)e^{g*t}/(A − δ − n − g*)` (`equation_11_14`, from AKMM
  `ak_footnote_24_general`; `exercise_11_1`). The TVC forces `κ = 0`, giving (11.15) and (11.16)
  (`equation_11_15_11_16`).
* (11.17) the saving rate `(K̇ + δK)/Y = (A − ρ + θn + (θ − 1)δ)/(θA)` (`equation_11_17`).
* The household's closed-form plan at a constant interest rate (`ak_household_optimal`, from
  AKMM `ak_decentralized`).
* **Proposition 11.1**: existence, **uniqueness among all equilibria** (via
  `ak_household_unique`, no necessity theorem needed), common growth rate `g* > 0` and saving
  rate (11.17) (`proposition_11_1`).
* Growth falls with `ρ` and rises with `A` (`ak_growth_comparative_statics`).
* **Proposition 11.2**: the equilibrium is Pareto optimal (solves the optimal growth problem),
  and so is every equilibrium (`proposition_11_2`, from AKMM `ak_optimal`; `exercise_11_2`).
* Taxes (11.18)–(11.20): growth `((1 − τ)(A − δ) − ρ)/θ` (`equation_11_18_11_19`), the saving
  rate (11.20) and `∂s/∂τ = −(A − δ)/(θA)` (`equation_11_20`), `Y(τ′, t)/Y(τ, t) → 0` for
  `τ′ > τ` when `A > δ` (`equation_11_20_income_ratio`); without `A > δ` the ratio need not
  vanish (`equation_11_20_income_ratio_needs_A_gt_delta`); `exercise_11_5`.
* Exercise 11.7: `g = 0.02` vs `0.0133…` and income ratio `e^{2/3} ∈ (1.94, 1.95)` after a
  century (`exercise_11_7`).
* Exercise 11.11 (§11.1 part): the equilibrium growth rate does not depend on `n`
  (`exercise_11_11_ak`).
-/

namespace Acemoglu.EndogenousGrowth

open MeasureTheory Filter Topology Set Acemoglu.NeoclassicalGrowth AKMM.Growth

section AKFirms

/-- Acemoglu, (11.6)–(11.7), MS p. 419: with `f(k) = Ak` the marginal product of capital is
`A` at every `k` (so `R = A`, `lim_{k→∞} f′(k) = A > 0`), the net return is `r = A − δ`, and the
wage `f(k) − kf′(k)` is zero. -/
theorem equation_11_6_11_7 (A k : ℝ) :
    HasDerivAt (fun x => A * x) A k ∧ A * k - k * A = 0 := by
  refine ⟨?_, by ring⟩
  simpa using (hasDerivAt_id' k).const_mul A

end AKFirms

section AKHousehold

/-- Acemoglu, (11.4), MS p. 419: **the Euler equation**. If the current-value costate equals
marginal utility `μ(s) = c(s)^{−θ}` and obeys `μ̇ = −(r − ρ)μ` (the Hamiltonian conditions of
Chapter 8), then `ċ/c = (r − ρ)/θ`. -/
theorem equation_11_4 {θ r ρ t cd : ℝ} {c μ : ℝ → ℝ} (hθ : 0 < θ) (hc : 0 < c t)
    (hcd : HasDerivAt c cd t) (hμ : ∀ s, μ s = c s ^ (-θ))
    (hμd : HasDerivAt μ (-(r - ρ) * μ t) t) : cd / c t = (r - ρ) / θ := by
  have h1 : HasDerivAt μ (cd * (-θ) * c t ^ (-θ - 1)) t := by
    have := hcd.rpow_const (p := -θ) (Or.inl hc.ne')
    rw [show μ = fun s => c s ^ (-θ) from funext hμ]
    exact this
  have h2 := h1.unique hμd
  rw [hμ t, Real.rpow_sub_one hc.ne'] at h2
  have hp : 0 < c t ^ (-θ) := Real.rpow_pos_of_pos hc _
  field_simp at h2 ⊢
  nlinarith [h2]

/-- Acemoglu, (11.9), MS p. 420: with `r = A − δ`, the Euler equation gives the constant
consumption growth rate `ċ/c = (A − δ − ρ)/θ = g*`. -/
theorem equation_11_9 {A δ θ ρ t cd : ℝ} {c μ : ℝ → ℝ} (hθ : 0 < θ) (hc : 0 < c t)
    (hcd : HasDerivAt c cd t) (hμ : ∀ s, μ s = c s ^ (-θ))
    (hμd : HasDerivAt μ (-((A - δ) - ρ) * μ t) t) : cd / c t = akG A δ ρ θ := by
  rw [equation_11_4 hθ hc hcd hμ hμd, akG]

/-- Acemoglu, (11.8) and (11.10), MS p. 420: with `r = A − δ`, `w = 0` and `a = k`, the flow
budget (11.2) is `k̇ = (A − δ − n)k − c` and the market discount factor in (11.3)/(11.5) is
`e^{−(A−δ−n)t}`, so the TVC (11.5) is (11.10) `lim k(t)e^{−(A−δ−n)t} = 0`. -/
theorem equation_11_8_11_10 (A δ n k c t : ℝ) :
    ((A - δ) - n) * k + 0 - c = (A - δ - n) * k - c ∧
      household_discount n (fun _ => A - δ) t * k = k * Real.exp (-(A - δ - n) * t) := by
  refine ⟨by ring, ?_⟩
  rw [ak_discount_const]
  ring

/-- Acemoglu, (11.11), MS p. 420: integrating the Euler equation (11.9),
`c(t) = c(0)e^{g*t}` on `[0, ∞)`. -/
theorem equation_11_11 {A δ ρ θ : ℝ} {c : ℝ → ℝ}
    (hc : ∀ t, 0 ≤ t → HasDerivAt c (akG A δ ρ θ * c t) t) :
    ∀ t, 0 ≤ t → c t = c 0 * Real.exp (akG A δ ρ θ * t) := by
  refine ak_linear_ode_unique (b := fun _ => akG A δ ρ θ) (d := fun _ => 0) (by simp)
    (fun t ht => by simpa using hc t ht) (fun t _ => ?_) continuous_const
  have := ((hasDerivAt_id' t).const_mul (akG A δ ρ θ)).exp.const_mul (c 0)
  convert this using 1
  ring

/-- Acemoglu, (11.12), MS p. 420: for `θ > 0`, condition (11.12)
`A > ρ + δ > (1 − θ)(A − δ) + θn + δ` holds iff growth is positive, `g* > 0`, and
`A − δ − n − g* > 0`; the coefficient of (11.14)–(11.16) is
`(A − δ)(θ − 1)θ^{−1} + ρθ^{−1} − n = A − δ − n − g*`. -/
theorem equation_11_12 {A δ ρ θ n : ℝ} (hθ : 0 < θ) :
    ((A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ) ↔
      (0 < akG A δ ρ θ ∧ 0 < A - δ - n - akG A δ ρ θ)) ∧
      (A - δ) * (θ - 1) * θ⁻¹ + ρ * θ⁻¹ - n = A - δ - n - akG A δ ρ θ := by
  have hb := (ak_bounded_iff (A := A) (δ := δ) (ρ := ρ) (n := n) hθ).1
  refine ⟨?_, by unfold akG; field_simp; ring⟩
  rw [← hb]
  unfold akG
  rw [div_pos_iff_of_pos_right hθ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩

/-- Acemoglu, (11.13)–(11.14), MS p. 421 (Exercise 11.1): with `m = A − δ − n − g* ≠ 0`, every
solution of (11.13) `k̇ = (A − δ − n)k − c(0)e^{g*t}` on `[0, ∞)` is
`k(t) = κe^{(A−δ−n)t} + c(0)e^{g*t}/m` with `κ = k(0) − c(0)/m`. Proved from AKMM
`ak_footnote_24_general` applied to aggregate capital `K = e^{nt}k`. -/
theorem equation_11_14 {A δ ρ θ n c0 : ℝ} {k : ℝ → ℝ} (hm : A - δ - n - akG A δ ρ θ ≠ 0)
    (hk : ∀ t, 0 ≤ t → HasDerivAt k ((A - δ - n) * k t - c0 * Real.exp (akG A δ ρ θ * t)) t) :
    ∀ t, 0 ≤ t → k t = (k 0 - c0 / (A - δ - n - akG A δ ρ θ)) * Real.exp ((A - δ - n) * t) +
      c0 / (A - δ - n - akG A δ ρ θ) * Real.exp (akG A δ ρ θ * t) := by
  set g := akG A δ ρ θ
  set m := A - δ - n - g
  have hK : ∀ t, 0 ≤ t → HasDerivAt (fun s => Real.exp (n * s) * k s)
      ((A - δ) * (Real.exp (n * t) * k t) - Real.exp ((n + g) * t) * c0) t := fun t ht => by
    have h := ((hasDerivAt_id' t).const_mul n).exp.mul (hk t ht)
    convert h using 1
    rw [show (n + g) * t = n * t + g * t by ring, Real.exp_add]
    ring
  have hgen := ak_footnote_24_general (A := A) (δ := δ) (ρ := ρ) (σ := θ) (n := n) (c0 := c0) hm hK
  intro t ht
  have h := hgen t ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  have e1 : Real.exp ((A - δ) * t) = Real.exp (n * t) * Real.exp ((A - δ - n) * t) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp ((n + g) * t) = Real.exp (n * t) * Real.exp (g * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2] at h
  have hE : 0 < Real.exp (n * t) := Real.exp_pos _
  have : Real.exp (n * t) * k t = Real.exp (n * t) * ((k 0 - c0 / m) *
      Real.exp ((A - δ - n) * t) + c0 / m * Real.exp (g * t)) := by rw [h]; ring
  exact mul_left_cancel₀ hE.ne' this

/-- Acemoglu, Exercise 11.1, MS p. 436: derive (11.14) (`equation_11_14`). -/
theorem exercise_11_1 {A δ ρ θ n c0 : ℝ} {k : ℝ → ℝ} (hm : A - δ - n - akG A δ ρ θ ≠ 0)
    (hk : ∀ t, 0 ≤ t → HasDerivAt k ((A - δ - n) * k t - c0 * Real.exp (akG A δ ρ θ * t)) t) :
    ∀ t, 0 ≤ t → k t = (k 0 - c0 / (A - δ - n - akG A δ ρ θ)) * Real.exp ((A - δ - n) * t) +
      c0 / (A - δ - n - akG A δ ρ θ) * Real.exp (akG A δ ρ θ * t) :=
  equation_11_14 hm hk

/-- Acemoglu, (11.15)–(11.16), MS p. 421: under (11.12), the TVC (11.10)
`k(t)e^{−(A−δ−n)t} → 0` forces `κ = 0` in (11.14): `c(0) = (A − δ − n − g*)k(0)` (11.16) and
`k(t) = k(0)e^{g*t}` (11.15). -/
theorem equation_11_15_11_16 {A δ ρ θ n c0 : ℝ} {k : ℝ → ℝ} (hθ : 0 < θ)
    (h1112 : A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ)
    (hk : ∀ t, 0 ≤ t → HasDerivAt k ((A - δ - n) * k t - c0 * Real.exp (akG A δ ρ θ * t)) t)
    (htvc : Tendsto (fun t => k t * Real.exp (-(A - δ - n) * t)) atTop (𝓝 0)) :
    k 0 - c0 / (A - δ - n - akG A δ ρ θ) = 0 ∧ c0 = (A - δ - n - akG A δ ρ θ) * k 0 ∧
      ∀ t, 0 ≤ t → k t = k 0 * Real.exp (akG A δ ρ θ * t) := by
  have hm := ((equation_11_12 (n := n) hθ).1.mp h1112).2
  set g := akG A δ ρ θ
  set m := A - δ - n - g
  have hgen := equation_11_14 hm.ne' hk
  set κ := k 0 - c0 / m
  have hform : ∀ t, 0 ≤ t → k t * Real.exp (-(A - δ - n) * t) =
      κ + c0 / m * Real.exp (-m * t) := fun t ht => by
    rw [hgen t ht]
    have h1 : Real.exp ((A - δ - n) * t) * Real.exp (-(A - δ - n) * t) = 1 := by
      rw [← Real.exp_add, show (A - δ - n) * t + -(A - δ - n) * t = 0 by ring, Real.exp_zero]
    have h2 : Real.exp (g * t) * Real.exp (-(A - δ - n) * t) = Real.exp (-m * t) := by
      rw [← Real.exp_add]; simp only [m]; ring_nf
    linear_combination κ * h1 + c0 / m * h2
  have hlim : Tendsto (fun t => κ + c0 / m * Real.exp (-m * t)) atTop (𝓝 κ) := by
    have := ((AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hm).const_mul (c0 / m)).const_add κ
    simpa using this
  have hκ : κ = 0 := tendsto_nhds_unique hlim (htvc.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hform t ht))
  have hc0 : c0 = m * k 0 := by
    have : k 0 - c0 / m = 0 := hκ
    field_simp at this
    linarith
  refine ⟨hκ, hc0, fun t ht => ?_⟩
  rw [hgen t ht]
  change κ * _ + c0 / m * Real.exp (g * t) = k 0 * Real.exp (g * t)
  rw [hκ, hc0]
  field_simp
  ring

/-- Acemoglu, (11.17), MS p. 422: **the saving rate**. Along the equilibrium path aggregate
capital is `K(t) = K(0)e^{(n+g*)t}` and the saving rate `(K̇ + δK)/Y` with `Y = AK` is
`(k̇/k + n + δ)/A = (A − ρ + θn + (θ − 1)δ)/(θA)`. -/
theorem equation_11_17 {A δ ρ θ n K0 t : ℝ} (hθ : 0 < θ) (hA : 0 < A) (hK0 : 0 < K0) :
    let K := fun s => K0 * Real.exp ((n + akG A δ ρ θ) * s)
    HasDerivAt K ((akG A δ ρ θ + n) * K t) t ∧
      ((akG A δ ρ θ + n) * K t + δ * K t) / (A * K t) =
        (A - ρ + θ * n + (θ - 1) * δ) / (θ * A) := by
  intro K
  have hKp : 0 < K t := by simp only [K]; positivity
  refine ⟨?_, ?_⟩
  · have := ((hasDerivAt_id' t).const_mul (n + akG A δ ρ θ)).exp.const_mul K0
    convert this using 1
    simp only [K]
    ring
  · unfold akG
    field_simp
    ring

/-- Acemoglu, §11.1, MS pp. 419–421: **the household's plan at a constant interest rate**.
With `r = A − δ`, `w = 0`, `θ > 0`, `a(0) = k₀ > 0` and `θ(A − δ − n) > A − δ − ρ`, the plan
`a(t) = k₀e^{g*t}`, `c(t) = (A − δ − n − g*)a(t)` maximises (11.1) subject to (11.2)–(11.3) (in
the catching-up sense). From AKMM `ak_decentralized`. -/
theorem ak_household_optimal {A δ ρ θ n k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hk0 : 0 < k0)
    (hbound : A - δ - ρ < θ * (A - δ - n)) (hconc : ConcaveOn ℝ (Ioi 0) u)
    (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    HouseholdOptimal ρ n u (fun _ => A - δ) (fun _ => 0) k0
      (fun t => k0 * Real.exp (akG A δ ρ θ * t))
      (fun t => (A - δ - n - akG A δ ρ θ) * (k0 * Real.exp (akG A δ ρ θ * t))) := by
  set g := akG A δ ρ θ
  have hm : 0 < A - δ - n - g := (ak_bounded_iff hθ).1.mp hbound
  refine ⟨⟨by simp, fun t _ => by positivity, by fun_prop, fun t _ => ?_, ?_⟩, ?_⟩
  · have := ((hasDerivAt_id' t).const_mul g).exp.const_mul k0
    convert this using 1
    ring
  · refine household_npg_of_strict ?_
    have e : ∀ T, household_discount n (fun _ => A - δ) T * (k0 * Real.exp (g * T)) =
        k0 * Real.exp (-(A - δ - n - g) * T) := fun T => by
      rw [ak_discount_const, mul_left_comm, ← Real.exp_add]; ring_nf
    simp only [e]
    simpa using (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hm).const_mul k0
  · intro a' c' hf ε hε
    refine ak_decentralized (A := A) (δ := δ) (ρ := ρ) (σ := θ) (n := n) (k0 := k0) hθ hk0 hbound
      hconc hu hf.cpos hf.ccont (fun t ht => ?_) hf.init (fun η hη => ?_) ε hε
    · convert hf.budget t ht using 1; ring
    · filter_upwards [hf.npg η hη] with T hT
      rwa [ak_discount_const] at hT

end AKHousehold

section AKEquilibrium

/-- Acemoglu, **Proposition 11.1**, MS p. 422. Let `θ > 0`, `A > 0`, `k(0) = k₀ > 0`, `u`
strictly concave with `u′(c) = c^{−θ}` (e.g. (11.1), `ak_crra_strictConcaveOn`), and assume
(11.12). Then, with `g* = (A − δ − ρ)/θ`:
1. `g* > 0`;
2. the path `k(t) = k₀e^{g*t}`, `c(t) = (A − δ − n − g*)k(t)`, `w = 0`, `R = A` is a competitive
   equilibrium (Definition 8.2 with `f(k) = Ak`);
3. it is the **unique** equilibrium: every competitive equilibrium coincides with it on
   `[0, ∞)` (uniqueness among *all* equilibria, from strict concavity, `ak_household_unique`);
4. consumption, capital and output per capita all grow at rate `g*` from `t = 0` (no
   transitional dynamics);
5. the saving rate is (11.17). -/
theorem proposition_11_1 {A δ ρ θ n k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hk0 : 0 < k0) (h1112 : A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let g := akG A δ ρ θ
    let k := fun t => k0 * Real.exp (g * t)
    let c := fun t => (A - δ - n - g) * k t
    0 < g ∧
      definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c k (fun _ => 0) (fun _ => A) ∧
      (∀ c' k' w' R' : ℝ → ℝ,
        definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c' k' w' R' →
        ∀ t, 0 ≤ t → c' t = c t ∧ k' t = k t ∧ w' t = 0 ∧ R' t = A) ∧
      (∀ t, HasDerivAt c (g * c t) t ∧ HasDerivAt k (g * k t) t ∧
        HasDerivAt (fun s => A * k s) (g * (A * k t)) t) ∧
      (g + n + δ) / A = (A - ρ + θ * n + (θ - 1) * δ) / (θ * A) := by
  intro g k c
  obtain ⟨hg, hm⟩ := (equation_11_12 (n := n) hθ).1.mp h1112
  have hbound : A - δ - ρ < θ * (A - δ - n) := (ak_bounded_iff hθ).1.mpr hm
  have hopt := ak_household_optimal (n := n) hθ hk0 hbound hconc.concaveOn hu
  have hkd : ∀ t, HasDerivAt k (g * k t) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g).exp.const_mul k0
    convert this using 1
    simp only [k]
    ring
  have heq : definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c k (fun _ => 0)
      (fun _ => A) := ⟨fun t _ => by simp only [k]; positivity, fun _ _ => rfl,
        fun _ _ => by ring, hopt⟩
  refine ⟨hg, heq, fun c' k' w' R' he t ht => ?_, fun t => ⟨?_, hkd t, ?_⟩, ?_⟩
  · have hR : ∀ t, 0 ≤ t → R' t = A := he.rental
    have hw : ∀ t, 0 ≤ t → w' t = 0 := fun t ht => by rw [he.wage t ht]; ring
    have hopt' : HouseholdOptimal ρ n u (fun _ => A - δ) (fun _ => 0) k0 k' c' :=
      (ak_householdOptimal_congr (fun t ht => by simp only [hR t ht]) hw).1 he.household
    have hu' := ak_household_unique (u' := fun y => y ^ (-θ)) continuous_const hconc hu hopt'
      hopt t ht
    exact ⟨hu'.1, hu'.2, hw t ht, hR t ht⟩
  · have := (hkd t).const_mul (A - δ - n - g)
    convert this using 1
    simp only [c]
    ring
  · have := (hkd t).const_mul A
    convert this using 1
    ring
  · unfold g akG
    field_simp
    ring

/-- Acemoglu, **Proposition 11.2**, MS p. 422 (Exercise 11.2): under the hypotheses of
Proposition 11.1, the equilibrium path solves the optimal growth problem (Pareto optimality,
in the catching-up sense), and so does every competitive equilibrium. From AKMM `ak_optimal`. -/
theorem proposition_11_2 {A δ ρ θ n k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hk0 : 0 < k0) (h1112 : A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    PlannerOptimal ρ n δ u (fun x => A * x) k0 (fun t => k0 * Real.exp (akG A δ ρ θ * t))
        (fun t => (A - δ - n - akG A δ ρ θ) * (k0 * Real.exp (akG A δ ρ θ * t))) ∧
      ∀ c' k' w' R' : ℝ → ℝ,
        definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c' k' w' R' →
        PlannerOptimal ρ n δ u (fun x => A * x) k0 k' c' := by
  have hP := proposition_11_1 (n := n) hθ hA hk0 h1112 hconc hu
  obtain ⟨-, heq, huniq, -, -⟩ := hP
  obtain ⟨hg, hm⟩ := (equation_11_12 (n := n) hθ).1.mp h1112
  have hbound : A - δ - ρ < θ * (A - δ - n) := (ak_bounded_iff hθ).1.mpr hm
  have hbetter : ∀ k'' c'', PlannerFeasible n δ (fun x => A * x) k0 k'' c'' → ∀ ε > 0,
      ∀ᶠ T in atTop, household_objective ρ n u c'' T ≤ household_objective ρ n u
        (fun t => (A - δ - n - akG A δ ρ θ) * (k0 * Real.exp (akG A δ ρ θ * t))) T + ε :=
    fun k'' c'' hf ε hε => ak_optimal (n := n) hθ hk0 hbound hconc.concaveOn hu hf.knonneg
      hf.cpos hf.ccont (fun t ht => by convert hf.resource t ht using 1; ring) hf.init ε hε
  have hfeas : ∀ c' k' w' R' : ℝ → ℝ,
      definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c' k' w' R' →
      PlannerFeasible n δ (fun x => A * x) k0 k' c' := by
    intro c' k' w' R' he
    have hf := he.household.1
    refine ⟨hf.init, fun t ht => (he.kpos t ht).le, hf.cpos, hf.ccont, fun t ht => ?_⟩
    convert hf.budget t ht using 1
    rw [he.rental t ht, he.wage t ht]
    ring
  refine ⟨⟨hfeas _ _ _ _ heq, hbetter⟩, fun c' k' w' R' he => ⟨hfeas _ _ _ _ he, ?_⟩⟩
  intro k'' c'' hf ε hε
  filter_upwards [hbetter k'' c'' hf ε hε, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  have : household_objective ρ n u c' T = household_objective ρ n u
      (fun t => (A - δ - n - akG A δ ρ θ) * (k0 * Real.exp (akG A δ ρ θ * t))) T := by
    simp only [household_objective]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT0] at hs
    simp only [(huniq c' k' w' R' he s hs.1).1]
  rw [this]
  exact hT

/-- Acemoglu, MS pp. 421–422: **growth is endogenous**. The growth rate `g* = (A − δ − ρ)/θ`
falls strictly with the discount rate `ρ` and rises strictly with the productivity `A`. -/
theorem ak_growth_comparative_statics {A δ ρ θ : ℝ} (hθ : 0 < θ) :
    StrictAnti (fun ρ' => akG A δ ρ' θ) ∧ StrictMono (fun A' => akG A' δ ρ θ) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩ <;>
  · simp only [akG]
    apply div_lt_div_of_pos_right _ hθ
    linarith

/-- Acemoglu, Exercise 11.2, MS p. 436: prove Proposition 11.2 (`proposition_11_2`). -/
theorem exercise_11_2 {A δ ρ θ n k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hk0 : 0 < k0) (h1112 : A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    ∀ c' k' w' R' : ℝ → ℝ,
      definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c' k' w' R' →
      PlannerOptimal ρ n δ u (fun x => A * x) k0 k' c' :=
  (proposition_11_2 hθ hA hk0 h1112 hconc hu).2

/-- Acemoglu, Proposition 11.1, MS p. 422, a concrete instance (non-vacuity): log utility
(`θ = 1`), `A = 1/5`, `δ = 1/20`, `ρ = 1/20`, `n = 0`, `k₀ = 1` satisfy (11.12), with
`g* = 1/10`. -/
theorem proposition_11_1_instance :
    (1 / 5 : ℝ) > 1 / 20 + 1 / 20 ∧
      (1 / 20 : ℝ) + 1 / 20 > (1 - 1) * (1 / 5 - 1 / 20) + 1 * 0 + 1 / 20 ∧
      akG (1 / 5) (1 / 20) (1 / 20) 1 = 1 / 10 ∧
      definition_8_2 (1 / 20) 0 (1 / 20) Real.log (fun x => 1 / 5 * x) (fun _ => 1 / 5) 1
        (fun t => (1 / 5 - 1 / 20 - 0 - akG (1 / 5) (1 / 20) (1 / 20) 1) *
          (1 * Real.exp (akG (1 / 5) (1 / 20) (1 / 20) 1 * t)))
        (fun t => 1 * Real.exp (akG (1 / 5) (1 / 20) (1 / 20) 1 * t)) (fun _ => 0)
        (fun _ => 1 / 5) := by
  refine ⟨by norm_num, by norm_num, by unfold akG; norm_num, ?_⟩
  exact (proposition_11_1 (n := 0) (k0 := 1) one_pos (by norm_num) one_pos
    ⟨by norm_num, by norm_num⟩ ak_log_utility.1 ak_log_utility.2).2.1

end AKEquilibrium

section AKTaxes

/-- Acemoglu, (11.18)–(11.19), MS p. 423 (Exercise 11.5): with capital income taxed at rate `τ`,
the household's budget is (11.18) `ȧ = ((1 − τ)r − n)a + w − c`. With `r = A − δ`, `w = 0` and
`θ((1 − τ)(A − δ) − n) > (1 − τ)(A − δ) − ρ`, the household's optimal plan from `k₀ > 0` grows
at (11.19) `g = ((1 − τ)(A − δ) − ρ)/θ`, and it is the unique optimal plan. (The tax revenue
is not returned to the household, as in (11.18).) -/
theorem equation_11_18_11_19 {A δ ρ θ n τ k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hk0 : 0 < k0)
    (hbound : (1 - τ) * (A - δ) - ρ < θ * ((1 - τ) * (A - δ) - n))
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let g := ((1 - τ) * (A - δ) - ρ) / θ
    HouseholdOptimal ρ n u (fun _ => (1 - τ) * (A - δ)) (fun _ => 0) k0
      (fun t => k0 * Real.exp (g * t))
      (fun t => ((1 - τ) * (A - δ) - n - g) * (k0 * Real.exp (g * t))) ∧
    ∀ a c, HouseholdOptimal ρ n u (fun _ => (1 - τ) * (A - δ)) (fun _ => 0) k0 a c →
      ∀ t, 0 ≤ t → c t = c 0 * Real.exp (g * t) ∧ a t = k0 * Real.exp (g * t) := by
  intro g
  have hG : akG ((1 - τ) * (A - δ)) 0 ρ θ = g := by unfold akG; simp [g]
  have h := ak_household_optimal (A := (1 - τ) * (A - δ)) (δ := 0) (n := n) hθ hk0
    (by simpa using hbound) hconc.concaveOn hu
  simp only [sub_zero, hG] at h
  refine ⟨h, fun a c hac t ht => ?_⟩
  have hU := ak_household_unique (u' := fun y => y ^ (-θ)) continuous_const hconc hu hac h
  refine ⟨?_, (hU t ht).2⟩
  rw [(hU t ht).1, (hU 0 le_rfl).1]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- Acemoglu, (11.20), MS p. 423 (Exercise 11.5): with growth (11.19) the saving rate
`(k̇/k + n + δ)/A` is `((1 − τ)A − ρ + θn − (1 − τ − θ)δ)/(θA)`; its derivative in `τ` is
`−(A − δ)/(θA)`, so it is strictly decreasing in `τ` when `A > δ`. -/
theorem equation_11_20 {A δ ρ θ n : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    (∀ τ, (((1 - τ) * (A - δ) - ρ) / θ + n + δ) / A =
      ((1 - τ) * A - ρ + θ * n - (1 - τ - θ) * δ) / (θ * A)) ∧
    (∀ τ, HasDerivAt (fun τ => ((1 - τ) * A - ρ + θ * n - (1 - τ - θ) * δ) / (θ * A))
      (-(A - δ) / (θ * A)) τ) ∧
    (δ < A → StrictAnti fun τ => ((1 - τ) * A - ρ + θ * n - (1 - τ - θ) * δ) / (θ * A)) := by
  refine ⟨fun τ => by field_simp; ring, fun τ => ?_, fun hAδ τ1 τ2 h => ?_⟩
  · have := (((hasDerivAt_id' τ).const_mul (-(A - δ))).add_const
      (A - ρ + θ * n - (1 - θ) * δ)).div_const (θ * A)
    convert this using 1
    · funext x; ring
    · ring
  · simp only
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith

/-- Acemoglu, MS p. 423: **income ratios diverge**. Two economies with tax rates `τ < τ′`,
otherwise identical (same `k₀ > 0`, `A > δ`, `θ > 0`) and on their balanced paths
`Y(τ, t) = e^{nt}Ak₀e^{g(τ)t}`, `g(τ) = ((1 − τ)(A − δ) − ρ)/θ`: `Y(τ′, t)/Y(τ, t) → 0`. -/
theorem equation_11_20_income_ratio {A δ ρ θ n τ τ' k0 : ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hAδ : δ < A) (hk0 : 0 < k0) (hτ : τ < τ') :
    Tendsto (fun t => (Real.exp (n * t) * (A * (k0 * Real.exp
      (((1 - τ') * (A - δ) - ρ) / θ * t)))) / (Real.exp (n * t) * (A * (k0 * Real.exp
      (((1 - τ) * (A - δ) - ρ) / θ * t))))) atTop (𝓝 0) := by
  have hgap : 0 < ((1 - τ) * (A - δ) - ρ) / θ - ((1 - τ') * (A - δ) - ρ) / θ := by
    rw [← sub_div]; apply div_pos _ hθ; nlinarith
  have e : ∀ t, (Real.exp (n * t) * (A * (k0 * Real.exp
      (((1 - τ') * (A - δ) - ρ) / θ * t)))) / (Real.exp (n * t) * (A * (k0 * Real.exp
      (((1 - τ) * (A - δ) - ρ) / θ * t)))) = Real.exp (-(((1 - τ) * (A - δ) - ρ) / θ -
        ((1 - τ') * (A - δ) - ρ) / θ) * t) := fun t => by
    rw [div_eq_iff (by positivity)]
    rw [show (((1 - τ') * (A - δ) - ρ) / θ * t) = -(((1 - τ) * (A - δ) - ρ) / θ -
      ((1 - τ') * (A - δ) - ρ) / θ) * t + ((1 - τ) * (A - δ) - ρ) / θ * t by ring,
      Real.exp_add]
    ring
  simp only [e]
  exact AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hgap

/-- Acemoglu, MS p. 423: the claim `Y(τ′, t)/Y(τ, t) → 0` uses `A > δ` (it follows from (11.12)
when `ρ ≥ 0`). With `A = 1`, `δ = 2`, `ρ = 1`, `θ = 1`, `n = 0`, `k₀ = 1`, `τ = 0`, `τ′ = 1/2`
the ratio is `e^{t/2}` and does not tend to zero. -/
theorem equation_11_20_income_ratio_needs_A_gt_delta :
    ¬ Tendsto (fun t : ℝ => (Real.exp (0 * t) * (1 * (1 * Real.exp
      (((1 - 1 / 2) * (1 - 2) - 1) / 1 * t)))) / (Real.exp (0 * t) * (1 * (1 * Real.exp
      (((1 - 0) * (1 - 2) - 1) / 1 * t))))) atTop (𝓝 0) := by
  intro h
  have e : ∀ t : ℝ, (Real.exp (0 * t) * (1 * (1 * Real.exp
      (((1 - 1 / 2) * (1 - 2) - 1) / 1 * t)))) / (Real.exp (0 * t) * (1 * (1 * Real.exp
      (((1 - 0) * (1 - 2) - 1) / 1 * t)))) = Real.exp (t / 2) := fun t => by
    rw [div_eq_iff (by positivity)]
    simp only [zero_mul, Real.exp_zero, one_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [e] at h
  have h1 := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨t, ht, ht0⟩ := (h1.and (eventually_ge_atTop (0 : ℝ))).exists
  have : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
  linarith

/-- Acemoglu, Exercise 11.5, MS p. 437: derive (11.19) and (11.20) (`equation_11_18_11_19`,
`equation_11_20`): the growth rate under the tax and the saving rate it implies. -/
theorem exercise_11_5 {A δ ρ θ n τ : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    (((1 - τ) * (A - δ) - ρ) / θ + n + δ) / A =
      ((1 - τ) * A - ρ + θ * n - (1 - τ - θ) * δ) / (θ * A) :=
  (equation_11_20 (ρ := ρ) (n := n) hθ hA).1 τ

/-- Acemoglu, Exercise 11.7, MS pp. 437–438: with `A = 0.15`, `δ = 0.05`, `ρ = 0.02`, `θ = 3`,
the growth rates (11.19) at `τ = 0.2` and `τ′ = 0.4` are `0.02` and `1/75 ≈ 0.0133`; starting
from equal income, after 100 years `Y(τ)/Y(τ′) = e^{100(g − g′)} = e^{2/3} ∈ (1.94, 1.95)`. -/
theorem exercise_11_7 :
    ((1 - 0.2) * (0.15 - 0.05) - 0.02) / 3 = (0.02 : ℝ) ∧
      ((1 - 0.4) * (0.15 - 0.05) - 0.02) / 3 = (1 / 75 : ℝ) ∧
      Real.exp (((1 - 0.2) * (0.15 - 0.05) - 0.02) / 3 * 100) /
        Real.exp (((1 - 0.4) * (0.15 - 0.05) - 0.02) / 3 * 100) = Real.exp (2 / 3) ∧
      1.94 < Real.exp (2 / 3) ∧ Real.exp (2 / 3) < 1.95 := by
  have hx3 : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hl := Real.exp_one_gt_d9
  have hu := Real.exp_one_lt_d9
  have hx0 : 0 < Real.exp (2 / 3) := Real.exp_pos _
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [← Real.exp_sub]; norm_num
  · by_contra h
    replace h := not_lt.mp h
    have : Real.exp (2 / 3) ^ 3 ≤ 1.94 ^ 3 := pow_le_pow_left₀ hx0.le h 3
    nlinarith
  · by_contra h
    replace h := not_lt.mp h
    have : (1.95 : ℝ) ^ 3 ≤ Real.exp (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    nlinarith

/-- Acemoglu, Exercise 11.11, MS p. 438, for §11.1: population growth does not affect the
equilibrium growth rate. For every `n` satisfying (11.12), every competitive equilibrium of the
AK economy has `c(t) = c(0)e^{g*t}` and `k(t) = k₀e^{g*t}` with `g* = (A − δ − ρ)/θ`, which does
not involve `n` (only the level `c(0) = (A − δ − n − g*)k₀` does). -/
theorem exercise_11_11_ak {A δ ρ θ n k0 : ℝ} {u : ℝ → ℝ} (hθ : 0 < θ) (hA : 0 < A)
    (hk0 : 0 < k0) (h1112 : A > ρ + δ ∧ ρ + δ > (1 - θ) * (A - δ) + θ * n + δ)
    (hconc : StrictConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    {c' k' w' R' : ℝ → ℝ}
    (he : definition_8_2 ρ n δ u (fun x => A * x) (fun _ => A) k0 c' k' w' R') :
    ∀ t, 0 ≤ t → c' t = c' 0 * Real.exp (akG A δ ρ θ * t) ∧
      k' t = k0 * Real.exp (akG A δ ρ θ * t) := by
  obtain ⟨-, -, huniq, -, -⟩ := proposition_11_1 (n := n) hθ hA hk0 h1112 hconc hu
  intro t ht
  have h1 := huniq c' k' w' R' he t ht
  have h0 := huniq c' k' w' R' he 0 le_rfl
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  refine ⟨?_, h1.2.1⟩
  rw [h1.1, h0.1]
  ring

end AKTaxes

end Acemoglu.EndogenousGrowth
