import AcemogluNeoclassicalGrowth.Detrending
import AcemogluEndogenousGrowth.AKModel
import AcemogluNeoclassicalGrowth.Household
import AcemogluEndogenousGrowth.InvestmentSpecific
import RealExchangeRate.CESIndex
import AcemogluExpandingVariety.LabEquipment
import AKMMGrowth.QualityLadders
import AcemogluExpandingVariety.LabEquipmentBGP
import AcemogluExpandingVariety.KnowledgeSpillovers
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Growth and financial capital flows (Acemoglu §§19.1–19.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, §19.1 (MS pp. 751–757),
§19.2.1 (pp. 757–758), and Exercises 19.1–19.4, 19.6, 19.7 (pp. 801–802). `J` small open
economies with labour-augmenting technology `A_je^{gt}`, CRRA households and free borrowing and
lending at a world interest rate `r(t)` taken as given (the "small country" idealisation is
price-taking at an exogenous path `r`).

* Accounting: (19.2) `equation_19_2`, (19.4) `equation_19_4` (from (19.3)), (19.6)
  `equation_19_6` (from `Σ B_j = 0`).
* `capitalFlows_Equilibrium`: the world equilibrium in first-order-condition form (firms'
  profit maximisation at `r + δ`, (19.2), (19.4), Euler equations, (19.5), transversality,
  (19.6)); `capitalFlows_household`: each country's plan is optimal for its household (Chapter 8
  sufficiency); `capitalFlows_nfa_zero`: world net foreign assets are zero.
* **Proposition 19.1** `proposition_19_1` (Exercise 19.1 `exercise_19_1`).
* **Proposition 19.2** `proposition_19_2`, corrected (`lim ȧ_j = 0` for normalised assets),
  existence `proposition_19_2_exists`; the printed `lim Ȧ_j = 0` is refuted
  (`proposition_19_2_printed_false`, `proposition_19_2_printed_false_instance`); missing
  solvency hypothesis `proposition_19_2_needs_solvency`; Exercise 19.2 `exercise_19_2`.
* The integrated world is one Ramsey economy: `capitalFlows_world` (Exercise 19.3 (2); also
  `exercise_19_3_2` for a CRS `F`).
* **Proposition 19.3** `proposition_19_3` (equal `k_j`, constant consumption ratios,
  `b_j = c_j − c̄`, convergence of `r`, `k_j`, `c_j`, `a_j`, uniqueness); Exercise 19.3
  `exercise_19_3_1`, `exercise_19_3_4`. Existence of the transition path is not formalised.
* **Corollary 19.1** `corollary_19_1` (instantaneous reallocation after capital destruction).
* **Proposition 19.4** `proposition_19_4` (Exercise 19.7 `exercise_19_7`); the zero-initial-assets
  hypothesis it needs: `proposition_19_4_needs_zero_assets`.
* The unnumbered exercise after Exercise 19.2 (heterogeneous `ρ_j`):
  `exercise_19_2_heterogeneous_1`, `_2`, `_3`, and `exercise_19_2_heterogeneous_3_printed_false`
  (the share of world capital *used* in the patient country does not tend to one).
* Exercise 19.4 `exercise_19_4_1`, `exercise_19_4_2`; Exercise 19.6 `exercise_19_6`.
* `capitalFlows_forced_limit`: the transversality condition selects the convergent solution
  of an unstable linear equation (used for `a_j` here and `k_j` in §19.3).
-/

namespace Acemoglu.TradeAndGrowth

open MeasureTheory Filter Topology Set RamseyCassKoopmans Acemoglu.NeoclassicalGrowth

section CapitalFlowsAccounting

/-- The scale `A_j e^{gt} L(t)`, `L(t) = e^{nt}`, of effective labour has derivative
`(g + n)` times itself. -/
theorem capitalFlows_scale_hasDerivAt (Aj g n t : ℝ) :
    HasDerivAt (fun s => Aj * Real.exp (g * s) * Real.exp (n * s))
      ((g + n) * (Aj * Real.exp (g * t) * Real.exp (n * t))) t := by
  have h1 := ((hasDerivAt_id' t).const_mul g).exp.const_mul Aj
  have h2 := ((hasDerivAt_id' t).const_mul n).exp
  convert h1.mul h2 using 1
  ring

/-- A level `X(t) = x(t)A_je^{gt}L(t)` has derivative `ẋ E + (g + n) x E`, `E = A_je^{gt}L(t)`. -/
theorem capitalFlows_level_hasDerivAt {x : ℝ → ℝ} {x' Aj g n t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => x s * (Aj * Real.exp (g * s) * Real.exp (n * s)))
      ((x' + (g + n) * x t) * (Aj * Real.exp (g * t) * Real.exp (n * t))) t := by
  convert hx.mul (capitalFlows_scale_hasDerivAt Aj g n t) using 1
  ring

/-- Acemoglu, (19.4), MS p. 754: with `A_j(t) = a_j(t)A_je^{gt}L(t)` (net foreign assets) and
`B_j(t) = b_j(t)A_je^{gt}L(t)`, the flow budget (19.3) `Ȧ_j = rA_j − B_j` holds at `t` iff
`ȧ_j = (r − g − n)a_j − b_j` (given `A_j > 0` and that `a_j` has derivative `ȧ_j` at `t`). -/
theorem equation_19_4 {a b : ℝ → ℝ} {a' Aj g n t : ℝ} (r : ℝ) (hAj : 0 < Aj)
    (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s => a s * (Aj * Real.exp (g * s) * Real.exp (n * s)))
        (r * (a t * (Aj * Real.exp (g * t) * Real.exp (n * t))) -
          b t * (Aj * Real.exp (g * t) * Real.exp (n * t))) t ↔
      a' = (r - g - n) * a t - b t := by
  have hE : 0 < Aj * Real.exp (g * t) * Real.exp (n * t) := by positivity
  have h := capitalFlows_level_hasDerivAt (Aj := Aj) (g := g) (n := n) ha
  constructor
  · intro h'
    have := h.unique h'
    have e : (a' + (g + n) * a t) * (Aj * Real.exp (g * t) * Real.exp (n * t)) =
        ((r - g - n) * a t - b t + (g + n) * a t) * (Aj * Real.exp (g * t) * Real.exp (n * t)) := by
      rw [this]; ring
    have := mul_right_cancel₀ hE.ne' e
    linarith
  · intro h'
    convert h using 1
    rw [h']
    ring

/-- Acemoglu, (19.2), MS p. 753: with `K_j = k_jA_je^{gt}L`, `C_j = c_jA_je^{gt}L`,
`B_j = b_jA_je^{gt}L` and `F(K_j, A_jL) = A_je^{gt}L f(k_j)`, the aggregate law of motion
`K̇_j = F(K_j, A_jL) − C_j + B_j − δK_j` holds at `t` iff
`k̇_j = f(k_j) − c_j + b_j − (n + g + δ)k_j`. -/
theorem equation_19_2 {k c b : ℝ → ℝ} {f : ℝ → ℝ} {k' Aj g n δ t : ℝ} (hAj : 0 < Aj)
    (hk : HasDerivAt k k' t) :
    HasDerivAt (fun s => k s * (Aj * Real.exp (g * s) * Real.exp (n * s)))
        (f (k t) * (Aj * Real.exp (g * t) * Real.exp (n * t)) -
          c t * (Aj * Real.exp (g * t) * Real.exp (n * t)) +
          b t * (Aj * Real.exp (g * t) * Real.exp (n * t)) -
          δ * (k t * (Aj * Real.exp (g * t) * Real.exp (n * t)))) t ↔
      k' = f (k t) - c t + b t - (n + g + δ) * k t := by
  have hE : 0 < Aj * Real.exp (g * t) * Real.exp (n * t) := by positivity
  have h := capitalFlows_level_hasDerivAt (Aj := Aj) (g := g) (n := n) hk
  constructor
  · intro h'
    have := h.unique h'
    have e : (k' + (g + n) * k t) * (Aj * Real.exp (g * t) * Real.exp (n * t)) =
        (f (k t) - c t + b t - (n + g + δ) * k t + (g + n) * k t) *
          (Aj * Real.exp (g * t) * Real.exp (n * t)) := by
      rw [this]; ring
    have := mul_right_cancel₀ hE.ne' e
    linarith
  · intro h'
    convert h using 1
    rw [h']
    ring

/-- Acemoglu, (19.6), MS p. 754: with `B_j(t) = b_j(t)A_je^{gt}L(t)`, world capital-market
clearing `Σ_j B_j(t) = 0` is equivalent to `Σ_j A_j b_j(t) = 0`. -/
theorem equation_19_6 {ι : Type} [Fintype ι] (A : ι → ℝ) (b : ι → ℝ) (g n t : ℝ) :
    ∑ j, b j * (A j * Real.exp (g * t) * Real.exp (n * t)) = 0 ↔ ∑ j, A j * b j = 0 := by
  have hE : 0 < Real.exp (g * t) * Real.exp (n * t) := by positivity
  have e : ∑ j, b j * (A j * Real.exp (g * t) * Real.exp (n * t)) =
      (∑ j, A j * b j) * (Real.exp (g * t) * Real.exp (n * t)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, mul_eq_zero, or_iff_left hE.ne']

end CapitalFlowsAccounting

section CapitalFlowsFirms

/-- Tangent-line inequality for a concave function differentiable at an interior point. -/
theorem capitalFlows_tangent {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioi 0) f) {k x : ℝ}
    (hk : 0 < k) (hx : 0 < x) (hd : DifferentiableAt ℝ f k) :
    f x ≤ f k + deriv f k * (x - k) := by
  rcases lt_trichotomy k x with h | rfl | h
  · have := hconc.slope_le_deriv hk hx h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at this
    linarith
  · simp
  · have := hconc.deriv_le_slope hx hk h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at this
    linarith

/-- A competitive firm renting capital at `R` maximises `f(k) − Rk` over `k > 0` iff
`f'(k) = R` (for `f` concave on `(0, ∞)` and differentiable). -/
theorem capitalFlows_firm_iff {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioi 0) f)
    (hdiff : ∀ x, 0 < x → DifferentiableAt ℝ f x) {k R : ℝ} (hk : 0 < k) :
    (∀ x, 0 < x → f x - R * x ≤ f k - R * k) ↔ deriv f k = R := by
  constructor
  · intro h
    have hmax : IsLocalMax (fun x => f x - R * x) k :=
      Filter.mem_of_superset (Ioi_mem_nhds hk) fun x hx => h x hx
    have hd : HasDerivAt (fun x => f x - R * x) (deriv f k - R) k :=
      (hdiff k hk).hasDerivAt.sub (by simpa using (hasDerivAt_id' k).const_mul R)
    have := hmax.hasDerivAt_eq_zero hd
    linarith
  · intro h x hx
    have := capitalFlows_tangent hconc hk hx (hdiff k hk)
    rw [h] at this
    linarith

/-- Acemoglu, **Proposition 19.1**, MS p. 755 (Exercise 19.1). If at date `t` every country's
competitive firms rent capital at the world rental rate `r(t) + δ` and choose a positive
effective capital–labour ratio `k_j(t)` maximising `f(k) − (r(t) + δ)k`, then
`f'(k_j(t)) = r(t) + δ` for every `j`, effective capital–labour ratios are equal across
countries, and each equals the unique positive solution `(f')⁻¹(r(t) + δ)`. (`f` strictly
concave, differentiable; the "small country" assumption is the price-taking at `r(t)`.) -/
theorem proposition_19_1 {ι : Type} {f : ℝ → ℝ} {δ r : ℝ} (hconc : StrictConcaveOn ℝ (Ioi 0) f)
    (hdiff : ∀ x, 0 < x → DifferentiableAt ℝ f x) {k : ι → ℝ} (hk : ∀ j, 0 < k j)
    (hfirm : ∀ j x, 0 < x → f x - (r + δ) * x ≤ f (k j) - (r + δ) * k j) :
    (∀ j, deriv f (k j) = r + δ) ∧ (∀ j j', k j = k j') ∧
      ∀ j x, 0 < x → deriv f x = r + δ → x = k j := by
  have hfoc : ∀ j, deriv f (k j) = r + δ := fun j =>
    (capitalFlows_firm_iff hconc.concaveOn hdiff (hk j)).1 (hfirm j)
  have hanti : StrictAntiOn (deriv f) (Ioi 0) :=
    hconc.strictAntiOn_deriv fun x hx => hdiff x hx
  have huniq : ∀ j x, 0 < x → deriv f x = r + δ → x = k j := fun j x hx h =>
    hanti.injOn hx (hk j) (h.trans (hfoc j).symm)
  exact ⟨hfoc, fun j j' => huniq j' (k j) (hk j) (hfoc j), huniq⟩

/-- Acemoglu, Exercise 19.1, MS p. 801: Proposition 19.1 (`proposition_19_1`). -/
theorem exercise_19_1 {ι : Type} {f : ℝ → ℝ} {δ r : ℝ} (hconc : StrictConcaveOn ℝ (Ioi 0) f)
    (hdiff : ∀ x, 0 < x → DifferentiableAt ℝ f x) {k : ι → ℝ} (hk : ∀ j, 0 < k j)
    (hfirm : ∀ j x, 0 < x → f x - (r + δ) * x ≤ f (k j) - (r + δ) * k j) :
    ∀ j j', k j = k j' :=
  (proposition_19_1 hconc hdiff hk hfirm).2.1

end CapitalFlowsFirms


section CapitalFlowsEquilibrium

/-- A function with zero derivative at every `t ≥ 0` is constant on `[0, ∞)`. -/
theorem capitalFlows_const_of_deriv_zero {Y : ℝ → ℝ} (h : ∀ t, 0 ≤ t → HasDerivAt Y 0 t) :
    ∀ t, 0 ≤ t → Y t = Y 0 := fun t ht =>
  constant_of_has_deriv_right_zero (fun s hs => (h s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (h s hs.1).hasDerivWithinAt) t (right_mem_Icc.mpr ht)

/-- A function constant on `[0, ∞)` with limit `L` at infinity equals `L` at `0`. -/
theorem capitalFlows_eq_of_const_tendsto {Y : ℝ → ℝ} {L : ℝ} (h : ∀ t, 0 ≤ t → Y t = Y 0)
    (hY : Tendsto Y atTop (𝓝 L)) : Y 0 = L := by
  have : Tendsto Y atTop (𝓝 (Y 0)) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht
                                  using (h t ht).symm)
  exact tendsto_nhds_unique this hY

variable {ι : Type} [Fintype ι] (f : ℝ → ℝ) (θ n g δ : ℝ) (ρ A w0 : ι → ℝ)

/-- Acemoglu, §19.1.1, MS pp. 752–755: a **world equilibrium with free financial flows**, in
first-order-condition form, for countries `j : ι` with labour-augmenting technology
`A_je^{gt}`, common population `L = e^{nt}`, CRRA utility (19.1) with discount rates `ρ_j`
(the book's case is `ρ_j = ρ`; Exercise 19.2 lets them differ), normalised capital `k_j`,
consumption `c_j`, net foreign assets `a_j`, net borrowing `b_j` and world interest rate `r`:
* `firm`: each country's firms take `r` as given and rent capital at `r + δ`, choosing `k_j > 0`
  to maximise `f(k) − (r + δ)k` (the "small country" price-taking);
* `capital`: (19.2) `k̇_j = f(k_j) − c_j + b_j − (n + g + δ)k_j`;
* `assets`: (19.4) `ȧ_j = (r − g − n)a_j − b_j`;
* `euler`: the household Euler equation `ċ_j/c_j = (r − ρ_j − θg)/θ`;
* `npg`: the no-Ponzi condition (19.5), `a_j(t)exp(−∫_0^t(r − g − n)) → 0`;
* `tvc`: the transversality condition on the capital the household owns, in the same form
  (with `npg` it is the household's TVC on its wealth `k_j + a_j`, `capitalFlows_household`);
* `clear`: world capital-market clearing (19.6), `Σ_j A_jb_j = 0`;
* `init`: initial normalised wealth `k_j(0) + a_j(0) = w₀_j` (capital moves at `t = 0`).
Household optimality given these conditions is `capitalFlows_household`. -/
structure capitalFlows_Equilibrium (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ) : Prop where
  rcont : Continuous r
  kpos : ∀ j t, 0 ≤ t → 0 < k j t
  firm : ∀ j t, 0 ≤ t → ∀ x, 0 < x → f x - (r t + δ) * x ≤ f (k j t) - (r t + δ) * k j t
  capital : ∀ j t, 0 ≤ t → HasDerivAt (k j) (f (k j t) - c j t + b j t - (n + g + δ) * k j t) t
  assets : ∀ j t, 0 ≤ t → HasDerivAt (a j) ((r t - g - n) * a j t - b j t) t
  cpos : ∀ j t, 0 ≤ t → 0 < c j t
  ccont : ∀ j, ContinuousOn (c j) (Ici 0)
  euler : ∀ j t, 0 ≤ t → HasDerivAt (c j) (c j t * ((r t - ρ j - θ * g) / θ)) t
  npg : ∀ j, Tendsto (fun t => household_discount (g + n) r t * a j t) atTop (𝓝 0)
  tvc : ∀ j, Tendsto (fun t => household_discount (g + n) r t * k j t) atTop (𝓝 0)
  clear : ∀ t, 0 ≤ t → ∑ j, A j * b j t = 0
  init : ∀ j, k j 0 + a j 0 = w0 j

/-- Acemoglu, §19.1.1, MS p. 755: a steady-state world equilibrium has constant normalised
capital and consumption (constant as functions; their values before `0` are immaterial). -/
def capitalFlows_Stationary (k c : ι → ℝ → ℝ) : Prop :=
  ∀ j t, k j t = k j 0 ∧ c j t = c j 0

variable {f θ n g δ ρ A w0}

/-- In a world equilibrium the world's net foreign asset position is zero at every date:
`Σ_j A_ja_j(t) = 0` (forced by the countries' no-Ponzi conditions and market clearing). -/
theorem capitalFlows_nfa_zero {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ ρ A w0 r k c a b) :
    ∀ t, 0 ≤ t → ∑ j, A j * a j t = 0 := by
  set X : ℝ → ℝ := fun t => ∑ j, A j * a j t with hX
  have hXd : ∀ t, 0 ≤ t → HasDerivAt X ((r t - g - n) * X t) t := by
    intro t ht
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (E.assets j t ht).const_mul (A j)
    have e : ∑ j, A j * ((r t - g - n) * a j t - b j t) =
        (r t - g - n) * X t - ∑ j, A j * b j t := by
      simp only [hX, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    convert h using 1
    rw [e, E.clear t ht, sub_zero]
  set Y : ℝ → ℝ := fun t => household_discount (g + n) r t * X t with hY
  have hYd : ∀ t, 0 ≤ t → HasDerivAt Y 0 t := fun t ht => by
    convert (household_discount_hasDerivAt E.rcont t).mul (hXd t ht) using 1
    ring
  have hlim : Tendsto Y atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => (E.npg j).const_mul (A j)
    simp only [mul_zero, Finset.sum_const_zero] at h
    refine h.congr fun t => ?_
    simp only [hY, hX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hY0 := capitalFlows_eq_of_const_tendsto (capitalFlows_const_of_deriv_zero hYd) hlim
  intro t ht
  have h := (capitalFlows_const_of_deriv_zero hYd t ht).trans hY0
  simp only [hY] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (household_discount_pos _ _ _).ne'
  · exact h

end CapitalFlowsEquilibrium


section CapitalFlowsSteadyState

variable {ι : Type} [Fintype ι] {f : ℝ → ℝ} {θ ρ n g δ : ℝ} {A w0 : ι → ℝ}

/-- `f` concave on `(0, ∞)` from the Cass primitives. -/
theorem capitalFlows_concave {U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) :
    ConcaveOn ℝ (Ioi 0) f :=
  P.f_conc.concaveOn.subset Ioi_subset_Ici_self (convex_Ioi 0)

/-- With a constant interest rate on `[0, ∞)`, the discount factor is exponential. -/
theorem capitalFlows_discount_const {r : ℝ → ℝ} {R n' : ℝ} (hr : ∀ t, 0 ≤ t → r t = R) {t : ℝ}
    (ht : 0 ≤ t) : household_discount n' r t = Real.exp (-(R - n') * t) := by
  rw [Acemoglu.EndogenousGrowth.ak_discount_congr (r' := fun _ => R) hr ht,
    Acemoglu.EndogenousGrowth.ak_discount_const]

/-- Acemoglu, **Proposition 19.2**, MS p. 755 (Exercise 19.2), corrected. Common discount rate
`ρ`, Assumption 4 (`ρ − n − (1 − θ)g > 0`, inside the Cass primitives `P` with
`(d, m) = (ρ − n − (1 − θ)g, n + g + δ)`). In every steady-state world equilibrium:
the world interest rate is `r = ρ + θg`; `k_j = k* = (f')⁻¹(ρ + δ + θg)` (the unique positive
solution) in every country; normalised net foreign assets are constant,
`a_j(t) = w₀_j − k*`, so `lim ȧ_j(t) = 0` (the book prints `lim Ȧ_j(t) = 0` for the *level*
`A_j(t)`, which is false: `proposition_19_2_printed_false`); net borrowing is the interest
`b_j = (r − g − n)a_j` and consumption `c_j = c* + (r − g − n)a_j`; the world's net foreign
assets are zero; and output per capita `A_je^{gt}f(k*)` grows at the rate `g`. The steady state
is therefore unique given the initial wealth distribution `w₀`; existence is
`proposition_19_2_exists`. -/
theorem proposition_19_2 [Nonempty ι] (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b)
    (hS : capitalFlows_Stationary k c) :
    (∀ t, 0 ≤ t → r t = ρ + θ * g) ∧
      (∃! x : ℝ, 0 < x ∧ deriv f x = ρ + δ + θ * g) ∧
      deriv f (cassSteady P) = ρ + δ + θ * g ∧
      (∀ j t, 0 ≤ t → k j t = cassSteady P) ∧
      (∀ j t, 0 ≤ t → a j t = w0 j - cassSteady P) ∧
      (∀ j t, 0 ≤ t → b j t = (ρ - n - (1 - θ) * g) * (w0 j - cassSteady P)) ∧
      (∀ j t, 0 ≤ t → c j t =
        cassSteadyConsumption P + (ρ - n - (1 - θ) * g) * (w0 j - cassSteady P)) ∧
      ∑ j, A j * (w0 j - cassSteady P) = 0 ∧
      (∀ j, Tendsto (deriv (a j)) atTop (𝓝 0)) ∧
      ∀ j t, HasDerivAt (fun s => A j * Real.exp (g * s) * f (cassSteady P))
        (g * (A j * Real.exp (g * t) * f (cassSteady P))) t := by
  set d := ρ - n - (1 - θ) * g with hd
  set m := n + g + δ with hm
  set ks := cassSteady P with hks
  have hdpos : 0 < d := P.d_pos
  have hspec := cassSteady_spec P
  have hdm : d + m = ρ + δ + θ * g := by rw [hd, hm]; ring
  -- the interest rate
  have hr : ∀ t, 0 ≤ t → r t = ρ + θ * g := by
    intro t ht
    obtain j0 : ι := Classical.arbitrary ι
    have hfun : c j0 = fun _ => c j0 0 := funext fun s => (hS j0 s).2
    have h := E.euler j0 t ht
    rw [hfun] at h
    have h0 := h.unique (hasDerivAt_const t (c j0 0))
    have hc0 := E.cpos j0 0 le_rfl
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hc0.ne'
    · rw [div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · linarith
      · exact absurd h1 hθ.ne'
  -- capital
  have hk : ∀ j t, 0 ≤ t → k j t = ks := by
    intro j t ht
    have h := (capitalFlows_firm_iff (capitalFlows_concave P) P.f_diff (E.kpos j t ht)).1
      (E.firm j t ht)
    rw [hr t ht, show ρ + θ * g + δ = d + m by rw [hdm]; ring] at h
    exact (cassSteady_eq P (E.kpos j t ht) h).symm
  -- net borrowing
  have hb : ∀ j t, 0 ≤ t → b j t = c j 0 - f ks + m * ks := by
    intro j t ht
    have hfun : k j = fun _ => k j 0 := funext fun s => (hS j s).1
    have h := E.capital j t ht
    rw [hfun] at h
    have h0 := h.unique (hasDerivAt_const t (k j 0))
    rw [(hS j t).2, hk j 0 le_rfl] at h0
    rw [← hm] at h0
    linarith
  -- assets
  have ha : ∀ j t, 0 ≤ t → a j t = (c j 0 - f ks + m * ks) / d := by
    intro j
    set abar := (c j 0 - f ks + m * ks) / d with habar
    set z : ℝ → ℝ := fun s => Real.exp (-d * s) * (a j s - abar) with hz
    have hzd : ∀ t, 0 ≤ t → HasDerivAt z 0 t := by
      intro t ht
      have he : HasDerivAt (fun s => Real.exp (-d * s)) (Real.exp (-d * t) * (-d)) t := by
        simpa using ((hasDerivAt_id' t).const_mul (-d)).exp
      convert he.mul ((E.assets j t ht).sub_const abar) using 1
      rw [hr t ht, hb j t ht, habar]
      field_simp
      rw [hd]
      ring
    have hzlim : Tendsto z atTop (𝓝 0) := by
      have h1 := E.npg j
      have h2 := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hdpos).const_mul abar
      rw [mul_zero] at h2
      have h3 := h1.sub h2
      rw [sub_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [hz]
      rw [capitalFlows_discount_const hr ht, show ρ + θ * g - (g + n) = d by rw [hd]; ring]
      ring
    have hz0 := capitalFlows_eq_of_const_tendsto (capitalFlows_const_of_deriv_zero hzd) hzlim
    intro t ht
    have h := (capitalFlows_const_of_deriv_zero hzd t ht).trans hz0
    simp only [hz] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · linarith
  have ha0 : ∀ j, a j 0 = w0 j - ks := fun j => by
    have := E.init j
    rw [hk j 0 le_rfl] at this
    linarith
  have habar : ∀ j, (c j 0 - f ks + m * ks) / d = w0 j - ks := fun j =>
    (ha j 0 le_rfl).symm.trans (ha0 j)
  have hcj : ∀ j, c j 0 = cassSteadyConsumption P + d * (w0 j - ks) := fun j => by
    have h := habar j
    rw [div_eq_iff hdpos.ne'] at h
    simp only [cassSteadyConsumption]
    rw [← hks]
    linear_combination h
  refine ⟨hr, ?_, by rw [hspec.2, hdm], hk, fun j t ht => (ha j t ht).trans (habar j),
    fun j t ht => ?_, fun j t ht => by rw [(hS j t).2, hcj j], ?_, fun j => ?_, fun j t => ?_⟩
  · have h := P.existsUnique_steady
    rwa [hdm] at h
  · rw [hb j t ht, hcj j]
    simp only [cassSteadyConsumption]
    rw [← hks, ← hd]
    ring
  · have h := capitalFlows_nfa_zero E 0 le_rfl
    simpa only [ha0] using h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hev : a j =ᶠ[𝓝 t] fun _ => w0 j - ks := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (ha j s (le_of_lt hs)).trans (habar j)
    rw [hev.deriv_eq, deriv_const]
  · have h := (((hasDerivAt_id' t).const_mul g).exp.const_mul (A j)).mul_const (f ks)
    convert h using 1
    simp
    ring

/-- Acemoglu, Proposition 19.2, MS p. 755, existence: for every distribution `a₀` of normalised
net foreign assets with zero world total `Σ_j A_ja₀_j = 0` and positive steady-state
consumption `c* + (ρ + θg − g − n)a₀_j > 0` in every country, the constant paths
`r = ρ + θg`, `k_j = k*`, `a_j = a₀_j`, `b_j = (ρ + θg − g − n)a₀_j` form a steady-state world
equilibrium (with initial wealth `k* + a₀_j`). -/
theorem proposition_19_2_exists (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {a0 : ι → ℝ} (hnfa : ∑ j, A j * a0 j = 0)
    (hc : ∀ j, 0 < cassSteadyConsumption P + (ρ - n - (1 - θ) * g) * a0 j) :
    capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A (fun j => cassSteady P + a0 j)
        (fun _ => ρ + θ * g) (fun _ _ => cassSteady P)
        (fun j _ => cassSteadyConsumption P + (ρ - n - (1 - θ) * g) * a0 j) (fun j _ => a0 j)
        (fun j _ => (ρ - n - (1 - θ) * g) * a0 j) ∧
      capitalFlows_Stationary (ι := ι) (fun _ _ => cassSteady P)
        (fun j _ => cassSteadyConsumption P + (ρ - n - (1 - θ) * g) * a0 j) := by
  have hspec := cassSteady_spec P
  have hdpos : 0 < ρ - n - (1 - θ) * g := P.d_pos
  have hdisc : ∀ t, 0 ≤ t → household_discount (g + n) (fun _ => ρ + θ * g) t =
      Real.exp (-(ρ - n - (1 - θ) * g) * t) := fun t ht => by
    rw [capitalFlows_discount_const (fun _ _ => rfl) ht]
    ring_nf
  have hlim : ∀ x : ℝ, Tendsto (fun t => household_discount (g + n) (fun _ => ρ + θ * g) t * x)
      atTop (𝓝 0) := fun x => by
    have h := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hdpos).mul_const x
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hdisc t ht]
  refine ⟨⟨continuous_const, fun _ _ _ => hspec.1, fun j t _ => ?_, fun j t _ => ?_,
    fun j t _ => ?_, fun j t _ => hc j, fun j => continuousOn_const, fun j t _ => ?_,
    fun j => hlim _, fun j => hlim _, fun t _ => ?_, fun j => rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  · exact (capitalFlows_firm_iff (capitalFlows_concave P) P.f_diff hspec.1).2
      (by rw [hspec.2]; ring)
  · convert hasDerivAt_const t (cassSteady P) using 1
    simp only [cassSteadyConsumption]
    ring
  · convert hasDerivAt_const t (a0 j) using 1
    ring
  · convert hasDerivAt_const t (cassSteadyConsumption P + (ρ - n - (1 - θ) * g) * a0 j)
      using 1
    field_simp
    ring
  · rw [show ∑ j, A j * ((ρ - n - (1 - θ) * g) * a0 j) =
        (ρ - n - (1 - θ) * g) * ∑ j, A j * a0 j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hnfa, mul_zero]

/-- Acemoglu, Proposition 19.2, MS p. 755: the printed conclusion `lim_{t→∞} Ȧ_j(t) = 0`, for the
level of net foreign assets `A_j(t) = a_j(t)A_je^{gt}L(t)`, is **false** whenever `g + n > 0`:
in a two-country world (`A_1 = A_2 = 1`) with positions `±ε`, `ε = c*/(2(ρ + θg − g − n))`,
the steady state of `proposition_19_2_exists` has `Ȧ_1(t) = ε(g + n)e^{(g+n)t} ≥ ε(g + n) > 0`.
The corrected statement (normalised assets, `lim ȧ_j = 0`) is part of `proposition_19_2`. -/
theorem proposition_19_2_printed_false (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hgn : 0 < g + n) :
    ¬ ∀ (w0 : Fin 2 → ℝ) (r : ℝ → ℝ) (k c a b : Fin 2 → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) (fun _ => 1) w0 r k c a b →
      capitalFlows_Stationary k c → ∀ j, Tendsto
        (deriv fun s => a j s * (1 * Real.exp (g * s) * Real.exp (n * s))) atTop (𝓝 0) := by
  intro h
  have hdpos : 0 < ρ - n - (1 - θ) * g := P.d_pos
  have hcs := cassSteadyConsumption_pos P
  set ε := cassSteadyConsumption P / (2 * (ρ - n - (1 - θ) * g)) with hε
  have hεpos : 0 < ε := by positivity
  have hdε : (ρ - n - (1 - θ) * g) * ε = cassSteadyConsumption P / 2 := by
    rw [hε]; field_simp
  have hnfa : ∑ j : Fin 2, (fun _ => (1 : ℝ)) j * (![ε, -ε] : Fin 2 → ℝ) j = 0 := by
    simp [Fin.sum_univ_two]
  have hc : ∀ j : Fin 2, 0 < cassSteadyConsumption P +
      (ρ - n - (1 - θ) * g) * (![ε, -ε] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hdε]; linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_neg, hdε]; linarith
  obtain ⟨E, S⟩ := proposition_19_2_exists hθ P hnfa hc
  have hlim := h _ _ _ _ _ _ E S 0
  have hderiv : ∀ t, deriv (fun s => (fun (j : Fin 2) (_ : ℝ) => (![ε, -ε] : Fin 2 → ℝ) j) 0 s *
      (1 * Real.exp (g * s) * Real.exp (n * s))) t =
      ε * ((g + n) * (1 * Real.exp (g * t) * Real.exp (n * t))) := fun t =>
    ((capitalFlows_scale_hasDerivAt 1 g n t).const_mul ε).deriv
  have hev : ∀ᶠ t in atTop, ε * (g + n) ≤ deriv (fun s =>
      (fun (j : Fin 2) (_ : ℝ) => (![ε, -ε] : Fin 2 → ℝ) j) 0 s *
      (1 * Real.exp (g * s) * Real.exp (n * s))) t := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hderiv t, one_mul, ← Real.exp_add, ← add_mul]
    have h1 : 1 ≤ Real.exp ((g + n) * t) := Real.one_le_exp (by positivity)
    have h2 : 0 < ε * (g + n) := by positivity
    nlinarith
  have := ge_of_tendsto hlim hev
  have h2 : 0 < ε * (g + n) := by positivity
  linarith

/-- Non-vacuity of `proposition_19_2_printed_false`: `f(k) = k^{1/2}`, `θ = 2`, `ρ = 1`, `n = 0`,
`g = 1`, `δ = 0` (Assumption 4: `ρ − n − (1 − θ)g = 2 > 0`). The printed `lim Ȧ_j = 0` fails. -/
theorem proposition_19_2_printed_false_instance :
    ¬ ∀ (w0 : Fin 2 → ℝ) (r : ℝ → ℝ) (k c a b : Fin 2 → ℝ → ℝ),
      capitalFlows_Equilibrium (fun x : ℝ => x ^ (1 / 2 : ℝ)) 2 0 1 0 (fun _ => 1) (fun _ => 1) w0
        r k c a b →
      capitalFlows_Stationary k c → ∀ j, Tendsto
        (deriv fun s => a j s * (1 * Real.exp (1 * s) * Real.exp (0 * s))) atTop (𝓝 0) := by
  have P0 := (proposition_8_4_hypotheses_cobbDouglas_crra (α := 1 / 2) (θ := 2) (ρ := 3) (n := 1)
    (δ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1
  have e1 : (3 : ℝ) - 1 = 1 - 0 - (1 - 2) * 1 := by norm_num
  have e2 : (1 : ℝ) + 0 = 0 + 1 + 0 := by norm_num
  rw [e1, e2] at P0
  exact proposition_19_2_printed_false (by norm_num) P0 (by norm_num)

/-- Acemoglu, Proposition 19.2, MS p. 755, a missing hypothesis: a steady state from initial
wealth `w₀` requires every country to be solvent, `c* + (ρ + θg − g − n)(w₀_j − k*) > 0`;
otherwise there is no steady-state world equilibrium (the book's "there exists a unique
steady-state world equilibrium" omits this). -/
theorem proposition_19_2_needs_solvency [Nonempty ι] (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {j : ι}
    (hj : cassSteadyConsumption P + (ρ - n - (1 - θ) * g) * (w0 j - cassSteady P) ≤ 0) :
    ¬ ∃ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b ∧
        capitalFlows_Stationary k c := by
  rintro ⟨r, k, c, a, b, E, S⟩
  have h := (proposition_19_2 hθ P E S).2.2.2.2.2.2.1 j 0 le_rfl
  have := E.cpos j 0 le_rfl
  linarith

/-- Acemoglu, Exercise 19.2 (first sentence), MS p. 801: Proposition 19.2 (`proposition_19_2`,
`proposition_19_2_exists`). -/
theorem exercise_19_2 [Nonempty ι] (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b)
    (hS : capitalFlows_Stationary k c) :
    (∀ t, 0 ≤ t → r t = ρ + θ * g) ∧ (∀ j t, 0 ≤ t → k j t = cassSteady P) ∧
      ∀ j, Tendsto (deriv (a j)) atTop (𝓝 0) :=
  let h := proposition_19_2 hθ P E hS
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

/-- Acemoglu, **Proposition 19.4**, MS p. 758 (Exercise 19.7). Countries differ only in their
productivities `A_j > 0`. With no initial foreign assets (initial wealth `w₀_j = k*`):
1. the constant paths `r = ρ + θg`, `k_j = k*`, `c_j = c*`, `a_j = b_j = 0` are a steady-state
   world equilibrium;
2. it is the only one: in every steady state from `w₀ = k*`, `k_j = k*`, `a_j = 0` and `b_j = 0`
   (no capital flows);
3. effective capital–labour ratios are equal, but capital per worker `A_je^{gt}k*` differs
   across countries in proportion to `A_j`.
That initial foreign assets are zero is needed: `proposition_19_4_needs_zero_assets`. -/
theorem proposition_19_4 [Nonempty ι] (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) :
    (capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A (fun _ => cassSteady P)
        (fun _ => ρ + θ * g) (fun _ _ => cassSteady P) (fun _ _ => cassSteadyConsumption P)
        (fun _ _ => 0) (fun _ _ => 0) ∧
      capitalFlows_Stationary (ι := ι) (fun _ _ => cassSteady P)
        (fun _ _ => cassSteadyConsumption P)) ∧
    (∀ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A (fun _ => cassSteady P) r k c a b →
      capitalFlows_Stationary k c →
      ∀ j t, 0 ≤ t → k j t = cassSteady P ∧ a j t = 0 ∧ b j t = 0) ∧
    ∀ j j' t, A j * Real.exp (g * t) * cassSteady P / (A j' * Real.exp (g * t) * cassSteady P) =
      A j / A j' := by
  have hks := (cassSteady_spec P).1
  refine ⟨?_, fun r k c a b E S j t ht => ?_, fun j j' t => ?_⟩
  · have h := proposition_19_2_exists (A := A) hθ P (a0 := fun _ => 0) (by simp)
      (fun j => by simpa using cassSteadyConsumption_pos P)
    simpa using h
  · have h := proposition_19_2 hθ P E S
    refine ⟨h.2.2.2.1 j t ht, ?_, ?_⟩
    · rw [h.2.2.2.2.1 j t ht, sub_self]
    · rw [h.2.2.2.2.2.1 j t ht, sub_self, mul_zero]
  · have := hA j'
    have he := Real.exp_pos (g * t)
    rw [mul_div_mul_right _ _ hks.ne', mul_div_mul_right _ _ he.ne']

/-- Acemoglu, Proposition 19.4, MS p. 758, a missing hypothesis: "no capital flows" requires
zero initial foreign assets. In every steady state, a country with `w₀_j ≠ k*` (net foreign
assets `a_j = w₀_j − k* ≠ 0`) has net borrowing `b_j = (ρ + θg − g − n)a_j ≠ 0` at every date
(its level `B_j` grows at `g + n`). -/
theorem proposition_19_4_needs_zero_assets [Nonempty ι] (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b)
    (hS : capitalFlows_Stationary k c) {j : ι} (hj : w0 j ≠ cassSteady P) :
    ∀ t, 0 ≤ t → b j t ≠ 0 := by
  intro t ht
  rw [(proposition_19_2 hθ P E hS).2.2.2.2.2.1 j t ht]
  exact mul_ne_zero P.d_pos.ne' (sub_ne_zero.mpr hj)

/-- Acemoglu, Exercise 19.7, MS p. 802: Proposition 19.4 (`proposition_19_4`). -/
theorem exercise_19_7 [Nonempty ι] (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ)
    (E : capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A (fun _ => cassSteady P) r k c a b)
    (hS : capitalFlows_Stationary k c) :
    ∀ j t, 0 ≤ t → k j t = cassSteady P ∧ a j t = 0 ∧ b j t = 0 := by
  intro j t ht
  have h := proposition_19_2 hθ P E hS
  refine ⟨h.2.2.2.1 j t ht, ?_, ?_⟩
  · rw [h.2.2.2.2.1 j t ht, sub_self]
  · rw [h.2.2.2.2.2.1 j t ht, sub_self, mul_zero]

end CapitalFlowsSteadyState


section CapitalFlowsForcedLimit

/-- One half of `capitalFlows_forced_limit`. -/
theorem capitalFlows_forced_upper {z β e D : ℝ → ℝ} {βs : ℝ} (hβs : 0 < βs)
    (hβ : Tendsto β atTop (𝓝 βs)) (he : Tendsto e atTop (𝓝 0))
    (hz : ∀ t, 0 < t → HasDerivAt z (β t * z t + e t) t)
    (hD : ∀ t, 0 < t → HasDerivAt D (-(β t * D t)) t) (hDpos : ∀ t, 0 < t → 0 < D t)
    (hzD : Tendsto (fun t => z t * D t) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, z t < ε := by
  set η := ε * βs / 4 with hη
  have hηpos : 0 < η := by positivity
  have hev : ∀ᶠ t in atTop, βs / 2 ≤ β t ∧ |e t| ≤ η ∧ 1 ≤ t :=
    ((hβ.eventually (le_mem_nhds (by linarith : βs / 2 < βs))).and
      ((he.eventually (Metric.closedBall_mem_nhds 0 hηpos)).and (eventually_ge_atTop 1))).mono
      fun t ⟨h1, h2, h3⟩ => ⟨h1, by simpa [Real.dist_eq] using h2, h3⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨t1, ht1z, ht1T⟩ := (hcon.and_eventually (eventually_ge_atTop (max T 1))).exists
  replace ht1z := not_lt.mp ht1z
  have ht1pos : 0 < t1 := by linarith [le_max_right T 1]
  have ht1T' : T ≤ t1 := le_trans (le_max_left T 1) ht1T
  set h : ℝ → ℝ := fun t => (z t - ε / 2) * D t with hh
  have hhd : ∀ t, t1 ≤ t → HasDerivAt h (D t * (e t + ε / 2 * β t)) t := fun t ht => by
    convert ((hz t (by linarith)).sub_const (ε / 2)).mul (hD t (by linarith)) using 1
    ring
  have hmono : MonotoneOn h (Ici t1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t1)
      (fun t ht => (hhd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hhd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have htT : T ≤ t := le_trans ht1T' (le_of_lt ht)
    obtain ⟨hb, he', -⟩ := hT t htT
    have hDt := hDpos t (lt_trans ht1pos (mem_Ioi.mp ht))
    have h1 : -η ≤ e t := (abs_le.mp he').1
    have h2 : ε / 2 * (βs / 2) ≤ ε / 2 * β t := mul_le_mul_of_nonneg_left hb (by positivity)
    have h3 : 0 ≤ e t + ε / 2 * β t := by rw [hη] at h1; nlinarith
    positivity
  have hh1 : 0 < h t1 := by
    simp only [hh]
    have := hDpos t1 ht1pos
    have : 0 < z t1 - ε / 2 := by linarith
    positivity
  have hlt : ∀ᶠ t in atTop, z t * D t < h t1 := hzD.eventually (gt_mem_nhds hh1)
  obtain ⟨t, ht, ht'⟩ := (hlt.and (eventually_ge_atTop t1)).exists
  have hge := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht') ht'
  have hDt := hDpos t (by linarith)
  simp only [hh] at hge
  have : (z t - ε / 2) * D t ≤ z t * D t := by nlinarith
  simp only [hh] at ht
  linarith

/-- **Forced limit of an unstable linear equation.** If `ż = βz + e` with `β(t) → β* > 0` and
`e(t) → 0`, and `zD → 0` for a positive discount factor `Ḋ = −βD`, then `z(t) → 0`. (Used for
the convergence of net foreign assets in Proposition 19.3 and of country capital stocks in
Proposition 19.8; the transversality condition selects the stable solution.) -/
theorem capitalFlows_forced_limit {z β e D : ℝ → ℝ} {βs : ℝ} (hβs : 0 < βs)
    (hβ : Tendsto β atTop (𝓝 βs)) (he : Tendsto e atTop (𝓝 0))
    (hz : ∀ t, 0 < t → HasDerivAt z (β t * z t + e t) t)
    (hD : ∀ t, 0 < t → HasDerivAt D (-(β t * D t)) t) (hDpos : ∀ t, 0 < t → 0 < D t)
    (hzD : Tendsto (fun t => z t * D t) atTop (𝓝 0)) : Tendsto z atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := capitalFlows_forced_upper hβs hβ he hz hD hDpos hzD hε
  have h2 := capitalFlows_forced_upper (z := fun t => -z t) (e := fun t => -e t) hβs hβ
    (by simpa using he.neg) (fun t ht => by convert (hz t ht).neg using 1; ring) hD hDpos
    (by simpa [neg_mul] using hzD.neg) hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨ha, hb⟩ := hN t ht
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith, ha⟩

end CapitalFlowsForcedLimit

section CapitalFlowsWorld

variable {ι : Type} [Fintype ι] {f : ℝ → ℝ} {θ ρ n g δ : ℝ} {A w0 : ι → ℝ}

/-- The effective-labour-weighted world average `Σ_j A_jx_j(t)/Σ_j A_j` of normalised
variables (world capital or consumption per effective worker). -/
noncomputable def capitalFlows_average (A : ι → ℝ) (x : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ j, A j * x j t) / ∑ j, A j

theorem capitalFlows_average_hasDerivAt {x : ι → ℝ → ℝ} {x' : ι → ℝ} {t : ℝ}
    (h : ∀ j, HasDerivAt (x j) (x' j) t) :
    HasDerivAt (capitalFlows_average A x) ((∑ j, A j * x' j) / ∑ j, A j) t :=
  (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h j).const_mul (A j)).div_const _

/-- `t ↦ x(t)^{−θ}` along `ẋ = xβ` has derivative `−θβx^{−θ}`. -/
theorem capitalFlows_marginal_hasDerivAt {x : ℝ → ℝ} {β θ t : ℝ} (hx : 0 < x t)
    (h : HasDerivAt x (x t * β) t) :
    HasDerivAt (fun s => x s ^ (-θ)) (-(θ * β) * x t ^ (-θ)) t := by
  have h1 : HasDerivAt (fun s => x s ^ (-θ)) (-θ * x t ^ (-θ - 1) * (x t * β)) t :=
    (Real.hasDerivAt_rpow_const (p := -θ) (Or.inl hx.ne')).comp t h
  convert h1 using 1
  rw [Real.rpow_sub_one hx.ne']
  field_simp

/-- Acemoglu, §19.1.1, MS p. 755: **each country's plan is optimal for its household.** In a
world equilibrium (`0 < θ ≠ 1`), country `j`'s consumption and wealth `k_j + a_j` (domestic
capital plus net foreign assets) maximise the normalised CRRA objective (the detrended (19.1),
discount `ρ_j − n − (1 − θ)g`) subject to `ω̇ = (r − g − n)ω + w_j − c` with wage
`w_j = f(k_j) − (r + δ)k_j` and the no-Ponzi condition: Chapter 8's sufficiency theorem
`household_sufficiency`. -/
theorem capitalFlows_household (hθ : 0 < θ) (hθ1 : θ ≠ 1) {ρ : ι → ℝ} {r : ℝ → ℝ}
    {k c a b : ι → ℝ → ℝ} (E : capitalFlows_Equilibrium f θ n g δ ρ A w0 r k c a b) (j : ι) :
    HouseholdOptimal (ρ j + θ * g) (g + n) (AKMM.ContinuousTime.crraUtility θ) r
      (fun t => f (k j t) - (r t + δ) * k j t) (w0 j) (fun t => k j t + a j t) (c j) := by
  have hconc : ConcaveOn ℝ (Ioi 0) (AKMM.ContinuousTime.crraUtility θ) :=
    (Acemoglu.EndogenousGrowth.ak_crra_strictConcaveOn hθ hθ1).concaveOn
  have hu : ∀ y, 0 < y → HasDerivAt (AKMM.ContinuousTime.crraUtility θ) (y ^ (-θ)) y :=
    fun y hy => Acemoglu.EndogenousGrowth.ak_crra_hasDerivAt hθ1 hy
  have h812 : ∀ t, 0 ≤ t → HasDerivAt (fun s => c j s ^ (-θ))
      (-(r t - (ρ j + θ * g)) * c j t ^ (-θ)) t := fun t ht => by
    convert capitalFlows_marginal_hasDerivAt (θ := θ) (E.cpos j t ht) (E.euler j t ht) using 1
    field_simp
    ring
  have hμ0 : 0 < c j 0 ^ (-θ) := Real.rpow_pos_of_pos (E.cpos j 0 le_rfl) _
  have htvc := (household_tvc_iff_strict_npg (ρ := ρ j + θ * g) (n := g + n)
    (a := fun t => k j t + a j t) E.rcont h812 hμ0).2
    (by simpa [mul_add, add_comm] using (E.tvc j).add (E.npg j))
  refine (household_sufficiency E.rcont hconc hu (fun y hy => Real.rpow_pos_of_pos hy _)
    (E.init j) (E.cpos j) (E.ccont j) (fun t ht => ?_) (fun t _ => rfl) h812 htvc).2
  convert (E.capital j t ht).add (E.assets j t ht) using 1
  ring

/-- Under the Cass primitives, every country uses the world average effective capital–labour
ratio at every date (Proposition 19.1 and `A_j > 0`). -/
theorem capitalFlows_common [Nonempty ι] {U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    (hA : ∀ j, 0 < A j) {ρ : ι → ℝ} {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ ρ A w0 r k c a b) :
    ∀ j t, 0 ≤ t → k j t = capitalFlows_average A k t := by
  intro j t ht
  have hsum : 0 < ∑ i, A i := Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty
  have heq := (proposition_19_1 (P.f_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)) P.f_diff
    (k := fun i => k i t) (fun i => E.kpos i t ht) (fun i => E.firm i t ht)).2.1
  rw [capitalFlows_average, eq_div_iff hsum.ne', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [heq j i]; ring

/-- Acemoglu, §19.1.1, MS p. 756, and Exercise 19.3 (2): **the integrated world is one Ramsey
economy.** With a common discount rate `ρ`, `0 < θ ≠ 1` and the Cass primitives `P`
(`(d, m) = (ρ − n − (1 − θ)g, n + g + δ)`), the world averages `k = Σ A_jk_j/ΣA_j`,
`c = Σ A_jc_j/ΣA_j` solve the Ramsey system `k̇ = f(k) − c − (n + g + δ)k`,
`ċ/c = (f'(k) − δ − ρ − θg)/θ` (`AKMM.ContinuousTime.ramseyPhaseSolution`), with positive
capital, the transversality condition, `r = f'(k) − δ`, and the world Euler equation. -/
theorem capitalFlows_world [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b) :
    AKMM.ContinuousTime.ramseyPhaseSolution f (AKMM.ContinuousTime.crraUtility θ)
        (ρ - n - (1 - θ) * g) (n + g + δ) (capitalFlows_average A k) (capitalFlows_average A c)
        (fun t => Real.exp (-(ρ - n - (1 - θ) * g) * t) * capitalFlows_average A c t ^ (-θ)) ∧
      (∀ t, 0 ≤ t → 0 < capitalFlows_average A k t) ∧
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
        deriv (AKMM.ContinuousTime.crraUtility θ) (capitalFlows_average A c T) *
        capitalFlows_average A k T) atTop (𝓝 0) ∧
      (∀ t, 0 ≤ t → r t = deriv f (capitalFlows_average A k t) - δ) ∧
      ∀ t, 0 ≤ t → HasDerivAt (capitalFlows_average A c)
        (capitalFlows_average A c t * ((r t - ρ - θ * g) / θ)) t := by
  have hsum : 0 < ∑ i, A i := Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty
  have hcom := capitalFlows_common P hA E
  obtain j0 : ι := Classical.arbitrary ι
  have hKpos : ∀ t, 0 ≤ t → 0 < capitalFlows_average A k t := fun t ht =>
    (hcom j0 t ht) ▸ E.kpos j0 t ht
  have hCpos : ∀ t, 0 ≤ t → 0 < capitalFlows_average A c t := fun t ht =>
    div_pos (Finset.sum_pos (fun i _ => mul_pos (hA i) (E.cpos i t ht)) Finset.univ_nonempty)
      hsum
  have hr : ∀ t, 0 ≤ t → r t = deriv f (capitalFlows_average A k t) - δ := fun t ht => by
    have h := (capitalFlows_firm_iff (capitalFlows_concave P) P.f_diff (E.kpos j0 t ht)).1
      (E.firm j0 t ht)
    rw [hcom j0 t ht] at h
    linarith
  have hCd : ∀ t, 0 ≤ t → HasDerivAt (capitalFlows_average A c)
      (capitalFlows_average A c t * ((r t - ρ - θ * g) / θ)) t := fun t ht => by
    convert capitalFlows_average_hasDerivAt (A := A) fun j => E.euler j t ht using 1
    simp only [capitalFlows_average]
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hKd : ∀ t, 0 ≤ t → HasDerivAt (capitalFlows_average A k)
      (f (capitalFlows_average A k t) - (n + g + δ) * capitalFlows_average A k t -
        capitalFlows_average A c t) t := fun t ht => by
    convert capitalFlows_average_hasDerivAt (A := A) fun j => E.capital j t ht using 1
    set K := capitalFlows_average A k t
    have e : ∑ j, A j * (f (k j t) - c j t + b j t - (n + g + δ) * k j t) =
        (∑ j, A j) * (f K - (n + g + δ) * K) - ∑ j, A j * c j t + ∑ j, A j * b j t := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hcom j t ht]; ring
    rw [e, E.clear t ht, add_zero, capitalFlows_average]
    field_simp
  have hμ : ∀ t, 0 ≤ t → HasDerivAt
      (fun t => Real.exp (-(ρ - n - (1 - θ) * g) * t) * capitalFlows_average A c t ^ (-θ))
      (-((Real.exp (-(ρ - n - (1 - θ) * g) * t) * capitalFlows_average A c t ^ (-θ)) *
        (deriv f (capitalFlows_average A k t) - (n + g + δ)))) t := fun t ht => by
    have he : HasDerivAt (fun s => Real.exp (-(ρ - n - (1 - θ) * g) * s))
        (Real.exp (-(ρ - n - (1 - θ) * g) * t) * (-(ρ - n - (1 - θ) * g))) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-(ρ - n - (1 - θ) * g))).exp
    convert he.mul (capitalFlows_marginal_hasDerivAt (θ := θ) (hCpos t ht) (hCd t ht)) using 1
    rw [show deriv f (capitalFlows_average A k t) = r t + δ by rw [hr t ht]; ring]
    field_simp
    ring
  have h812 : ∀ t, 0 ≤ t → HasDerivAt (fun s => capitalFlows_average A c s ^ (-θ))
      (-(r t - (ρ + θ * g)) * capitalFlows_average A c t ^ (-θ)) t := fun t ht => by
    convert capitalFlows_marginal_hasDerivAt (θ := θ) (hCpos t ht) (hCd t ht) using 1
    field_simp
    ring
  have hμ0 : 0 < capitalFlows_average A c 0 ^ (-θ) := Real.rpow_pos_of_pos (hCpos 0 le_rfl) _
  have hdK : Tendsto (fun t => household_discount (g + n) r t * capitalFlows_average A k t)
      atTop (𝓝 0) := by
    have h := (tendsto_finsetSum (Finset.univ : Finset ι) fun j _ =>
      (E.tvc j).const_mul (A j)).div_const (∑ i, A i)
    simp only [mul_zero, Finset.sum_const_zero, zero_div] at h
    refine h.congr fun t => ?_
    simp only [capitalFlows_average, Finset.mul_sum, mul_div_assoc']
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have htvc := (household_tvc_iff_strict_npg (ρ := ρ + θ * g) (n := g + n)
    (a := capitalFlows_average A k) E.rcont h812 hμ0).2 hdK
  refine ⟨⟨hCpos, fun t ht => ?_, hKd, fun t ht => ?_, hμ⟩, hKpos, ?_, hr, hCd⟩
  · exact (hCd t ht).continuousAt.continuousWithinAt
  · rw [((AKMM.ContinuousTime.continuousHamiltonian_crra_derivs hθ1 (hCpos t ht)).1).deriv]
  · refine htvc.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [((AKMM.ContinuousTime.continuousHamiltonian_crra_derivs hθ1 (hCpos t ht)).1).deriv]
    ring_nf

/-- Solutions of the common Euler equation `ẋ = x(r − ρ − θg)/θ` keep constant ratios. -/
theorem capitalFlows_euler_ratio {r x y : ℝ → ℝ} {ρ θ g : ℝ} (hr : Continuous r)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (x t * ((r t - ρ - θ * g) / θ)) t)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (y t * ((r t - ρ - θ * g) / θ)) t) (hy0 : 0 < y 0) :
    ∀ t, 0 ≤ t → x t = x 0 / y 0 * y t := by
  intro t ht
  have hb : Continuous fun s => (r s - ρ - θ * g) / θ :=
    ((hr.sub continuous_const).sub continuous_const).div_const _
  have h1 := household_linear_ode hb (y := x) (fun s hs => by
    simpa only [mul_comm] using hx s hs) ht
  have h2 := household_linear_ode hb (y := y) (fun s hs => by
    simpa only [mul_comm] using hy s hs) ht
  rw [h1, h2]
  field_simp

/-- Acemoglu, **Proposition 19.3**, MS p. 756 (Exercise 19.3 (1), (2), (4)). Common discount
rate `ρ`, `0 < θ ≠ 1`, the Cass primitives `P` (Assumption 4 included), `A_j > 0`. In every
world equilibrium with free capital flows:
1. the world starts from `k(0) = Σ_j A_jw₀_j/Σ_j A_j` and every country uses the same effective
   capital–labour ratio at every date (`k_j/k_{j'} = 1`);
2. consumption ratios are constant, `c_j(t) = (c_j(0)/c_{j'}(0))c_{j'}(t)`;
3. net borrowing finances the gap to world average consumption, `b_j = c_j − c̄` (`t > 0`);
4. the path converges to the steady state of Proposition 19.2: `r → ρ + θg`, `k_j → k*`,
   `c_j → (c_j(0)/c̄(0))c*`, and normalised net foreign assets converge,
   `a_j → (c_j(0)/c̄(0) − 1)c*/(ρ + θg − g − n)`;
5. the equilibrium is unique: any equilibrium from the same initial wealth has the same
   interest rate, capital, consumption and foreign assets on `[0, ∞)`.
The world average is the Ramsey saddle path (`capitalFlows_world`, Chapter 8's
`proposition_8_7`). Existence of the equilibrium path is not formalised (see the notes). -/
theorem proposition_19_3 [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b) :
    capitalFlows_average A k 0 = (∑ j, A j * w0 j) / ∑ j, A j ∧
      (∀ j j' t, 0 ≤ t → k j t = k j' t) ∧
      (∀ j j' t, 0 ≤ t → c j t = c j 0 / c j' 0 * c j' t) ∧
      (∀ j t, 0 < t → b j t = c j t - capitalFlows_average A c t) ∧
      Tendsto r atTop (𝓝 (ρ + θ * g)) ∧
      (∀ j, Tendsto (k j) atTop (𝓝 (cassSteady P))) ∧
      (∀ j, Tendsto (c j) atTop
        (𝓝 (c j 0 / capitalFlows_average A c 0 * cassSteadyConsumption P))) ∧
      (∀ j, Tendsto (a j) atTop (𝓝 ((c j 0 / capitalFlows_average A c 0 - 1) *
        cassSteadyConsumption P / (ρ - n - (1 - θ) * g)))) ∧
      ∀ (r' : ℝ → ℝ) (k' c' a' b' : ι → ℝ → ℝ),
        capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r' k' c' a' b' →
        ∀ j t, 0 ≤ t → r' t = r t ∧ k' j t = k j t ∧ c' j t = c j t ∧ a' j t = a j t := by
  have hsum : 0 < ∑ i, A i := Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty
  have hspec := cassSteady_spec P
  have hdpos : 0 < ρ - n - (1 - θ) * g := P.d_pos
  -- the initial world capital stock, for any equilibrium from `w0`
  have hk0 : ∀ {r' : ℝ → ℝ} {k' c' a' b' : ι → ℝ → ℝ},
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r' k' c' a' b' →
      capitalFlows_average A k' 0 = (∑ j, A j * w0 j) / ∑ j, A j := by
    intro r' k' c' a' b' E'
    have h := capitalFlows_nfa_zero E' 0 le_rfl
    have e : ∑ j, A j * w0 j = ∑ j, A j * k' j 0 + ∑ j, A j * a' j 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← E'.init j]; ring
    rw [capitalFlows_average, e, h, add_zero]
  have hcom := capitalFlows_common P hA E
  obtain ⟨hsol, hKpos, htvc, hr, hCd⟩ := capitalFlows_world hθ hθ1 P hA E
  obtain ⟨ks, cs, μs, h0, -, -, -, -, hlimk, hlimc, -, -, -, huniq⟩ :=
    proposition_8_7 hθ hθ1 P (hKpos 0 le_rfl)
  have hsame := huniq _ _ _ hsol hKpos rfl (Or.inl htvc)
  have hK : Tendsto (capitalFlows_average A k) atTop (𝓝 (cassSteady P)) :=
    hlimk.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (hsame t ht).1.symm)
  have hC : Tendsto (capitalFlows_average A c) atTop (𝓝 (cassSteadyConsumption P)) :=
    hlimc.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (hsame t ht).2.symm)
  have hrlim : Tendsto r atTop (𝓝 (ρ + θ * g)) := by
    have h := ((P.f_prime_cont.continuousAt (Ioi_mem_nhds hspec.1)).tendsto.comp hK).sub_const δ
    rw [hspec.2, show ρ - n - (1 - θ) * g + (n + g + δ) - δ = ρ + θ * g by ring] at h
    exact h.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht
                       using (hr t ht).symm)
  have hkj : ∀ j, Tendsto (k j) atTop (𝓝 (cassSteady P)) := fun j =>
    hK.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (hcom j t ht).symm)
  have hC0 : 0 < capitalFlows_average A c 0 := hsol.1 0 le_rfl
  have hcC : ∀ j t, 0 ≤ t → c j t = c j 0 / capitalFlows_average A c 0 *
      capitalFlows_average A c t := fun j =>
    capitalFlows_euler_ratio E.rcont (E.euler j) hCd hC0
  have hcj : ∀ j, Tendsto (c j) atTop
      (𝓝 (c j 0 / capitalFlows_average A c 0 * cassSteadyConsumption P)) := fun j =>
    (hC.const_mul _).congr' (by filter_upwards [eventually_ge_atTop 0] with t ht
                                 using (hcC j t ht).symm)
  have hb : ∀ j t, 0 < t → b j t = c j t - capitalFlows_average A c t := by
    intro j t ht
    have hev : k j =ᶠ[𝓝 t] capitalFlows_average A k := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hcom j s (le_of_lt hs)
    have h1 := (hsol.2.2.1 t ht.le).congr_of_eventuallyEq hev
    have h2 := h1.unique (E.capital j t ht.le)
    rw [hcom j t ht.le] at h2
    linarith
  refine ⟨hk0 E, fun j j' t ht => (hcom j t ht).trans (hcom j' t ht).symm,
    fun j j' t ht => capitalFlows_euler_ratio E.rcont (E.euler j) (E.euler j')
      (E.cpos j' 0 le_rfl) t ht, hb, hrlim, hkj, hcj, fun j => ?_, ?_⟩
  · -- convergence of net foreign assets: the forced limit of `ȧ = (r − g − n)a − b`
    set lam := c j 0 / capitalFlows_average A c 0
    set L := (lam - 1) * cassSteadyConsumption P / (ρ - n - (1 - θ) * g) with hL
    have hD0 : Tendsto (household_discount (g + n) r) atTop (𝓝 0) := by
      have h := (E.tvc j).div (hkj j) hspec.1.ne'
      rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [Pi.div_apply]
      field_simp [(E.kpos j t ht).ne']
    have hz := capitalFlows_forced_limit (z := fun t => a j t - L) (β := fun t => r t - g - n)
      (e := fun t => (r t - g - n) * L - b j t) (D := household_discount (g + n) r) hdpos
      (by simpa [show ρ + θ * g - g - n = ρ - n - (1 - θ) * g by ring] using
        (hrlim.sub_const g).sub_const n) ?_ (fun t ht => ?_) (fun t _ => ?_)
      (fun t _ => household_discount_pos _ _ _) ?_
    · simpa using hz.add_const L
    · have h := ((hrlim.sub_const g).sub_const n).mul_const L
      have h2 := (hcj j).sub hC
      have h3 := h.sub h2
      have hd0 : ρ - n - (1 - θ) * g ≠ 0 := hdpos.ne'
      have key : (ρ - n - (1 - θ) * g) * L = (lam - 1) * cassSteadyConsumption P := by
        rw [hL]; field_simp
      rw [show (ρ + θ * g - g - n) * L - (lam * cassSteadyConsumption P -
          cassSteadyConsumption P) = 0 by linear_combination key] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [hb j t ht]
    · convert (E.assets j t ht.le).sub_const L using 1
      ring
    · convert household_discount_hasDerivAt (n := g + n) E.rcont t using 1
      ring
    · have h := (E.npg j).sub (hD0.mul_const L)
      rw [zero_mul, sub_zero] at h
      exact h.congr fun t => by ring
  · -- uniqueness
    intro r' k' c' a' b' E' j t ht
    obtain ⟨hsol', hKpos', htvc', hr', -⟩ := capitalFlows_world hθ hθ1 P hA E'
    have hsame' := huniq _ _ _ hsol' hKpos' ((hk0 E').trans (hk0 E).symm) (Or.inl htvc')
    have hcom' := capitalFlows_common P hA E'
    have hKK : ∀ s, 0 ≤ s → capitalFlows_average A k' s = capitalFlows_average A k s :=
      fun s hs => (hsame' s hs).1.trans (hsame s hs).1.symm
    have hrr : ∀ s, 0 ≤ s → r s = r' s := fun s hs => by rw [hr s hs, hr' s hs, hKK s hs]
    have hkk : ∀ s, 0 ≤ s → k j s = k' j s := fun s hs => by
      rw [hcom j s hs, hcom' j s hs, hKK s hs]
    have hopt := capitalFlows_household hθ hθ1 E j
    have hopt' := (Acemoglu.EndogenousGrowth.ak_householdOptimal_congr hrr
      (w := fun s => f (k j s) - (r s + δ) * k j s)
      (w' := fun s => f (k' j s) - (r' s + δ) * k' j s)
      (fun s hs => by simp only [hkk s hs, hrr s hs])).2 (capitalFlows_household hθ hθ1 E' j)
    have hsc : StrictConcaveOn ℝ (Ioi 0) (AKMM.ContinuousTime.crraUtility θ) :=
      Acemoglu.EndogenousGrowth.ak_crra_strictConcaveOn hθ hθ1
    have hu := Acemoglu.EndogenousGrowth.ak_household_unique E.rcont hsc
      (fun y hy => Acemoglu.EndogenousGrowth.ak_crra_hasDerivAt hθ1 hy) hopt hopt' t ht
    refine ⟨(hrr t ht).symm, (hkk t ht).symm, hu.1.symm, ?_⟩
    have := hu.2
    rw [hkk t ht] at this
    linarith

/-- Non-vacuity of Proposition 19.3 (`proposition_19_3`): for any Cass primitives and any
solvent foreign-asset distribution `a₀` with `Σ A_ja₀_j = 0`, the world starting at its steady
state is a world equilibrium with free capital flows, so the hypotheses of `proposition_19_3`
have instances. (Existence from an arbitrary initial wealth distribution is deferred.) -/
theorem proposition_19_3_instance (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {a0 : ι → ℝ} (hnfa : ∑ j, A j * a0 j = 0)
    (hc : ∀ j, 0 < cassSteadyConsumption P + (ρ - n - (1 - θ) * g) * a0 j) :
    ∃ (w0 : ι → ℝ) (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b :=
  ⟨_, _, _, _, _, _, (proposition_19_2_exists hθ P hnfa hc).1⟩

/-- A closed instance of the hypotheses of `proposition_19_3`: two countries, `f(k) = k^{1/2}`,
`θ = 2`, `ρ = g = 1`, `n = δ = 0`, `A_j = 1`, no initial foreign assets. -/
theorem proposition_19_3_instance_cobbDouglas :
    ∃ (w0 : Fin 2 → ℝ) (r : ℝ → ℝ) (k c a b : Fin 2 → ℝ → ℝ),
      capitalFlows_Equilibrium (fun x : ℝ => x ^ (1 / 2 : ℝ)) 2 0 1 0 (fun _ => 1) (fun _ => 1)
        w0 r k c a b := by
  have P0 := (proposition_8_4_hypotheses_cobbDouglas_crra (α := 1 / 2) (θ := 2) (ρ := 3) (n := 1)
    (δ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1
  have e1 : (3 : ℝ) - 1 = 1 - 0 - (1 - 2) * 1 := by norm_num
  have e2 : (1 : ℝ) + 0 = 0 + 1 + 0 := by norm_num
  rw [e1, e2] at P0
  exact proposition_19_3_instance (A := fun _ : Fin 2 => (1 : ℝ)) (a0 := fun _ => 0)
    (by norm_num) P0 (by simp) (fun _ => by simpa using cassSteadyConsumption_pos P0)

/-- Acemoglu, Exercise 19.3 (1), MS p. 801: consumption ratios are constant
(`proposition_19_3`, item 2; only the Euler equations are needed). -/
theorem exercise_19_3_1 {ρ : ι → ℝ} {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ ρ A w0 r k c a b) {j j' : ι} (hρ : ρ j = ρ j') :
    ∀ t, 0 ≤ t → c j t = c j 0 / c j' 0 * c j' t :=
  capitalFlows_euler_ratio E.rcont (E.euler j) (fun t ht => hρ ▸ E.euler j' t ht)
    (E.cpos j' 0 le_rfl)

/-- Acemoglu, Exercise 19.3 (2), MS p. 801: with equal effective capital–labour ratios
(Proposition 19.1), the countries' outputs aggregate to one aggregate production function:
for a constant-returns `F`, if `K_j = k·A_jL` for all `j`, then
`Σ_j F(K_j, A_jL) = F(Σ_j K_j, Σ_j A_jL)`. -/
theorem exercise_19_3_2 {F : ℝ → ℝ → ℝ} (hF : ∀ s x y, 0 < s → F (s * x) (s * y) = s * F x y)
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) [Nonempty ι] (kk L : ℝ) (hL : 0 < L) :
    ∑ j, F (kk * (A j * L)) (A j * L) = F (∑ j, kk * (A j * L)) (∑ j, A j * L) := by
  have hpos : ∀ j, 0 < A j * L := fun j => mul_pos (hA j) hL
  have hsum : 0 < ∑ j, A j * L := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
  have h1 : ∀ j, F (kk * (A j * L)) (A j * L) = A j * L * F kk 1 := fun j => by
    rw [← hF (A j * L) kk 1 (hpos j), mul_comm (A j * L) kk, mul_one]
  have h2 : F (∑ j, kk * (A j * L)) (∑ j, A j * L) = (∑ j, A j * L) * F kk 1 := by
    rw [← Finset.mul_sum, ← hF (∑ j, A j * L) kk 1 hsum, mul_comm (∑ j, A j * L) kk, mul_one]
  rw [h2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => h1 j

/-- Acemoglu, Exercise 19.3 (4), MS p. 801: global stability and uniqueness of the equilibrium
path (`proposition_19_3`, items 4–5). -/
theorem exercise_19_3_4 [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b) :
    (∀ j, Tendsto (k j) atTop (𝓝 (cassSteady P))) ∧
      ∀ (r' : ℝ → ℝ) (k' c' a' b' : ι → ℝ → ℝ),
        capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r' k' c' a' b' →
        ∀ j t, 0 ≤ t → k' j t = k j t ∧ c' j t = c j t :=
  let h := proposition_19_3 hθ hθ1 P hA E
  ⟨h.2.2.2.2.2.1, fun r' k' c' a' b' E' j t ht =>
    ⟨(h.2.2.2.2.2.2.2.2 r' k' c' a' b' E' j t ht).2.1,
      (h.2.2.2.2.2.2.2.2 r' k' c' a' b' E' j t ht).2.2.1⟩⟩

end CapitalFlowsWorld

section CapitalFlowsShocks

variable {ι : Type} [Fintype ι] {f : ℝ → ℝ} {θ n g δ : ℝ} {A w0 : ι → ℝ}

/-- In a world equilibrium the initial effective capital–labour ratio of the world is the
effective-labour-weighted average of initial wealth (world net foreign assets are zero). -/
theorem capitalFlows_initial_capital {ρ : ι → ℝ} {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ ρ A w0 r k c a b) :
    capitalFlows_average A k 0 = (∑ j, A j * w0 j) / ∑ j, A j := by
  have h := capitalFlows_nfa_zero E 0 le_rfl
  have e : ∑ j, A j * w0 j = ∑ j, A j * k j 0 + ∑ j, A j * a j 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← E.init j]; ring
  rw [capitalFlows_average, e, h, add_zero]

/-- Acemoglu, **Corollary 19.1**, MS p. 756. Before the shock every country has effective
capital `k⁻` and net foreign assets `a⁻_j` (world total `Σ A_ja⁻_j = 0`); a fraction `λ` of
country `i`'s capital is destroyed, so its wealth falls by `λk⁻`. In every world equilibrium
from the new wealth distribution (time re-indexed to start at the shock):
effective capital–labour ratios are equal in all countries at every date (`k_i/k_j = 1`),
every country starts with `k(0) = k⁻(1 − λA_i/ΣA_j)`, and country `i`'s net foreign assets
jump down to `a_i(0) = a⁻_i − λk⁻(1 − A_i/ΣA_j)`: capital flows into `i` at once (the book's
"`ȧ_i → −∞`"), strictly so if `λ, k⁻ > 0` and `i` is not the whole world. -/
theorem corollary_19_1 [Nonempty ι] [DecidableEq ι] {U : ℝ → ℝ} {d m : ℝ}
    (P : CassPrimitives f U d m) (hA : ∀ j, 0 < A j) {ρ : ι → ℝ} {kpre lam : ℝ}
    {apre : ι → ℝ} (hnfa : ∑ j, A j * apre j = 0) (i : ι) {r : ℝ → ℝ}
    {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ ρ A
      (fun j => kpre + apre j - if j = i then lam * kpre else 0) r k c a b) :
    (∀ j j' t, 0 ≤ t → k j t = k j' t) ∧
      (∀ j, k j 0 = kpre * (1 - lam * A i / ∑ j, A j)) ∧
      a i 0 = apre i - lam * kpre * (1 - A i / ∑ j, A j) ∧
      (0 < lam → 0 < kpre → A i < ∑ j, A j → a i 0 < apre i) := by
  have hsum : 0 < ∑ j, A j := Finset.sum_pos (fun j _ => hA j) Finset.univ_nonempty
  have hcom := capitalFlows_common P hA E
  have h0 := capitalFlows_initial_capital E
  have hw : ∑ j, A j * (kpre + apre j - if j = i then lam * kpre else 0) =
      kpre * ∑ j, A j - lam * kpre * A i := by
    have e : ∑ j, A j * (kpre + apre j - if j = i then lam * kpre else 0) =
        kpre * ∑ j, A j + ∑ j, A j * apre j - ∑ j, A j * (if j = i then lam * kpre else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hnfa]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hk : ∀ j, k j 0 = kpre * (1 - lam * A i / ∑ j, A j) := fun j => by
    rw [hcom j 0 le_rfl, h0, hw]
    field_simp
  have ha : a i 0 = apre i - lam * kpre * (1 - A i / ∑ j, A j) := by
    have := E.init i
    simp only [↓reduceIte] at this
    rw [hk i] at this
    field_simp at this ⊢
    linarith
  refine ⟨fun j j' t ht => (hcom j t ht).trans (hcom j' t ht).symm, hk, ha,
    fun hl hkp hAi => ?_⟩
  rw [ha]
  have : 0 < 1 - A i / ∑ j, A j := by
    rw [sub_pos, div_lt_one hsum]; exact hAi
  have := mul_pos (mul_pos hl hkp) this
  linarith

/-- In a steady state, constant consumption forces `r(t) = ρ_j + θg` for each country `j`. -/
theorem capitalFlows_stationary_rate {ρ : ι → ℝ} {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (hθ : 0 < θ) (E : capitalFlows_Equilibrium f θ n g δ ρ A w0 r k c a b)
    (hS : capitalFlows_Stationary k c) (j : ι) : ∀ t, 0 ≤ t → r t = ρ j + θ * g := by
  intro t ht
  have hfun : c j = fun _ => c j 0 := funext fun s => (hS j s).2
  have h := E.euler j t ht
  rw [hfun] at h
  have h0 := h.unique (hasDerivAt_const t (c j 0))
  have hc0 := E.cpos j 0 le_rfl
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 hc0.ne'
  · rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · linarith
    · exact absurd h1 hθ.ne'

/-- Acemoglu, unnumbered exercise appended to Exercise 19.2, part (1), MS p. 801 ("Prove that
19.1 still holds"): with country-specific discount rates `ρ_j`, effective capital–labour ratios
are still equalised (Proposition 19.1 does not involve preferences). -/
theorem exercise_19_2_heterogeneous_1 [Nonempty ι] {U : ℝ → ℝ} {d m : ℝ}
    (P : CassPrimitives f U d m) (hA : ∀ j, 0 < A j) {ρ : ι → ℝ} {r : ℝ → ℝ}
    {k c a b : ι → ℝ → ℝ} (E : capitalFlows_Equilibrium f θ n g δ ρ A w0 r k c a b) :
    ∀ j j' t, 0 ≤ t → k j t = k j' t := fun j j' t ht =>
  (capitalFlows_common P hA E j t ht).trans (capitalFlows_common P hA E j' t ht).symm

/-- Acemoglu, unnumbered exercise appended to Exercise 19.2, part (2), MS p. 801: with two
different discount rates there is no steady-state world equilibrium at all (constant
consumption would require `r = ρ_j + θg` for both). The book asks only to rule out steady states
with `Ȧ_j = 0`; this is stronger. -/
theorem exercise_19_2_heterogeneous_2 (hθ : 0 < θ) {ρ : ι → ℝ} {j j' : ι} (hρ : ρ j ≠ ρ j') :
    ¬ ∃ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ ρ A w0 r k c a b ∧ capitalFlows_Stationary k c := by
  rintro ⟨r, k, c, a, b, E, S⟩
  have h1 := capitalFlows_stationary_rate hθ E S j 0 le_rfl
  have h2 := capitalFlows_stationary_rate hθ E S j' 0 le_rfl
  exact hρ (by linarith)

/-- Acemoglu, unnumbered exercise appended to Exercise 19.2, part (3), MS p. 801. If country
`j'` is strictly the most patient (`ρ_{j'} < ρ_j` for `j ≠ j'`), its share of world consumption
`A_{j'}c_{j'}/Σ_j A_jc_j` tends to `1` (`c_j/c_{j'} ∝ e^{(ρ_{j'} − ρ_j)t/θ}`). But the share of
world capital *used* in `j'` is constant, `A_{j'}/Σ_j A_j` (Proposition 19.1): the book's "share
of the world capital that is used in country `j'` will tend to `1`" is false
(`exercise_19_2_heterogeneous_3_printed_false`); what tends to one is `j'`'s share of world
consumption (and wealth): its GNP exceeds its GDP. -/
theorem exercise_19_2_heterogeneous_3 [Nonempty ι] {U : ℝ → ℝ} {d m : ℝ}
    (P : CassPrimitives f U d m) (hθ : 0 < θ) (hA : ∀ j, 0 < A j) {ρ : ι → ℝ} {r : ℝ → ℝ}
    {k c a b : ι → ℝ → ℝ} (E : capitalFlows_Equilibrium f θ n g δ ρ A w0 r k c a b) (j' : ι)
    (hpat : ∀ j, j ≠ j' → ρ j' < ρ j) :
    (∀ t, 0 ≤ t → A j' * k j' t / ∑ j, A j * k j t = A j' / ∑ j, A j) ∧
      Tendsto (fun t => A j' * c j' t / ∑ j, A j * c j t) atTop (𝓝 1) := by
  classical
  have hsum : 0 < ∑ j, A j := Finset.sum_pos (fun j _ => hA j) Finset.univ_nonempty
  refine ⟨fun t ht => ?_, ?_⟩
  · have hcom := exercise_19_2_heterogeneous_1 P hA E
    have hk := E.kpos j' t ht
    have e : ∑ j, A j * k j t = (∑ j, A j) * k j' t := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [hcom j j' t ht]
    rw [e]
    field_simp
  · have hc0 := E.cpos j' 0 le_rfl
    -- `c_j(t) = (c_j(0)/c_{j'}(0)) e^{κ_j t} c_{j'}(t)`, `κ_j = (ρ_{j'} − ρ_j)/θ`
    have hratio : ∀ j t, 0 ≤ t → c j t =
        c j 0 / c j' 0 * Real.exp ((ρ j' - ρ j) / θ * t) * c j' t := by
      intro j t ht
      set y : ℝ → ℝ := fun s => c j' s * Real.exp ((ρ j' - ρ j) / θ * s) with hy
      have hyd : ∀ s, 0 ≤ s → HasDerivAt y (y s * ((r s - ρ j - θ * g) / θ)) s := by
        intro s hs
        have he : HasDerivAt (fun x => Real.exp ((ρ j' - ρ j) / θ * x))
            (Real.exp ((ρ j' - ρ j) / θ * s) * ((ρ j' - ρ j) / θ)) s := by
          simpa using ((hasDerivAt_id' s).const_mul ((ρ j' - ρ j) / θ)).exp
        convert (E.euler j' s hs).mul he using 1
        simp only [hy]
        field_simp
        ring
      have hy0 : y 0 = c j' 0 := by simp [hy]
      have h := capitalFlows_euler_ratio E.rcont (E.euler j) hyd (by rw [hy0]; exact hc0) t ht
      rw [h, hy0]
      simp only [hy]
      ring
    set S : ℝ → ℝ := fun t => ∑ j, A j * (c j 0 / c j' 0) * Real.exp ((ρ j' - ρ j) / θ * t)
      with hS
    have hterm : ∀ j, Tendsto (fun t => A j * (c j 0 / c j' 0) *
        Real.exp ((ρ j' - ρ j) / θ * t)) atTop (𝓝 (if j = j' then A j' else 0)) := by
      intro j
      by_cases hj : j = j'
      · subst hj
        simp only [↓reduceIte, sub_self, zero_div, zero_mul, Real.exp_zero, mul_one,
          div_self hc0.ne']
        exact tendsto_const_nhds
      · simp only [hj, ↓reduceIte]
        have hκ : 0 < (ρ j - ρ j') / θ := div_pos (sub_pos.mpr (hpat j hj)) hθ
        have h := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hκ).const_mul
          (A j * (c j 0 / c j' 0))
        rw [mul_zero] at h
        refine h.congr fun t => ?_
        congr 2
        ring
    have hSlim : Tendsto S atTop (𝓝 (A j')) := by
      have h := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hterm j
      simpa [Finset.sum_ite_eq'] using h
    have h := (tendsto_const_nhds (x := A j')).div hSlim (hA j').ne'
    rw [div_self (hA j').ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hct := E.cpos j' t ht
    have e : ∑ j, A j * c j t = c j' t * S t := by
      simp only [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hratio j t ht]; ring
    simp only [Pi.div_apply]
    rw [e]
    field_simp

/-- The printed claim of the unnumbered exercise after Exercise 19.2, part (3): "the share of
the world capital that is used in country `j'` will tend to `1`" is false as soon as there is a
second country: that share is the constant `A_{j'}/Σ_j A_j < 1`. -/
theorem exercise_19_2_heterogeneous_3_printed_false [Nonempty ι] {U : ℝ → ℝ} {d m : ℝ}
    (P : CassPrimitives f U d m) (hA : ∀ j, 0 < A j) {ρ : ι → ℝ} {r : ℝ → ℝ}
    {k c a b : ι → ℝ → ℝ} (E : capitalFlows_Equilibrium f θ n g δ ρ A w0 r k c a b)
    {j j' : ι} (hjj : j ≠ j') :
    ¬ Tendsto (fun t => A j' * k j' t / ∑ i, A i * k i t) atTop (𝓝 1) := by
  intro hlim
  have hsum : 0 < ∑ i, A i := Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty
  have hcom := exercise_19_2_heterogeneous_1 P hA E
  have hconst : Tendsto (fun t => A j' * k j' t / ∑ i, A i * k i t) atTop
      (𝓝 (A j' / ∑ i, A i)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hk := E.kpos j' t ht
    have e : ∑ i, A i * k i t = (∑ i, A i) * k j' t := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [hcom i j' t ht]
    rw [e]
    field_simp
  have h1 := tendsto_nhds_unique hconst hlim
  rw [div_eq_one_iff_eq hsum.ne'] at h1
  classical
  have h2 : A j' + A j ≤ ∑ i, A i := by
    rw [← Finset.sum_pair hjj.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => (hA i).le
  linarith [hA j]

/-- Acemoglu, Exercise 19.4 (1), MS p. 802. With the borrowing limit `b_j ≤ φk_j`, the
steady state of Proposition 19.2 satisfies the limit in country `j` iff
`(ρ + θg − g − n)(w₀_j − k*) ≤ φk*`; in particular it holds in every debtor (or zero-asset)
country, `w₀_j ≤ k*`, so steady states where the limit is slack are unaffected by it. (In the
book's sign convention `b_j` includes interest receipts, so a large creditor's `b_j > 0` can
exceed `φk*`.) -/
theorem exercise_19_4_1 [Nonempty ι] {ρ : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b)
    (hS : capitalFlows_Stationary k c) {φ : ℝ} (hφ : 0 < φ) :
    ∀ j t, 0 ≤ t → (b j t ≤ φ * k j t ↔
      (ρ - n - (1 - θ) * g) * (w0 j - cassSteady P) ≤ φ * cassSteady P) ∧
      (w0 j ≤ cassSteady P → b j t ≤ φ * k j t) := by
  intro j t ht
  have h := proposition_19_2 hθ P E hS
  rw [h.2.2.2.2.2.1 j t ht, h.2.2.2.1 j t ht]
  refine ⟨Iff.rfl, fun hw => ?_⟩
  have := P.d_pos
  have : (ρ - n - (1 - θ) * g) * (w0 j - cassSteady P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos this.le (by linarith)
  have := mul_pos hφ (cassSteady_spec P).1
  linarith

/-- Acemoglu, Exercise 19.4 (2), MS p. 802: **Corollary 19.1 fails under the borrowing limit.**
With net borrowing a bounded flow, capital is a continuous state variable, so after the
destruction of a fraction `λ > 0` of country `i`'s capital (`k_i(0) = (1 − λ)k⁻`, other countries
still at `k⁻ > 0`) effective capital–labour ratios differ on a whole interval `[0, T)`, whereas
Corollary 19.1 has `k_i/k_j = 1` at every date. (Full transitional dynamics not formalised.) -/
theorem exercise_19_4_2 {ki kj : ℝ → ℝ} (hi : ContinuousAt ki 0) (hj : ContinuousAt kj 0)
    {kpre lam : ℝ} (hk : 0 < kpre) (hlam : 0 < lam) (hi0 : ki 0 = (1 - lam) * kpre)
    (hj0 : kj 0 = kpre) : ∃ T > 0, ∀ t ∈ Ico 0 T, ki t / kj t ≠ 1 := by
  have hcont : ContinuousAt (fun t => ki t - kj t) 0 := hi.sub hj
  have hne : ki 0 - kj 0 ≠ 0 := by
    rw [hi0, hj0]; have := mul_pos hlam hk; intro h; linarith
  have hev := hcont.eventually_ne hne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and (hj.eventually_ne
    (by rw [hj0]; exact hk.ne')))
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hd : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2
  obtain ⟨h1, h2⟩ := hball hd
  rw [Ne, div_eq_one_iff_eq h2]
  exact fun h => h1 (by rw [h, sub_self])

/-- Acemoglu, Exercise 19.6, MS p. 802 (the analytic part). The AK model of Chapter 11 with
free financial flows and discount rates `ρ_j`: (1) at the common rental rate `r + δ = A` every
capital allocation maximises profits (`f(k) = Ak`), so where capital is located is
indeterminate — in particular the no-flow allocation, in which each country invests its own
wealth, is consistent with free flows; (2) in it each country is the economy of
Proposition 11.1 (`proposition_11_1`, under (11.12)), with saving rate (11.17)
`s_j = (A − ρ_j + θn + (θ − 1)δ)/(θA)`; (3) saving rates are persistently different and
strictly decreasing in `ρ_j`, and with no flows investment rates equal saving rates.
(The Feldstein–Horioka extension is not formalised.) -/
theorem exercise_19_6 {Ak θ' ρ1 ρ2 n' δ' : ℝ} (hθ : 0 < θ') (hA : 0 < Ak) (hρ : ρ1 < ρ2) :
    (∀ k x : ℝ, 0 < k → 0 < x →
      Ak * x - (Ak - δ' + δ') * x ≤ Ak * k - (Ak - δ' + δ') * k) ∧
    (Ak - ρ2 + θ' * n' + (θ' - 1) * δ') / (θ' * Ak) <
      (Ak - ρ1 + θ' * n' + (θ' - 1) * δ') / (θ' * Ak) ∧
    ∀ ρ' k0 : ℝ, 0 < k0 → Ak > ρ' + δ' ∧ ρ' + δ' > (1 - θ') * (Ak - δ') + θ' * n' + δ' →
      θ' ≠ 1 →
      definition_8_2 ρ' n' δ' (Acemoglu.EndogenousGrowth.ak_crra θ') (fun x => Ak * x)
        (fun _ => Ak) k0
        (fun t => (Ak - δ' - n' - AKMM.Growth.akG Ak δ' ρ' θ') *
          (k0 * Real.exp (AKMM.Growth.akG Ak δ' ρ' θ' * t)))
        (fun t => k0 * Real.exp (AKMM.Growth.akG Ak δ' ρ' θ' * t)) (fun _ => 0) (fun _ => Ak) ∧
      (AKMM.Growth.akG Ak δ' ρ' θ' + n' + δ') / Ak =
        (Ak - ρ' + θ' * n' + (θ' - 1) * δ') / (θ' * Ak) := by
  refine ⟨fun k x _ _ => by ring_nf; rfl, ?_, fun ρ' k0 hk0 h1112 hθ1 => ?_⟩
  · rw [div_lt_div_iff_of_pos_right (by positivity)]
    linarith
  · have h := Acemoglu.EndogenousGrowth.proposition_11_1 (n := n') hθ hA hk0 h1112
      (Acemoglu.EndogenousGrowth.ak_crra_strictConcaveOn hθ hθ1)
      (fun y hy => Acemoglu.EndogenousGrowth.ak_crra_hasDerivAt hθ1 hy)
    exact ⟨h.2.1, h.2.2.2.2⟩

end CapitalFlowsShocks

end Acemoglu.TradeAndGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Existence of the world equilibrium with free capital flows (Acemoglu, Prop. 19.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, Proposition 19.3, MS p. 756.
`proposition_19_3` (module `CapitalFlows`) characterises every world equilibrium; here such an
equilibrium is constructed from any initial wealth distribution `w₀` with positive world
capital `k(0) = Σ A_jw₀_j/Σ A_j`, under the solvency condition `w₀_j + H > 0` that the book
leaves implicit, `H = ∫_0^∞ e^{−∫_0^t(r−g−n)} w(t) dt` the world's human wealth per effective
worker along the saddle path (`capitalFlows_humanWealth`).

* `capitalFlows_discount_decay`: once `r − n' ≥ b`, the discount factor decays like `e^{−bt}`.
* `capitalFlows_integrableOn_Ioi`: a continuous function, eventually bounded, times such a
  discount factor is integrable on `(0, ∞)`; `capitalFlows_integral_Ioi_pos`: a positive one has
  positive integral.
* `proposition_19_3_exists`: the construction. The world follows the Chapter 8 saddle path
  `(k, c)` from `k(0)` (`proposition_8_7`); `r = f'(k) − δ` (glued at `t = 0` by `k(max t 0)` so
  that `r` is continuous on `ℝ`); consumption is rebuilt from the costate,
  `ĉ = (e^{dt}μ)^{−1/θ}`, which has a two-sided derivative at `0`; country `j` consumes
  `λ_jĉ` with `λ_j = 1 + (w₀_j − k(0))/C`, `C = ∫_0^∞ e^{−∫(r−g−n)}c`, borrows
  `b_j = (λ_j − 1)ĉ`, and holds `a_j = (λ_j − 1)(C − ∫_0^t e^{−∫(r−g−n)}c)/e^{−∫_0^t(r−g−n)}`.
  The world budget `C = k(0) + H` (integration of `d(e^{−∫(r−g−n)}k)/dt` and the TVC) turns
  `λ_j > 0` into the solvency condition, so `λ_j = (w₀_j + H)/(k(0) + H)`.
* `proposition_19_3_needs_solvency`: conversely, every equilibrium has `w₀_j + H > 0` (the
  integrated household budget gives `∫_0^∞ e^{−∫(r−g−n)}c_j = w₀_j + H`); hence
  `proposition_19_3_exists_iff` (existence iff solvency) and `proposition_19_3_existsUnique`.
* `proposition_19_3_exists_of_pos`: with positive initial wealth in every country the solvency
  condition holds (`capitalFlows_wage_pos`, `capitalFlows_humanWealth_nonneg`), so an
  equilibrium exists; closed instance `proposition_19_3_exists_cobbDouglas` (wealth `1`, `2`).
-/

namespace Acemoglu.TradeAndGrowth

open MeasureTheory Filter Topology Set RamseyCassKoopmans Acemoglu.NeoclassicalGrowth

section CapitalFlowsExistence

/-- Acemoglu, (19.5) and §19.1.1, MS pp. 754–756: the world's human wealth per effective worker
along a capital path `k`, `H = ∫_0^∞ e^{−∫_0^t(r−g−n)} w(t) dt` with `r = f'(k) − δ` and wage
`w = f(k) − f'(k)k` (the integral is `0` if not integrable; it is integrable along the saddle
path). -/
noncomputable def capitalFlows_humanWealth (f : ℝ → ℝ) (δ g n : ℝ) (k : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, household_discount (g + n) (fun s => deriv f (k s) - δ) t *
    (f (k t) - deriv f (k t) * k t)

/-- Exponential decay of the discount factor: if `r(t) − n' ≥ b` for `t ≥ T`, then
`e^{−∫_0^t(r−n')} ≤ e^{−∫_0^T(r−n')} e^{bT} e^{−bt}` for `t ≥ T`. -/
theorem capitalFlows_discount_decay {n' b T : ℝ} {r : ℝ → ℝ} (hr : Continuous r)
    (hb : ∀ t, T ≤ t → b ≤ r t - n') :
    ∀ t, T ≤ t → household_discount n' r t ≤
      household_discount n' r T * Real.exp (b * T) * Real.exp (-b * t) := by
  set G : ℝ → ℝ := fun t => household_discount n' r t * Real.exp (b * t) with hG
  have hGd : ∀ t, HasDerivAt G (household_discount n' r t * Real.exp (b * t) *
      (b - (r t - n'))) t := by
    intro t
    have he : HasDerivAt (fun s => Real.exp (b * s)) (Real.exp (b * t) * b) t := by
      simpa using ((hasDerivAt_id' t).const_mul b).exp
    refine ((household_discount_hasDerivAt hr t).mul he).congr_deriv ?_
    ring
  have hanti : AntitoneOn G (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun t _ => (hGd t).continuousAt.continuousWithinAt)
      (fun t _ => (hGd t).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro t ht
    rw [(hGd t).deriv]
    have := household_discount_pos n' r t
    have := Real.exp_pos (b * t)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hb t (le_of_lt ht)])
  intro t ht
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [hG] at h
  have e : Real.exp (b * t) * Real.exp (-b * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc household_discount n' r t
      = household_discount n' r t * Real.exp (b * t) * Real.exp (-b * t) := by
        rw [mul_assoc, e, mul_one]
    _ ≤ household_discount n' r T * Real.exp (b * T) * Real.exp (-b * t) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- Integrability on `(0, ∞)` of `D x`, `D, x` continuous, `D ≥ 0`, when `D(t) ≤ Ce^{−bt}`
(`b > 0`) and `|x(t)| ≤ X` for `t ≥ T ≥ 0`. -/
theorem capitalFlows_integrableOn_Ioi {D x : ℝ → ℝ} {C X b T : ℝ} (hD : Continuous D)
    (hx : Continuous x) (hT : 0 ≤ T) (hb : 0 < b) (hD0 : ∀ t, 0 ≤ D t)
    (hDb : ∀ t, T ≤ t → D t ≤ C * Real.exp (-b * t)) (hxb : ∀ t, T ≤ t → |x t| ≤ X) :
    IntegrableOn (fun t => D t * x t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hT]
  refine IntegrableOn.union ((hD.mul hx).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi T hb).const_mul (C * X))
    (hD.mul hx).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht' : T ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hD0 t)]
  have h1 := hDb t ht'
  have h2 := hxb t ht'
  have hC : 0 ≤ C * Real.exp (-b * t) := (hD0 t).trans h1
  calc D t * |x t| ≤ C * Real.exp (-b * t) * X :=
        mul_le_mul h1 h2 (abs_nonneg _) hC
    _ = C * X * Real.exp (-b * t) := by ring

/-- A continuous function, positive on `[0, ∞)` and integrable on `(0, ∞)`, has positive
integral over `(0, ∞)`. -/
theorem capitalFlows_integral_Ioi_pos {F : ℝ → ℝ} (hF : Continuous F)
    (hpos : ∀ t, 0 ≤ t → 0 < F t) (hint : IntegrableOn F (Ioi 0)) :
    0 < ∫ t in Ioi 0, F t := by
  have h1 : 0 < ∫ t in (0 : ℝ)..1, F t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hF.intervalIntegrable _ _)
      (fun t ht => hpos t ht.1.le) zero_lt_one
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  refine h1.trans_le (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop 1] with t ht
  simp only [id]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 1)
    (hF.intervalIntegrable 1 t)]
  have : 0 ≤ ∫ u in (1 : ℝ)..t, F u :=
    intervalIntegral.integral_nonneg ht fun u hu => (hpos u (by linarith [hu.1])).le
  linarith

variable {ι : Type} [Fintype ι] {f : ℝ → ℝ} {θ ρ n g δ : ℝ} {A w0 : ι → ℝ}

/-- Acemoglu, **Proposition 19.3**, MS p. 756 (existence of the equilibrium path). Common
discount rate `ρ`, `0 < θ ≠ 1`, the Cass primitives `P`, `A_j > 0`, positive initial world
capital `k(0) = Σ_j A_jw₀_j/Σ_j A_j`, and the solvency condition `w₀_j + H > 0` for every
country, `H` the human wealth (`capitalFlows_humanWealth`) along the world saddle path from
`k(0)` (stated for every solution of the Ramsey system from `k(0)` with the TVC; there is
exactly one, `proposition_8_7`). Then a world equilibrium with free capital flows from `w₀`
exists (and by `proposition_19_3` it is unique and has all the properties listed there). -/
theorem proposition_19_3_exists [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) (hK0 : 0 < (∑ j, A j * w0 j) / ∑ j, A j)
    (hsolv : ∀ ks cs μs : ℝ → ℝ, AKMM.ContinuousTime.ramseyPhaseSolution f
        (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ) ks cs μs →
      (∀ t, 0 ≤ t → 0 < ks t) → ks 0 = (∑ j, A j * w0 j) / ∑ j, A j →
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
        deriv (AKMM.ContinuousTime.crraUtility θ) (cs T) * ks T) atTop (𝓝 0) →
      ∀ j, 0 < w0 j + capitalFlows_humanWealth f δ g n ks) :
    ∃ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b := by
  have hsumA : 0 < ∑ j, A j := Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty
  have hspec := cassSteady_spec P
  have hdpos : 0 < ρ - n - (1 - θ) * g := P.d_pos
  obtain ⟨ks, cs, μs, h0, hsol, hkpos, -, htvc, hlimk, hlimc, -, -, -, -⟩ :=
    proposition_8_7 hθ hθ1 P hK0
  have hH := hsolv ks cs μs hsol hkpos h0 htvc
  obtain ⟨hcpos, hccont, hkd, hμrel, hμd⟩ := hsol
  set K0 := (∑ j, A j * w0 j) / ∑ j, A j with hK0def
  -- the glued capital path and the interest rate
  have hkc : ContinuousOn ks (Ici 0) := fun t ht => (hkd t ht).continuousAt.continuousWithinAt
  set kk : ℝ → ℝ := fun t => ks (max t 0) with hkk
  have hkkc : Continuous kk :=
    hkc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hkkpos : ∀ t, 0 < kk t := fun t => hkpos _ (le_max_right t 0)
  have hkk_eq : ∀ t, 0 ≤ t → kk t = ks t := fun t ht => by simp only [hkk, max_eq_left ht]
  set r : ℝ → ℝ := fun t => deriv f (kk t) - δ with hr
  have hfpc : ∀ t, ContinuousAt (fun s => deriv f (kk s)) t := fun t =>
    (P.f_prime_cont.continuousAt (Ioi_mem_nhds (hkkpos t))).comp hkkc.continuousAt
  have hrc : Continuous r :=
    continuous_iff_continuousAt.2 fun t => (hfpc t).sub continuousAt_const
  have hr_eq : ∀ t, 0 ≤ t → r t = deriv f (ks t) - δ := fun t ht => by
    simp only [hr, hkk_eq t ht]
  set D : ℝ → ℝ := household_discount (g + n) r with hD
  have hDc : Continuous D := household_discount_continuous hrc
  have hDpos : ∀ t, 0 < D t := household_discount_pos _ _
  have hDd : ∀ t, HasDerivAt D (-(r t - (g + n)) * D t) t := household_discount_hasDerivAt hrc
  have hD0 : D 0 = 1 := household_discount_zero _ _
  -- the current-value costate `X = e^{dt}μ = c^{−θ}` and consumption rebuilt from it
  set X : ℝ → ℝ := fun t => Real.exp ((ρ - n - (1 - θ) * g) * t) * μs t with hX
  have hcrra : ∀ t, 0 ≤ t →
      deriv (AKMM.ContinuousTime.crraUtility θ) (cs t) = cs t ^ (-θ) := fun t ht =>
    (AKMM.ContinuousTime.continuousHamiltonian_crra_derivs hθ1 (hcpos t ht)).1.deriv
  have hXeq : ∀ t, 0 ≤ t → X t = cs t ^ (-θ) := fun t ht => by
    simp only [hX]
    rw [hμrel t ht, hcrra t ht, ← mul_assoc, ← Real.exp_add,
      show (ρ - n - (1 - θ) * g) * t + -(ρ - n - (1 - θ) * g) * t = 0 by ring, Real.exp_zero,
      one_mul]
  have hXpos : ∀ t, 0 ≤ t → 0 < X t := fun t ht => by
    rw [hXeq t ht]; exact Real.rpow_pos_of_pos (hcpos t ht) _
  have hXd : ∀ t, 0 ≤ t → HasDerivAt X (-(r t - (ρ + θ * g)) * X t) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp ((ρ - n - (1 - θ) * g) * s))
        (Real.exp ((ρ - n - (1 - θ) * g) * t) * (ρ - n - (1 - θ) * g)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (ρ - n - (1 - θ) * g)).exp
    refine (he.mul (hμd t ht)).congr_deriv ?_
    rw [hr_eq t ht]
    simp only [hX]
    ring
  have htvcD : Tendsto (fun t => D t * ks t) atTop (𝓝 0) := by
    refine (household_tvc_iff_strict_npg (ρ := ρ + θ * g) (n := g + n) (a := ks) hrc hXd
      (hXpos 0 le_rfl)).1 (htvc.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hX]
    rw [hμrel t ht, show ρ + θ * g - (g + n) = ρ - n - (1 - θ) * g by ring]
    have e : Real.exp (-(ρ - n - (1 - θ) * g) * t) *
        Real.exp ((ρ - n - (1 - θ) * g) * t) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    linear_combination -(deriv (AKMM.ContinuousTime.crraUtility θ) (cs t) * ks t *
      Real.exp (-(ρ - n - (1 - θ) * g) * t)) * e
  set ch : ℝ → ℝ := fun t => X t ^ (-1 / θ) with hch
  have hch_eq : ∀ t, 0 ≤ t → ch t = cs t := fun t ht => by
    simp only [hch]
    rw [hXeq t ht, ← Real.rpow_mul (hcpos t ht).le,
      show -θ * (-1 / θ) = 1 by field_simp, Real.rpow_one]
  have hchd : ∀ t, 0 ≤ t → HasDerivAt ch (ch t * ((r t - ρ - θ * g) / θ)) t := by
    intro t ht
    refine ((hXd t ht).rpow_const (p := -1 / θ) (Or.inl (hXpos t ht).ne')).congr_deriv ?_
    simp only [hch]
    rw [Real.rpow_sub_one (hXpos t ht).ne']
    have := (hXpos t ht).ne'
    field_simp
    ring
  -- the discounted integrals of consumption and wages
  set cc : ℝ → ℝ := fun t => cs (max t 0) with hcc
  have hccc : Continuous cc :=
    hccont.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hcc_eq : ∀ t, 0 ≤ t → cc t = ch t := fun t ht => by
    simp only [hcc, max_eq_left ht]; exact (hch_eq t ht).symm
  set ww : ℝ → ℝ := fun t => f (kk t) - deriv f (kk t) * kk t with hww
  have hwwc : Continuous ww := continuous_iff_continuousAt.2 fun t =>
    ((P.f_diff _ (hkkpos t)).continuousAt.comp hkkc.continuousAt).sub
      ((hfpc t).mul hkkc.continuousAt)
  set Ic : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D s * cc s with hIc
  set Iw : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D s * ww s with hIw
  have hIcd : ∀ t, HasDerivAt Ic (D t * cc t) t :=
    household_hasDerivAt_integral (hDc.mul hccc)
  have hIwd : ∀ t, HasDerivAt Iw (D t * ww t) t :=
    household_hasDerivAt_integral (hDc.mul hwwc)
  -- exponential decay of the discount factor and eventual bounds
  have hrlim : Tendsto (fun t => r t - (g + n)) atTop (𝓝 (ρ - n - (1 - θ) * g)) := by
    have h := ((P.f_prime_cont.continuousAt (Ioi_mem_nhds hspec.1)).tendsto.comp hlimk).sub_const
      (δ + (g + n))
    rw [hspec.2, show ρ - n - (1 - θ) * g + (n + g + δ) - (δ + (g + n)) =
      ρ - n - (1 - θ) * g by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Function.comp, hr_eq t ht]
    ring
  have hcclim : Tendsto cc atTop (𝓝 (cassSteadyConsumption P)) := by
    refine hlimc.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    change cs t = cs (max t 0)
    rw [max_eq_left ht]
  have hwwlim : Tendsto ww atTop
      (𝓝 (f (cassSteady P) - deriv f (cassSteady P) * cassSteady P)) := by
    have hfc := (P.f_diff _ hspec.1).continuousAt.tendsto.comp hlimk
    have hfpl := (P.f_prime_cont.continuousAt (Ioi_mem_nhds hspec.1)).tendsto.comp hlimk
    refine (hfc.sub (hfpl.mul hlimk)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hww, Function.comp, hkk_eq t ht]
  set b := (ρ - n - (1 - θ) * g) / 2 with hb
  have hbpos : 0 < b := by positivity
  have hev := ((hrlim.eventually (eventually_ge_nhds (show b < ρ - n - (1 - θ) * g by
    rw [hb]; linarith))).and ((hcclim.abs.eventually (eventually_le_nhds
      (lt_add_one |cassSteadyConsumption P|))).and (hwwlim.abs.eventually (eventually_le_nhds
      (lt_add_one |f (cassSteady P) - deriv f (cassSteady P) * cassSteady P|)))))
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hev
  set T := max T0 0 with hT
  have hT0le : T0 ≤ T := le_max_left _ _
  have hTnn : 0 ≤ T := le_max_right _ _
  have hdecay := capitalFlows_discount_decay (n' := g + n) (T := T) hrc
    (fun t ht => (hT0 t (hT0le.trans ht)).1)
  have hDnn : ∀ t, 0 ≤ D t := fun t => (hDpos t).le
  have hintc : IntegrableOn (fun t => D t * cc t) (Ioi 0) :=
    capitalFlows_integrableOn_Ioi hDc hccc hTnn hbpos hDnn hdecay
      (fun t ht => (hT0 t (hT0le.trans ht)).2.1)
  have hintw : IntegrableOn (fun t => D t * ww t) (Ioi 0) :=
    capitalFlows_integrableOn_Ioi hDc hwwc hTnn hbpos hDnn hdecay
      (fun t ht => (hT0 t (hT0le.trans ht)).2.2)
  set Cint := ∫ t in Ioi 0, D t * cc t with hCint
  set Hw := ∫ t in Ioi 0, D t * ww t with hHw
  have hIclim : Tendsto Ic atTop (𝓝 Cint) :=
    intervalIntegral_tendsto_integral_Ioi 0 hintc tendsto_id
  have hIwlim : Tendsto Iw atTop (𝓝 Hw) :=
    intervalIntegral_tendsto_integral_Ioi 0 hintw tendsto_id
  have hCpos : 0 < Cint := capitalFlows_integral_Ioi_pos (hDc.mul hccc)
    (fun t ht => mul_pos (hDpos t) (by rw [hcc_eq t ht, hch_eq t ht]; exact hcpos t ht)) hintc
  -- the human wealth of the statement is `Hw`
  have hHeq : capitalFlows_humanWealth f δ g n ks = Hw := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    simp only [hww, hkk_eq t ht0]
    rw [Acemoglu.EndogenousGrowth.ak_discount_congr (r' := r)
      (fun s hs => (hr_eq s hs).symm) ht0]
  -- the world budget: `C = k(0) + H`
  have hbudget : Cint = K0 + Hw := by
    set Φ : ℝ → ℝ := fun t => D t * ks t - Iw t + Ic t with hΦ
    have hΦd : ∀ t, 0 ≤ t → HasDerivAt Φ 0 t := by
      intro t ht
      refine (((hDd t).mul (hkd t ht)).sub (hIwd t) |>.add (hIcd t)).congr_deriv ?_
      rw [hcc_eq t ht, hch_eq t ht, hr_eq t ht]
      simp only [hww, hkk_eq t ht]
      ring
    have hΦlim : Tendsto Φ atTop (𝓝 (0 - Hw + Cint)) := (htvcD.sub hIwlim).add hIclim
    have h := capitalFlows_eq_of_const_tendsto (capitalFlows_const_of_deriv_zero hΦd) hΦlim
    simp only [hΦ, hD0, h0, one_mul, hIw, hIc, intervalIntegral.integral_same] at h
    linarith
  -- the consumption shares
  set lam : ι → ℝ := fun j => 1 + (w0 j - K0) / Cint with hlam
  have hlampos : ∀ j, 0 < lam j := by
    intro j
    have := hH j
    rw [hHeq] at this
    simp only [hlam]
    have : 0 < (w0 j - K0) / Cint + 1 := by
      rw [div_add_one hCpos.ne']
      exact div_pos (by linarith) hCpos
    linarith
  have hlam_sum : ∑ j, A j * (lam j - 1) = 0 := by
    simp only [hlam, add_sub_cancel_left]
    have e0 : ∀ x, A x * ((w0 x - K0) / Cint) = A x * (w0 x - K0) / Cint := fun x => by ring
    simp only [e0]
    rw [← Finset.sum_div, div_eq_zero_iff]
    left
    have e : ∑ j, A j * (w0 j - K0) = ∑ j, A j * w0 j - K0 * ∑ j, A j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hK0def, div_mul_cancel₀ _ hsumA.ne', sub_self]
  refine ⟨r, fun _ => ks, fun j t => lam j * ch t,
    fun j t => (lam j - 1) * (Cint - Ic t) / D t, fun j t => (lam j - 1) * ch t,
    ⟨hrc, fun _ t ht => hkpos t ht, fun _ t ht x hx => ?_, fun j t ht => ?_,
      fun j t ht => ?_, fun j t ht => ?_, fun j => ?_, fun j t ht => ?_, fun j => ?_,
      fun _ => htvcD, fun t _ => ?_, fun j => ?_⟩⟩
  · -- firms
    refine (capitalFlows_firm_iff (capitalFlows_concave P) P.f_diff (hkpos t ht)).2 ?_ x hx
    rw [hr_eq t ht]
    ring
  · -- capital accumulation
    refine (hkd t ht).congr_deriv ?_
    rw [← hch_eq t ht]
    ring
  · -- foreign assets
    have h := (((hIcd t).const_sub Cint).const_mul (lam j - 1)).div (hDd t) (hDpos t).ne'
    refine h.congr_deriv ?_
    rw [hcc_eq t ht]
    have := (hDpos t).ne'
    field_simp
    ring
  · -- positive consumption
    exact mul_pos (hlampos j) (by rw [hch_eq t ht]; exact hcpos t ht)
  · -- continuous consumption
    exact fun t ht => ((hchd t ht).continuousAt.const_mul (lam j)).continuousWithinAt
  · -- the Euler equation
    refine ((hchd t ht).const_mul (lam j)).congr_deriv ?_
    ring
  · -- the no-Ponzi condition
    simp only [← hD]
    have h := (tendsto_const_nhds (x := Cint)).sub hIclim |>.const_mul (lam j - 1)
    rw [sub_self, mul_zero] at h
    refine h.congr fun t => ?_
    have := (hDpos t).ne'
    field_simp
  · -- market clearing
    have e : ∑ j, A j * ((lam j - 1) * ch t) = (∑ j, A j * (lam j - 1)) * ch t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hlam_sum, zero_mul]
  · -- initial wealth
    simp only [hIc, intervalIntegral.integral_same, sub_zero, hD0, div_one, h0, hlam]
    field_simp
    ring

/-- The wage per effective worker is positive: `f(k) − f'(k)k > 0` for `k > 0` (strict
concavity and `f(0) = 0`). -/
theorem capitalFlows_wage_pos {U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m) {k : ℝ}
    (hk : 0 < k) : 0 < f k - deriv f k * k := by
  have h := P.f_conc.deriv_lt_slope (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk.le) hk
    (P.f_diff k hk)
  rw [slope_def_field, P.f_zero, sub_zero, sub_zero, lt_div_iff₀ hk] at h
  linarith

/-- Human wealth along any positive capital path is nonnegative (positive wages). -/
theorem capitalFlows_humanWealth_nonneg {U : ℝ → ℝ} {d m : ℝ} (P : CassPrimitives f U d m)
    {k : ℝ → ℝ} (hk : ∀ t, 0 ≤ t → 0 < k t) : 0 ≤ capitalFlows_humanWealth f δ g n k :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (household_discount_pos _ _ _).le (capitalFlows_wage_pos P (hk t (le_of_lt ht))).le

/-- Acemoglu, **Proposition 19.3**, MS p. 756 (existence, the case of positive initial
wealth): if every country starts with positive wealth `w₀_j > 0`, the solvency condition of
`proposition_19_3_exists` holds (human wealth is nonnegative) and a world equilibrium with free
capital flows exists. -/
theorem proposition_19_3_exists_of_pos [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) (hw0 : ∀ j, 0 < w0 j) :
    ∃ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b := by
  have hsumA : 0 < ∑ j, A j := Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty
  refine proposition_19_3_exists hθ hθ1 P hA
    (div_pos (Finset.sum_pos (fun j _ => mul_pos (hA j) (hw0 j)) Finset.univ_nonempty) hsumA)
    fun ks _ _ _ hks _ _ j => ?_
  have := capitalFlows_humanWealth_nonneg (δ := δ) (g := g) (n := n) P hks
  linarith [hw0 j]

/-- Acemoglu, **Proposition 19.3**, MS p. 756 (existence and uniqueness): under the
hypotheses of `proposition_19_3_exists` there is a world equilibrium with free capital flows
from `w₀`, and every equilibrium from `w₀` has the same interest rate, capital, consumption
and foreign assets on `[0, ∞)` (`proposition_19_3`, item 5). -/
theorem proposition_19_3_existsUnique [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) (hK0 : 0 < (∑ j, A j * w0 j) / ∑ j, A j)
    (hsolv : ∀ ks cs μs : ℝ → ℝ, AKMM.ContinuousTime.ramseyPhaseSolution f
        (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ) ks cs μs →
      (∀ t, 0 ≤ t → 0 < ks t) → ks 0 = (∑ j, A j * w0 j) / ∑ j, A j →
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
        deriv (AKMM.ContinuousTime.crraUtility θ) (cs T) * ks T) atTop (𝓝 0) →
      ∀ j, 0 < w0 j + capitalFlows_humanWealth f δ g n ks) :
    ∃ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b ∧
      ∀ (r' : ℝ → ℝ) (k' c' a' b' : ι → ℝ → ℝ),
        capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r' k' c' a' b' →
        ∀ j t, 0 ≤ t → r' t = r t ∧ k' j t = k j t ∧ c' j t = c j t ∧ a' j t = a j t := by
  obtain ⟨r, k, c, a, b, E⟩ := proposition_19_3_exists hθ hθ1 P hA hK0 hsolv
  exact ⟨r, k, c, a, b, E, (proposition_19_3 hθ hθ1 P hA E).2.2.2.2.2.2.2.2⟩

/-- Acemoglu, Proposition 19.3, MS p. 756 (the solvency condition is necessary; correction to
the printed "from any initial distribution"): in every world equilibrium with free capital
flows, every country has `w₀_j + H > 0`, `H` the human wealth along the equilibrium capital
path (which is the world saddle path, `proposition_19_3`). The household budget integrates to
`∫_0^t e^{−∫(r−g−n)}c_j → w₀_j + H`, and the left side is positive. With
`proposition_19_3_exists`, an equilibrium exists iff every country is solvent. -/
theorem proposition_19_3_needs_solvency [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) {r : ℝ → ℝ} {k c a b : ι → ℝ → ℝ}
    (E : capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b) (j : ι) :
    0 < w0 j + capitalFlows_humanWealth f δ g n (k j) := by
  have hspec := cassSteady_spec P
  obtain ⟨-, -, -, -, hrlim0, hkj, -⟩ := proposition_19_3 hθ hθ1 P hA E
  have hr_eq : ∀ t, 0 ≤ t → r t = deriv f (k j t) - δ := fun t ht => by
    have := (capitalFlows_firm_iff (capitalFlows_concave P) P.f_diff (E.kpos j t ht)).1
      (E.firm j t ht)
    linarith
  set D : ℝ → ℝ := household_discount (g + n) r with hD
  have hDc : Continuous D := household_discount_continuous E.rcont
  have hDpos : ∀ t, 0 < D t := household_discount_pos _ _
  have hDd : ∀ t, HasDerivAt D (-(r t - (g + n)) * D t) t :=
    household_discount_hasDerivAt E.rcont
  -- glued continuous versions of the country's capital, wage and consumption
  have hkc : ContinuousOn (k j) (Ici 0) := fun t ht =>
    (E.capital j t ht).continuousAt.continuousWithinAt
  set kk : ℝ → ℝ := fun t => k j (max t 0) with hkk
  have hkkc : Continuous kk :=
    hkc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hkkpos : ∀ t, 0 < kk t := fun t => E.kpos j _ (le_max_right t 0)
  have hkk_eq : ∀ t, 0 ≤ t → kk t = k j t := fun t ht => by simp only [hkk, max_eq_left ht]
  set ww : ℝ → ℝ := fun t => f (kk t) - deriv f (kk t) * kk t with hww
  have hwwc : Continuous ww := continuous_iff_continuousAt.2 fun t =>
    ((P.f_diff _ (hkkpos t)).continuousAt.comp hkkc.continuousAt).sub
      (((P.f_prime_cont.continuousAt (Ioi_mem_nhds (hkkpos t))).comp hkkc.continuousAt).mul
        hkkc.continuousAt)
  set cc : ℝ → ℝ := fun t => c j (max t 0) with hcc
  have hccc : Continuous cc :=
    (E.ccont j).comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hcc_eq : ∀ t, 0 ≤ t → cc t = c j t := fun t ht => by simp only [hcc, max_eq_left ht]
  set Ic : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D s * cc s with hIc
  set Iw : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D s * ww s with hIw
  have hIcd : ∀ t, HasDerivAt Ic (D t * cc t) t :=
    household_hasDerivAt_integral (hDc.mul hccc)
  have hIwd : ∀ t, HasDerivAt Iw (D t * ww t) t :=
    household_hasDerivAt_integral (hDc.mul hwwc)
  -- integrability of the discounted wage
  have hrlim : Tendsto (fun t => r t - (g + n)) atTop (𝓝 (ρ - n - (1 - θ) * g)) := by
    have h := hrlim0.sub_const (g + n)
    rwa [show ρ + θ * g - (g + n) = ρ - n - (1 - θ) * g by ring] at h
  have hwwlim : Tendsto ww atTop
      (𝓝 (f (cassSteady P) - deriv f (cassSteady P) * cassSteady P)) := by
    have hfc := (P.f_diff _ hspec.1).continuousAt.tendsto.comp (hkj j)
    have hfpl := (P.f_prime_cont.continuousAt (Ioi_mem_nhds hspec.1)).tendsto.comp (hkj j)
    refine (hfc.sub (hfpl.mul (hkj j))).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hww, Function.comp, hkk_eq t ht]
  have hdpos : 0 < ρ - n - (1 - θ) * g := P.d_pos
  set bb := (ρ - n - (1 - θ) * g) / 2 with hbb
  have hbpos : 0 < bb := by positivity
  have hev := (hrlim.eventually (eventually_ge_nhds (show bb < ρ - n - (1 - θ) * g by
    rw [hbb]; linarith))).and (hwwlim.abs.eventually (eventually_le_nhds
      (lt_add_one |f (cassSteady P) - deriv f (cassSteady P) * cassSteady P|)))
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hev
  set T := max T0 0 with hT
  have hT0le : T0 ≤ T := le_max_left _ _
  have hTnn : 0 ≤ T := le_max_right _ _
  have hintw : IntegrableOn (fun t => D t * ww t) (Ioi 0) :=
    capitalFlows_integrableOn_Ioi hDc hwwc hTnn hbpos (fun t => (hDpos t).le)
      (capitalFlows_discount_decay (n' := g + n) (T := T) E.rcont
        fun t ht => (hT0 t (hT0le.trans ht)).1)
      (fun t ht => (hT0 t (hT0le.trans ht)).2)
  set Hw := ∫ t in Ioi 0, D t * ww t with hHw
  have hIwlim : Tendsto Iw atTop (𝓝 Hw) :=
    intervalIntegral_tendsto_integral_Ioi 0 hintw tendsto_id
  have hHeq : capitalFlows_humanWealth f δ g n (k j) = Hw := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    simp only [hww, hkk_eq t ht0]
    rw [Acemoglu.EndogenousGrowth.ak_discount_congr (r' := r)
      (fun s hs => (hr_eq s hs).symm) ht0]
  -- the integrated household budget
  set Φ : ℝ → ℝ := fun t => D t * (k j t + a j t) - Iw t + Ic t with hΦ
  have hΦd : ∀ t, 0 ≤ t → HasDerivAt Φ 0 t := by
    intro t ht
    refine (((hDd t).mul ((E.capital j t ht).add (E.assets j t ht))).sub (hIwd t) |>.add
      (hIcd t)).congr_deriv ?_
    rw [hcc_eq t ht, hr_eq t ht]
    simp only [hww, hkk_eq t ht, Pi.add_apply]
    ring
  have hΦc := capitalFlows_const_of_deriv_zero hΦd
  have hΦ0 : Φ 0 = w0 j := by
    simp only [hΦ, hD, household_discount_zero, one_mul, hIw, hIc,
      intervalIntegral.integral_same, sub_zero, add_zero, E.init j]
  have hDKA : Tendsto (fun t => D t * (k j t + a j t)) atTop (𝓝 0) := by
    have h := (E.tvc j).add (E.npg j)
    rw [add_zero] at h
    exact h.congr fun t => by ring
  have hIclim : Tendsto Ic atTop (𝓝 (w0 j + Hw)) := by
    have h := ((tendsto_const_nhds (x := w0 j)).sub hDKA).add hIwlim
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hΦc t ht
    rw [hΦ0] at this
    simp only [hΦ] at this
    linarith
  have hpos : ∀ t, 0 ≤ t → 0 < D t * cc t := fun t ht =>
    mul_pos (hDpos t) (by rw [hcc_eq t ht]; exact E.cpos j t ht)
  have h1 : 0 < Ic 1 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hDc.mul hccc).intervalIntegrable _ _)
      (fun t ht => hpos t ht.1.le) zero_lt_one
  rw [hHeq]
  refine h1.trans_le (ge_of_tendsto hIclim ?_)
  filter_upwards [eventually_ge_atTop 1] with t ht
  have e : (∫ s in (0 : ℝ)..1, D s * cc s) + (∫ s in (1 : ℝ)..t, D s * cc s) =
      ∫ s in (0 : ℝ)..t, D s * cc s := intervalIntegral.integral_add_adjacent_intervals
    ((hDc.mul hccc).intervalIntegrable 0 1) ((hDc.mul hccc).intervalIntegrable 1 t)
  have : 0 ≤ ∫ u in (1 : ℝ)..t, D u * cc u :=
    intervalIntegral.integral_nonneg ht fun u hu => (hpos u (by linarith [hu.1])).le
  change ∫ s in (0 : ℝ)..1, D s * cc s ≤ ∫ s in (0 : ℝ)..t, D s * cc s
  linarith

/-- Acemoglu, **Proposition 19.3**, MS p. 756 (existence, exact condition): with positive
initial world capital, a world equilibrium with free capital flows from `w₀` exists iff every
country is solvent, `w₀_j + H > 0`, `H` the human wealth along the world saddle path
(`proposition_19_3_exists`, `proposition_19_3_needs_solvency`). -/
theorem proposition_19_3_exists_iff [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ))
    (hA : ∀ j, 0 < A j) (hK0 : 0 < (∑ j, A j * w0 j) / ∑ j, A j) :
    (∃ (r : ℝ → ℝ) (k c a b : ι → ℝ → ℝ),
      capitalFlows_Equilibrium f θ n g δ (fun _ => ρ) A w0 r k c a b) ↔
    ∀ ks cs μs : ℝ → ℝ, AKMM.ContinuousTime.ramseyPhaseSolution f
        (AKMM.ContinuousTime.crraUtility θ) (ρ - n - (1 - θ) * g) (n + g + δ) ks cs μs →
      (∀ t, 0 ≤ t → 0 < ks t) → ks 0 = (∑ j, A j * w0 j) / ∑ j, A j →
      Tendsto (fun T => Real.exp (-(ρ - n - (1 - θ) * g) * T) *
        deriv (AKMM.ContinuousTime.crraUtility θ) (cs T) * ks T) atTop (𝓝 0) →
      ∀ j, 0 < w0 j + capitalFlows_humanWealth f δ g n ks := by
  refine ⟨fun ⟨r, k, c, a, b, E⟩ ks cs μs hsol hks h0 htvc j => ?_,
    proposition_19_3_exists hθ hθ1 P hA hK0⟩
  have hsolv := proposition_19_3_needs_solvency hθ hθ1 P hA E j
  obtain ⟨hsolw, hKpos, htvcw, -, -⟩ := capitalFlows_world hθ hθ1 P hA E
  obtain ⟨ks1, cs1, μs1, -, -, -, -, -, -, -, -, -, -, huniq⟩ := proposition_8_7 hθ hθ1 P hK0
  have hcom := capitalFlows_common P hA E
  have hk0 := (proposition_19_3 hθ hθ1 P hA E).1
  have heq : ∀ t, 0 ≤ t → ks t = k j t := fun t ht => by
    have e1 := (huniq ks cs μs hsol hks h0 (Or.inl htvc) t ht).1
    have e2 := (huniq _ _ _ hsolw hKpos hk0 (Or.inl htvcw) t ht).1
    rw [e1, ← e2, hcom j t ht]
  have hH : capitalFlows_humanWealth f δ g n ks = capitalFlows_humanWealth f δ g n (k j) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    simp only [heq t ht0]
    rw [Acemoglu.EndogenousGrowth.ak_discount_congr (r' := fun s => deriv f (k j s) - δ)
      (fun s hs => by simp only [heq s hs]) ht0]
  rw [hH]
  exact hsolv

/-- A closed instance of `proposition_19_3_exists_of_pos` away from the steady state: two
countries with initial wealth `1` and `2`, `f(k) = k^{1/2}`, `θ = 2`, `ρ = g = 1`,
`n = δ = 0`, `A_j = 1`. -/
theorem proposition_19_3_exists_cobbDouglas :
    ∃ (r : ℝ → ℝ) (k c a b : Fin 2 → ℝ → ℝ),
      capitalFlows_Equilibrium (fun x : ℝ => x ^ (1 / 2 : ℝ)) 2 0 1 0 (fun _ => 1) (fun _ => 1)
        ![1, 2] r k c a b := by
  have P0 := (proposition_8_4_hypotheses_cobbDouglas_crra (α := 1 / 2) (θ := 2) (ρ := 3) (n := 1)
    (δ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1
  have e1 : (3 : ℝ) - 1 = 1 - 0 - (1 - 2) * 1 := by norm_num
  have e2 : (1 : ℝ) + 0 = 0 + 1 + 0 := by norm_num
  rw [e1, e2] at P0
  exact proposition_19_3_exists_of_pos (A := fun _ : Fin 2 => (1 : ℝ)) (by norm_num)
    (by norm_num) P0 (fun _ => one_pos) (fun j => by fin_cases j <;> norm_num)

end CapitalFlowsExistence

end Acemoglu.TradeAndGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Growth in a Heckscher–Ohlin world (Acemoglu §19.3, Ventura 1997)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, §19.3 (MS pp. 760–770), and
Exercises 19.8–19.10 (pp. 802–803). Each country turns labour into a labour-intensive and
capital into a capital-intensive intermediate, both freely traded; there is no international
borrowing.

* Conditional factor-price equalisation `heckscherOhlin_conditional_fpe`; (19.15)
  `equation_19_15`; `heckscherOhlin_wage_pos`.
* `heckscherOhlin_Equilibrium` (FOC form: (19.11)–(19.13), Euler, transversality) and
  `heckscherOhlin_Stationary`; `heckscherOhlin_budget` (each country faces an `AK` budget at the
  world rental rate); `heckscherOhlin_household` (household optimality, Chapter 8).
* **Proposition 19.5** `proposition_19_5`, with the book's relative-demand argument
  `proposition_19_5_ratio`.
* **Proposition 19.6** `proposition_19_6` (world averages obey the closed-economy laws of
  motion); the misprint "`r = p^K`": `proposition_19_6_printed_false`.
* **Proposition 19.7** `proposition_19_7` ((19.16)–(19.18)) and `proposition_19_7_exists` (every
  capital distribution with the right total is a steady state).
* `heckscherOhlin_world`: the world per unit of effective labour is a Ramsey economy;
  **Proposition 19.8** `proposition_19_8` (global saddle-path stability, including every
  country's capital and consumption).
* **Proposition 19.9** `proposition_19_9` (small country at exogenous prices: optimal plan,
  uniqueness, growth `(ρ − ρ')/θ`), `proposition_19_9_medium_run`; false for finite `J` with
  endogenous prices: `proposition_19_9_printed_false`.
* Exercises 19.8 `exercise_19_8`, 19.9 `exercise_19_9`, 19.10 `exercise_19_10_1`,
  `exercise_19_10_2`.
-/

namespace Acemoglu.TradeAndGrowth

open MeasureTheory Filter Topology Set RamseyCassKoopmans Acemoglu.NeoclassicalGrowth

section HeckscherOhlinTechnology

/-- Acemoglu, §19.3, MS p. 762: **conditional factor-price equalisation.** A competitive
producer of an intermediate with the linear technology `Y = A·X` (labour-intensive: `A = A_j`,
`X = L`; capital-intensive: `A = 1`, `X = K`) selling at the world price `p` and paying the
factor price `w` makes profit `(pA − w)X`; if it supplies a positive quantity `X̄` and this
maximises profit over `X ≥ 0`, then `w = A p`. So `w_j = A_jp^L` and `R_j = p^K`. -/
theorem heckscherOhlin_conditional_fpe {p w Aj Xbar : ℝ} (hX : 0 < Xbar)
    (hmax : ∀ X, 0 ≤ X → (p * Aj - w) * X ≤ (p * Aj - w) * Xbar) : w = Aj * p := by
  have h0 := hmax 0 le_rfl
  have h2 := hmax (2 * Xbar) (by positivity)
  rw [mul_zero] at h0
  have h3 : (p * Aj - w) * Xbar ≤ 0 := by nlinarith
  have h4 : 0 ≤ p * Aj - w := by
    by_contra h; have h := not_le.mp h; nlinarith
  have h5 : p * Aj - w ≤ 0 := by
    by_contra h; have h := not_le.mp h; nlinarith
  linarith

/-- Acemoglu, (19.15), MS p. 764: with constant returns to scale,
`F(X^K, X^L) = X^L F(X^K/X^L, 1) = X^L f(x)`, `x = X^K/X^L`. -/
theorem equation_19_15 {F : ℝ → ℝ → ℝ} (hF : ∀ s x y, 0 < s → F (s * x) (s * y) = s * F x y)
    {XK XL : ℝ} (hXL : 0 < XL) : F XK XL = XL * F (XK / XL) 1 := by
  rw [← hF XL (XK / XL) 1 hXL, mul_one, mul_div_cancel₀ _ hXL.ne']

/-- Under strict concavity with `f(0) = 0`, the labour-intermediate price
`f(x) − xf'(x)` is positive at every `x > 0`. -/
theorem heckscherOhlin_wage_pos {f : ℝ → ℝ} (hconc : StrictConcaveOn ℝ (Ici 0) f)
    (hzero : f 0 = 0) {x : ℝ} (hx : 0 < x) (hd : DifferentiableAt ℝ f x) :
    0 < f x - x * deriv f x := by
  have h := hconc.deriv_lt_slope (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx hd
  rw [slope_def_field, hzero, sub_zero, sub_zero, lt_div_iff₀ hx] at h
  linarith

/-- Acemoglu, Proposition 19.5, proof, MS p. 765: the relative demand `f'(x)/(f(x) − xf'(x))`
for capital-intensive intermediates is strictly decreasing in `x > 0` (strictly concave `f`
with `f(0) = 0`, `f' > 0`), so a world price ratio `p^K/p^L` determines a unique intensity. -/
theorem proposition_19_5_ratio {f : ℝ → ℝ} (hconc : StrictConcaveOn ℝ (Ici 0) f)
    (hzero : f 0 = 0) (hdiff : ∀ x, 0 < x → DifferentiableAt ℝ f x)
    (hpos : ∀ x, 0 < x → 0 < deriv f x) :
    StrictAntiOn (fun x => deriv f x / (f x - x * deriv f x)) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hanti : StrictAntiOn (deriv f) (Ioi 0) :=
    (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).strictAntiOn_deriv fun z hz => hdiff z hz
  have hd : deriv f y < deriv f x := hanti hx hy hxy
  have hwx := heckscherOhlin_wage_pos hconc hzero hx' (hdiff x hx')
  have hw : f x - x * deriv f x < f y - y * deriv f y := by
    have h := (hconc.concaveOn.subset Ioi_subset_Ici_self (convex_Ioi 0)).deriv_le_slope hx hy hxy
      (hdiff y hy')
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at h
    nlinarith
  have hfy := hpos y hy'
  have hfx := hpos x hx'
  simp only
  rw [div_lt_div_iff₀ (by linarith) hwx]
  nlinarith

end HeckscherOhlinTechnology

section HeckscherOhlinEquilibrium

variable {ι : Type} [Fintype ι] (f : ℝ → ℝ) (θ n δ : ℝ) (ρ A : ι → ℝ)

/-- Acemoglu, §19.3, MS pp. 760–765: a **world equilibrium of the Heckscher–Ohlin model** in
per-capita terms (common population `L = e^{nt}`, no international borrowing), in
first-order-condition form. Country `j` has capital per worker `k_j`, consumption `c_j`, and
uses `x^K_j, x^L_j` units per worker of the capital- and labour-intensive intermediates, which
trade freely at world prices `p^K, p^L` (final good numeraire):
* `focK`, `focL`: competitive final-good producers, `F_K = f'(x) = p^K`,
  `F_L = f(x) − xf'(x) = p^L`, `x = x^K/x^L` ((19.15));
* `trade`: balanced trade (19.11), `p^K(x^K − k) + p^L(x^L − A_j) = 0`;
* `capital`: (19.12) per worker, `k̇_j = x^L_jf(x_j) − c_j − (n + δ)k_j`;
* `euler`: `ċ_j/c_j = (p^K − δ − ρ_j)/θ` (interest rate (19.10) `r = p^K − δ`);
* `tvc`: the household transversality condition `e^{−(ρ_j−n)t}c_j^{−θ}k_j → 0`;
* `clearL`, `clearK`: world market clearing (19.13).
Household optimality given these conditions is `heckscherOhlin_household`. -/
structure heckscherOhlin_Equilibrium (pK pL : ℝ → ℝ) (k c xK xL : ι → ℝ → ℝ) : Prop where
  pcont : Continuous pK
  kpos : ∀ j t, 0 ≤ t → 0 ≤ k j t
  xKpos : ∀ j t, 0 ≤ t → 0 < xK j t
  xLpos : ∀ j t, 0 ≤ t → 0 < xL j t
  focK : ∀ j t, 0 ≤ t → deriv f (xK j t / xL j t) = pK t
  focL : ∀ j t, 0 ≤ t →
    f (xK j t / xL j t) - xK j t / xL j t * deriv f (xK j t / xL j t) = pL t
  trade : ∀ j t, 0 ≤ t → pK t * (xK j t - k j t) + pL t * (xL j t - A j) = 0
  capital : ∀ j t, 0 ≤ t →
    HasDerivAt (k j) (xL j t * f (xK j t / xL j t) - c j t - (n + δ) * k j t) t
  cpos : ∀ j t, 0 ≤ t → 0 < c j t
  ccont : ∀ j, ContinuousOn (c j) (Ici 0)
  euler : ∀ j t, 0 ≤ t → HasDerivAt (c j) (c j t * ((pK t - δ - ρ j) / θ)) t
  tvc : ∀ j, Tendsto (fun t => Real.exp (-(ρ j - n) * t) * c j t ^ (-θ) * k j t) atTop (𝓝 0)
  clearL : ∀ t, 0 ≤ t → ∑ j, xL j t = ∑ j, A j
  clearK : ∀ t, 0 ≤ t → ∑ j, xK j t = ∑ j, k j t

/-- Acemoglu, §19.3, MS p. 765: a steady-state world equilibrium (all quantities and prices
constant). -/
def heckscherOhlin_Stationary (pK pL : ℝ → ℝ) (k c xK xL : ι → ℝ → ℝ) : Prop :=
  (∀ t, pK t = pK 0 ∧ pL t = pL 0) ∧
    ∀ j t, k j t = k j 0 ∧ c j t = c j 0 ∧ xK j t = xK j 0 ∧ xL j t = xL j 0

end HeckscherOhlinEquilibrium

section HeckscherOhlinWorld

variable {ι : Type} [Fintype ι] {f : ℝ → ℝ} {θ n δ : ℝ} {ρ A : ι → ℝ}

/-- Acemoglu, **Proposition 19.5**, MS p. 765. If every country's final-good producers face the
same price `p^K` with `f'(x_j) = p^K` (`f` strictly concave and differentiable on `(0, ∞)`),
intermediate markets clear (`Σ x^L_j = Σ A_j`, `Σ x^K_j = Σ k_j`) and `Σ A_j > 0`, then the
capital-intermediate intensities are equal across countries and equal to
`Σ_j k_j/Σ_j A_j`. -/
theorem proposition_19_5 [Nonempty ι] (hconc : StrictConcaveOn ℝ (Ioi 0) f)
    (hdiff : ∀ x, 0 < x → DifferentiableAt ℝ f x) {pK : ℝ} {k Aj xK xL : ι → ℝ}
    (hxK : ∀ j, 0 < xK j) (hxL : ∀ j, 0 < xL j) (hfoc : ∀ j, deriv f (xK j / xL j) = pK)
    (hL : ∑ j, xL j = ∑ j, Aj j) (hK : ∑ j, xK j = ∑ j, k j) (hA : 0 < ∑ j, Aj j) :
    ∀ j, xK j / xL j = (∑ i, k i) / ∑ i, Aj i := by
  have hanti : StrictAntiOn (deriv f) (Ioi 0) := hconc.strictAntiOn_deriv fun x hx => hdiff x hx
  obtain j0 : ι := Classical.arbitrary ι
  have heq : ∀ j, xK j / xL j = xK j0 / xL j0 := fun j =>
    hanti.injOn (div_pos (hxK j) (hxL j)) (div_pos (hxK j0) (hxL j0))
      ((hfoc j).trans (hfoc j0).symm)
  have hxK' : ∀ j, xK j = xK j0 / xL j0 * xL j := fun j => by
    rw [← heq j]; field_simp [(hxL j).ne']
  have hsum : ∑ i, k i = xK j0 / xL j0 * ∑ i, Aj i := by
    rw [← hK, ← hL, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hxK' j
  intro j
  rw [heq j, hsum]
  field_simp

/-- Acemoglu, Proposition 19.6, proof, MS p. 766 (from (19.11), (19.12) and the FOCs): country
`j`'s capital per worker obeys `k̇_j = p^Kk_j + p^LA_j − c_j − (n + δ)k_j`: it faces an `AK`
technology at the world rental rate. -/
theorem heckscherOhlin_budget {pK pL : ℝ → ℝ} {k c xK xL : ι → ℝ → ℝ}
    (E : heckscherOhlin_Equilibrium f θ n δ ρ A pK pL k c xK xL) (j : ι) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (k j) ((pK t - δ - n) * k j t + pL t * A j - c j t) t := by
  have hL := E.xLpos j t ht
  have e : xL j t * f (xK j t / xL j t) = pK t * k j t + pL t * A j := by
    have h1 := E.focL j t ht
    rw [E.focK j t ht] at h1
    have h2 := E.trade j t ht
    have : f (xK j t / xL j t) = pL t + xK j t / xL j t * pK t := by linarith
    rw [this]
    field_simp
    linarith
  convert E.capital j t ht using 1
  rw [e]
  ring

/-- Acemoglu, §19.3, MS p. 765: **each country's plan is optimal for its household**, given
world prices: with `0 < θ ≠ 1`, `(k_j, c_j)` maximises (19.14) subject to
`k̇ = (r − n)k + w_j − c`, `r = p^K − δ` (19.10), `w_j = p^LA_j`, and the no-Ponzi condition
(Chapter 8's `household_sufficiency`). -/
theorem heckscherOhlin_household (hθ : 0 < θ) (hθ1 : θ ≠ 1) {pK pL : ℝ → ℝ}
    {k c xK xL : ι → ℝ → ℝ} (E : heckscherOhlin_Equilibrium f θ n δ ρ A pK pL k c xK xL)
    (j : ι) :
    HouseholdOptimal (ρ j) n (AKMM.ContinuousTime.crraUtility θ) (fun t => pK t - δ)
      (fun t => pL t * A j) (k j 0) (k j) (c j) := by
  have hconc : ConcaveOn ℝ (Ioi 0) (AKMM.ContinuousTime.crraUtility θ) :=
    (Acemoglu.EndogenousGrowth.ak_crra_strictConcaveOn hθ hθ1).concaveOn
  have hu : ∀ y, 0 < y → HasDerivAt (AKMM.ContinuousTime.crraUtility θ) (y ^ (-θ)) y :=
    fun y hy => Acemoglu.EndogenousGrowth.ak_crra_hasDerivAt hθ1 hy
  have h812 : ∀ t, 0 ≤ t → HasDerivAt (fun s => c j s ^ (-θ))
      (-((pK t - δ) - ρ j) * c j t ^ (-θ)) t := fun t ht => by
    convert capitalFlows_marginal_hasDerivAt (θ := θ) (E.cpos j t ht) (E.euler j t ht) using 1
    field_simp
  refine (household_sufficiency (E.pcont.sub continuous_const) hconc hu
    (fun y hy => Real.rpow_pos_of_pos hy _) rfl (E.cpos j) (E.ccont j)
    (fun t ht => by convert heckscherOhlin_budget E j ht using 1) (fun t _ => rfl) h812
    (E.tvc j)).2

/-- Acemoglu, **Proposition 19.6**, MS p. 766, corrected. With a common discount rate `ρ`, `f`
strictly concave and differentiable, `A_j > 0`, the world averages `c = (1/J)Σc_j`,
`k = (1/J)Σk_j` and `A = (1/J)ΣA_j` obey the closed-economy laws of motion
`ċ/c = (f'(k/A) − δ − ρ)/θ` and `k̇ = Af(k/A) − c − (n + δ)k`, with `p^K = f'(k/A)`. Here the
world interest rate is `r = p^K − δ` ((19.10)); the book's "`r(t) = p^K(t)`" is a misprint
(`proposition_19_6_printed_false`). -/
theorem proposition_19_6 [Nonempty ι] {ρ0 : ℝ} (hconc : StrictConcaveOn ℝ (Ioi 0) f)
    (hdiff : ∀ x, 0 < x → DifferentiableAt ℝ f x) (hA : ∀ j, 0 < A j) {pK pL : ℝ → ℝ}
    {k c xK xL : ι → ℝ → ℝ}
    (E : heckscherOhlin_Equilibrium f θ n δ (fun _ => ρ0) A pK pL k c xK xL) {t : ℝ}
    (ht : 0 ≤ t) :
    let J : ℝ := Fintype.card ι
    let cbar := fun s => (∑ j, c j s) / J
    let kbar := fun s => (∑ j, k j s) / J
    let Abar := (∑ j, A j) / J
    pK t = deriv f (kbar t / Abar) ∧
      HasDerivAt cbar (cbar t * ((deriv f (kbar t / Abar) - δ - ρ0) / θ)) t ∧
      HasDerivAt kbar (Abar * f (kbar t / Abar) - cbar t - (n + δ) * kbar t) t := by
  intro J cbar kbar Abar
  have hJ : (0 : ℝ) < J := by simp only [J]; exact_mod_cast Fintype.card_pos
  have hsum : 0 < ∑ j, A j := Finset.sum_pos (fun j _ => hA j) Finset.univ_nonempty
  have hx := proposition_19_5 hconc hdiff (fun j => E.xKpos j t ht) (fun j => E.xLpos j t ht)
    (fun j => E.focK j t ht) (E.clearL t ht) (E.clearK t ht) hsum
  obtain j0 : ι := Classical.arbitrary ι
  have hratio : kbar t / Abar = (∑ j, k j t) / ∑ j, A j := by
    simp only [kbar, Abar]; field_simp
  have hpK : pK t = deriv f (kbar t / Abar) := by
    rw [hratio, ← hx j0, E.focK j0 t ht]
  have hpL : pL t = f (kbar t / Abar) - kbar t / Abar * deriv f (kbar t / Abar) := by
    rw [hratio, ← hx j0, E.focL j0 t ht]
  refine ⟨hpK, ?_, ?_⟩
  · have h := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => E.euler j t ht).div_const J
    convert h using 1
    simp only [cbar]
    rw [← hpK, Finset.sum_div, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have h := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      heckscherOhlin_budget E j ht).div_const J
    convert h using 1
    have e : ∑ j, ((pK t - δ - n) * k j t + pL t * A j - c j t) =
        (pK t - δ - n) * ∑ j, k j t + pL t * ∑ j, A j - ∑ j, c j t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [e, hpL, hpK]
    have hf : Abar * f (kbar t / Abar) = Abar * (f (kbar t / Abar) -
        kbar t / Abar * deriv f (kbar t / Abar)) + kbar t * deriv f (kbar t / Abar) := by
      have : Abar ≠ 0 := by simp only [Abar]; positivity
      field_simp
      ring
    rw [hf]
    simp only [cbar, kbar, Abar]
    field_simp
    ring

/-- Acemoglu, Proposition 19.6, MS p. 766, the printed "`r(t) = p^K(t)` is the world interest
rate" is a misprint (with (19.10) `r = p^K − δ`): if `δ ≠ 0`, the household Euler equation with
`r = p^K`, `ċ_j/c_j = (p^K − ρ_j)/θ`, fails at every date of every equilibrium. -/
theorem proposition_19_6_printed_false (hθ : 0 < θ) (hδ : δ ≠ 0) {pK pL : ℝ → ℝ}
    {k c xK xL : ι → ℝ → ℝ} (E : heckscherOhlin_Equilibrium f θ n δ ρ A pK pL k c xK xL)
    (j : ι) {t : ℝ} (ht : 0 ≤ t) : ¬ HasDerivAt (c j) (c j t * ((pK t - ρ j) / θ)) t := by
  intro h
  have h1 := h.unique (E.euler j t ht)
  have hc := E.cpos j t ht
  have : (pK t - ρ j) / θ = (pK t - δ - ρ j) / θ := mul_left_cancel₀ hc.ne' h1
  rw [div_left_inj' hθ.ne'] at this
  exact hδ (by linarith)

/-- In a steady state, constant consumption in country `j` forces `p^K = ρ_j + δ`. -/
theorem heckscherOhlin_stationary_price (hθ : 0 < θ) {pK pL : ℝ → ℝ} {k c xK xL : ι → ℝ → ℝ}
    (E : heckscherOhlin_Equilibrium f θ n δ ρ A pK pL k c xK xL)
    (hS : heckscherOhlin_Stationary pK pL k c xK xL) (j : ι) :
    ∀ t, 0 ≤ t → pK t = ρ j + δ := by
  intro t ht
  have hfun : c j = fun _ => c j 0 := funext fun s => (hS.2 j s).2.1
  have h := E.euler j t ht
  rw [hfun] at h
  have h0 := h.unique (hasDerivAt_const t (c j 0))
  have hc0 := E.cpos j 0 le_rfl
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 hc0.ne'
  · rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · linarith
    · exact absurd h1 hθ.ne'

/-- Acemoglu, **Proposition 19.7**, MS p. 767. Common discount rate `ρ`, `θ > 0`, the Cass
primitives `P` for `(d, m) = (ρ − n, n + δ)` (Assumptions 1–2, Inada, `ρ > n`), `A_j > 0`. In
every steady-state world equilibrium: (19.18) `p^K* = ρ + δ`; (19.16) every country's
intensity is `x* = (f')⁻¹(ρ + δ)`, the unique positive solution; (19.17) `x* = Σk_j/ΣA_j`, i.e.
average capital per worker is `k* = Ax*`; `p^L* = f(x*) − x*f'(x*)`; and each country consumes
`c_j = (ρ − n)k_j + p^L*A_j`. Prices, intensities and world averages are unique; the
distribution of capital across countries is not pinned down by the steady-state conditions
(every distribution with the right total is a steady state, `proposition_19_7_exists`): it is
determined by initial conditions. -/
theorem proposition_19_7 [Nonempty ι] {ρ0 : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ0 - n) (n + δ))
    (hA : ∀ j, 0 < A j) {pK pL : ℝ → ℝ} {k c xK xL : ι → ℝ → ℝ}
    (E : heckscherOhlin_Equilibrium f θ n δ (fun _ => ρ0) A pK pL k c xK xL)
    (hS : heckscherOhlin_Stationary pK pL k c xK xL) :
    (∀ t, 0 ≤ t → pK t = ρ0 + δ) ∧
      (∃! x : ℝ, 0 < x ∧ deriv f x = ρ0 + δ) ∧ deriv f (cassSteady P) = ρ0 + δ ∧
      (∀ j t, 0 ≤ t → xK j t / xL j t = cassSteady P) ∧
      (∑ j, k j 0) / (∑ j, A j) = cassSteady P ∧
      (∀ t, 0 ≤ t → pL t = f (cassSteady P) - cassSteady P * deriv f (cassSteady P)) ∧
      ∀ j t, 0 ≤ t → k j t = k j 0 ∧ c j t = (ρ0 - n) * k j 0 + pL 0 * A j := by
  have hsum : 0 < ∑ j, A j := Finset.sum_pos (fun j _ => hA j) Finset.univ_nonempty
  have hspec := cassSteady_spec P
  have hdm : ρ0 - n + (n + δ) = ρ0 + δ := by ring
  have hp : ∀ t, 0 ≤ t → pK t = ρ0 + δ := fun t ht =>
    heckscherOhlin_stationary_price hθ E hS (Classical.arbitrary ι) t ht
  have hx : ∀ j t, 0 ≤ t → xK j t / xL j t = cassSteady P := fun j t ht =>
    (cassSteady_eq P (div_pos (E.xKpos j t ht) (E.xLpos j t ht))
      (by rw [E.focK j t ht, hp t ht, hdm])).symm
  have hconc : StrictConcaveOn ℝ (Ioi 0) f := P.f_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)
  obtain j0 : ι := Classical.arbitrary ι
  have h195 := proposition_19_5 hconc P.f_diff (fun j => E.xKpos j 0 le_rfl)
    (fun j => E.xLpos j 0 le_rfl) (fun j => E.focK j 0 le_rfl) (E.clearL 0 le_rfl)
    (E.clearK 0 le_rfl) hsum j0
  refine ⟨hp, by rw [← hdm]; exact P.existsUnique_steady, by rw [hspec.2, hdm], hx,
    by rw [← h195, hx j0 0 le_rfl], fun t ht => ?_, fun j t ht => ⟨(hS.2 j t).1, ?_⟩⟩
  · rw [← E.focL j0 t ht, hx j0 t ht]
  · have hfun : k j = fun _ => k j 0 := funext fun s => (hS.2 j s).1
    have h := heckscherOhlin_budget E j ht
    rw [hfun] at h
    have h0 := h.unique (hasDerivAt_const t (k j 0))
    rw [hp t ht, (hS.1 t).2] at h0
    linarith

/-- Acemoglu, Proposition 19.7, MS p. 767, existence: for **every** distribution `k₀_j ≥ 0` of
capital per worker with `Σk₀_j = x*ΣA_j`, the constant paths `p^K = ρ + δ`,
`p^L = f(x*) − x*f'(x*)`, `k_j = k₀_j`, `c_j = (ρ − n)k₀_j + p^LA_j`,
`x^L_j = (p^Kk₀_j + p^LA_j)/f(x*)`, `x^K_j = x*x^L_j` form a steady-state world equilibrium. -/
theorem proposition_19_7_exists {ρ0 : ℝ} (hθ : 0 < θ)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ0 - n) (n + δ))
    (hA : ∀ j, 0 < A j) {k0 : ι → ℝ} (hk0 : ∀ j, 0 ≤ k0 j)
    (htot : ∑ j, k0 j = cassSteady P * ∑ j, A j) :
    let xs := cassSteady P
    let pLs := f xs - xs * deriv f xs
    let xL := fun (j : ι) (_ : ℝ) => ((ρ0 + δ) * k0 j + pLs * A j) / f xs
    heckscherOhlin_Equilibrium f θ n δ (fun _ => ρ0) A (fun _ => ρ0 + δ) (fun _ => pLs)
        (fun j _ => k0 j) (fun j _ => (ρ0 - n) * k0 j + pLs * A j) (fun j t => xs * xL j t) xL ∧
      heckscherOhlin_Stationary (ι := ι) (fun _ => ρ0 + δ) (fun _ => pLs) (fun j _ => k0 j)
        (fun j _ => (ρ0 - n) * k0 j + pLs * A j) (fun j t => xs * xL j t) xL := by
  intro xs pLs xL
  have hspec := cassSteady_spec P
  have hxs : 0 < xs := hspec.1
  have hd : deriv f xs = ρ0 + δ := by rw [hspec.2]; ring
  have hdpos : 0 < ρ0 - n := P.d_pos
  have hpL : 0 < pLs := heckscherOhlin_wage_pos P.f_conc P.f_zero hxs (P.f_diff xs hxs)
  have hpK : 0 < ρ0 + δ := by rw [← hd]; exact P.f_prime_pos xs hxs
  have hf : f xs = (ρ0 + δ) * xs + pLs := by simp only [pLs]; rw [hd]; ring
  have hfpos : 0 < f xs := by rw [hf]; positivity
  have hxL : ∀ j, 0 < ((ρ0 + δ) * k0 j + pLs * A j) / f xs := fun j => by
    have := hA j; have := hk0 j; positivity
  have hratio : ∀ j, xs * (((ρ0 + δ) * k0 j + pLs * A j) / f xs) /
      (((ρ0 + δ) * k0 j + pLs * A j) / f xs) = xs := fun j =>
    mul_div_cancel_right₀ _ (hxL j).ne'
  have hcl : ∑ j, xL j 0 = ∑ j, A j := by
    simp only [xL]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htot,
      div_eq_iff hfpos.ne', hf]
    ring
  refine ⟨⟨continuous_const, fun j _ _ => hk0 j, fun j t _ => mul_pos hxs (hxL j),
    fun j t _ => hxL j, fun j t _ => by simp only [xL, hratio, hd],
    fun j t _ => by simp only [xL, hratio]; rfl,
    fun j t _ => ?_, fun j t _ => ?_, fun j t _ => ?_, fun j => continuousOn_const,
    fun j t _ => ?_, fun j => ?_, fun t _ => hcl, fun t _ => ?_⟩, fun _ => ⟨rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · simp only [xL]
    field_simp
    rw [hf]
    ring
  · convert hasDerivAt_const t (k0 j) using 1
    simp only [xL, hratio]
    field_simp
    ring
  · have := hA j; have := hk0 j; positivity
  · convert hasDerivAt_const t ((ρ0 - n) * k0 j + pLs * A j) using 1
    field_simp
    ring
  · have h := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hdpos).mul_const
      (((ρ0 - n) * k0 j + pLs * A j) ^ (-θ) * k0 j)
    rw [zero_mul] at h
    exact h.congr fun t => by ring
  · rw [← Finset.mul_sum, htot]
    have : ∑ j, xL j t = ∑ j, A j := hcl
    rw [this]

end HeckscherOhlinWorld

section HeckscherOhlinStability

variable {ι : Type} [Fintype ι] {f : ℝ → ℝ} {θ n δ ρ0 : ℝ} {A : ι → ℝ}

/-- World totals per unit of effective labour, `Σ_j x_j(t)/Σ_j A_j` (e.g. `k/A` and `c/A` for
the world averages of Proposition 19.6). -/
noncomputable def heckscherOhlin_perA (A : ι → ℝ) (x : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ j, x j t) / ∑ j, A j

/-- `C^{−θ} = λ^θ(λC)^{−θ}` for `λ, C > 0`. -/
theorem heckscherOhlin_rpow_scale {lam C θ : ℝ} (hl : 0 < lam) (hC : 0 < C) :
    C ^ (-θ) = lam ^ θ * (lam * C) ^ (-θ) := by
  rw [Real.mul_rpow hl.le hC.le, ← mul_assoc, Real.rpow_neg hl.le, mul_inv_cancel₀
    (Real.rpow_pos_of_pos hl θ).ne', one_mul]

/-- Acemoglu, Propositions 19.6 and 19.8, MS pp. 766–768: **the Heckscher–Ohlin world is one
Ramsey economy.** World capital and consumption per unit of effective labour,
`k̂ = Σk_j/ΣA_j = k/A`, `ĉ = Σc_j/ΣA_j`, solve the Ramsey system with `(d, m) = (ρ − n, n + δ)`
and the transversality condition; `p^K = f'(k̂)`, `p^L = f(k̂) − k̂f'(k̂)`; every country's
consumption is a constant multiple of `ĉ`. -/
theorem heckscherOhlin_world [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ0 - n) (n + δ))
    (hA : ∀ j, 0 < A j) {pK pL : ℝ → ℝ} {k c xK xL : ι → ℝ → ℝ}
    (E : heckscherOhlin_Equilibrium f θ n δ (fun _ => ρ0) A pK pL k c xK xL) :
    AKMM.ContinuousTime.ramseyPhaseSolution f (AKMM.ContinuousTime.crraUtility θ) (ρ0 - n)
        (n + δ) (heckscherOhlin_perA A k) (heckscherOhlin_perA A c)
        (fun t => Real.exp (-(ρ0 - n) * t) * heckscherOhlin_perA A c t ^ (-θ)) ∧
      (∀ t, 0 ≤ t → 0 < heckscherOhlin_perA A k t) ∧
      Tendsto (fun T => Real.exp (-(ρ0 - n) * T) *
        deriv (AKMM.ContinuousTime.crraUtility θ) (heckscherOhlin_perA A c T) *
        heckscherOhlin_perA A k T) atTop (𝓝 0) ∧
      (∀ t, 0 ≤ t → pK t = deriv f (heckscherOhlin_perA A k t)) ∧
      (∀ t, 0 ≤ t → pL t = f (heckscherOhlin_perA A k t) -
        heckscherOhlin_perA A k t * deriv f (heckscherOhlin_perA A k t)) ∧
      (∀ t, 0 ≤ t → HasDerivAt (heckscherOhlin_perA A c)
        (heckscherOhlin_perA A c t * ((pK t - δ - ρ0) / θ)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt (heckscherOhlin_perA A k)
        ((pK t - δ - n) * heckscherOhlin_perA A k t + pL t - heckscherOhlin_perA A c t) t) ∧
      ∀ j t, 0 ≤ t → c j t = c j 0 / heckscherOhlin_perA A c 0 * heckscherOhlin_perA A c t := by
  have hsum : 0 < ∑ j, A j := Finset.sum_pos (fun j _ => hA j) Finset.univ_nonempty
  have hconc : StrictConcaveOn ℝ (Ioi 0) f := P.f_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)
  obtain j0 : ι := Classical.arbitrary ι
  have hx : ∀ t, 0 ≤ t → xK j0 t / xL j0 t = heckscherOhlin_perA A k t := fun t ht =>
    proposition_19_5 hconc P.f_diff (fun j => E.xKpos j t ht) (fun j => E.xLpos j t ht)
      (fun j => E.focK j t ht) (E.clearL t ht) (E.clearK t ht) hsum j0
  have hKpos : ∀ t, 0 ≤ t → 0 < heckscherOhlin_perA A k t := fun t ht =>
    (hx t ht) ▸ div_pos (E.xKpos j0 t ht) (E.xLpos j0 t ht)
  have hCpos : ∀ t, 0 ≤ t → 0 < heckscherOhlin_perA A c t := fun t ht =>
    div_pos (Finset.sum_pos (fun i _ => E.cpos i t ht) Finset.univ_nonempty) hsum
  have hpK : ∀ t, 0 ≤ t → pK t = deriv f (heckscherOhlin_perA A k t) := fun t ht => by
    rw [← hx t ht, E.focK j0 t ht]
  have hpL : ∀ t, 0 ≤ t → pL t = f (heckscherOhlin_perA A k t) -
      heckscherOhlin_perA A k t * deriv f (heckscherOhlin_perA A k t) := fun t ht => by
    rw [← hx t ht, E.focL j0 t ht]
  have hCd : ∀ t, 0 ≤ t → HasDerivAt (heckscherOhlin_perA A c)
      (heckscherOhlin_perA A c t * ((pK t - δ - ρ0) / θ)) t := fun t ht => by
    have h : HasDerivAt (heckscherOhlin_perA A c) _ t :=
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => E.euler j t ht).div_const (∑ j, A j)
    convert h using 1
    simp only [heckscherOhlin_perA]
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hKd : ∀ t, 0 ≤ t → HasDerivAt (heckscherOhlin_perA A k)
      ((pK t - δ - n) * heckscherOhlin_perA A k t + pL t - heckscherOhlin_perA A c t) t :=
    fun t ht => by
    have h : HasDerivAt (heckscherOhlin_perA A k) _ t := (HasDerivAt.fun_sum
      (u := Finset.univ) fun j _ => heckscherOhlin_budget E j ht).div_const (∑ j, A j)
    convert h using 1
    have e : ∑ j, ((pK t - δ - n) * k j t + pL t * A j - c j t) =
        (pK t - δ - n) * ∑ j, k j t + pL t * ∑ j, A j - ∑ j, c j t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [e]
    simp only [heckscherOhlin_perA]
    field_simp
  have hcC : ∀ j t, 0 ≤ t → c j t = c j 0 / heckscherOhlin_perA A c 0 *
      heckscherOhlin_perA A c t := fun j =>
    capitalFlows_euler_ratio (r := fun t => pK t - δ) (ρ := ρ0) (θ := θ) (g := 0)
      (E.pcont.sub continuous_const)
      (fun t ht => (E.euler j t ht).congr_deriv (by ring))
      (fun t ht => (hCd t ht).congr_deriv (by ring)) (hCpos 0 le_rfl)
  have hμ : ∀ t, 0 ≤ t → HasDerivAt
      (fun t => Real.exp (-(ρ0 - n) * t) * heckscherOhlin_perA A c t ^ (-θ))
      (-((Real.exp (-(ρ0 - n) * t) * heckscherOhlin_perA A c t ^ (-θ)) *
        (deriv f (heckscherOhlin_perA A k t) - (n + δ)))) t := fun t ht => by
    have he : HasDerivAt (fun s => Real.exp (-(ρ0 - n) * s))
        (Real.exp (-(ρ0 - n) * t) * (-(ρ0 - n))) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-(ρ0 - n))).exp
    convert he.mul (capitalFlows_marginal_hasDerivAt (θ := θ) (hCpos t ht) (hCd t ht)) using 1
    rw [← hpK t ht]
    field_simp
    ring
  -- the world transversality condition, from the countries'
  have htvc : Tendsto (fun T => Real.exp (-(ρ0 - n) * T) * heckscherOhlin_perA A c T ^ (-θ) *
      heckscherOhlin_perA A k T) atTop (𝓝 0) := by
    have hlam : ∀ j, 0 < c j 0 / heckscherOhlin_perA A c 0 := fun j =>
      div_pos (E.cpos j 0 le_rfl) (hCpos 0 le_rfl)
    have h := (tendsto_finsetSum (Finset.univ : Finset ι) fun j _ =>
      (E.tvc j).const_mul ((c j 0 / heckscherOhlin_perA A c 0) ^ θ)).div_const (∑ j, A j)
    simp only [mul_zero, Finset.sum_const_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [heckscherOhlin_perA]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs := heckscherOhlin_rpow_scale (θ := θ) (hlam j) (hCpos t ht)
    simp only [heckscherOhlin_perA] at hs hcC
    rw [hcC j t ht, hs]
    ring
  refine ⟨⟨hCpos, fun t ht => (hCd t ht).continuousAt.continuousWithinAt,
    fun t ht => ?_, fun t ht => ?_, hμ⟩, hKpos, ?_, hpK, hpL, hCd, hKd, hcC⟩
  · convert hKd t ht using 1
    rw [hpK t ht, hpL t ht]
    ring
  · rw [((AKMM.ContinuousTime.continuousHamiltonian_crra_derivs hθ1 (hCpos t ht)).1).deriv]
  · refine htvc.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [((AKMM.ContinuousTime.continuousHamiltonian_crra_derivs hθ1 (hCpos t ht)).1).deriv]

/-- Acemoglu, **Proposition 19.8**, MS p. 767: **global saddle-path stability.** Common `ρ`,
`0 < θ ≠ 1`, Cass primitives `P` for `(ρ − n, n + δ)`, `A_j > 0`. In every world equilibrium
the world averages per unit of effective labour follow the Ramsey saddle path (Chapter 8's
`proposition_8_4`) and converge to the steady state of Proposition 19.7: `k/A → x*`,
`c/A → c*`, `p^K → ρ + δ`, `p^L → p^L* = f(x*) − x*f'(x*)`, every intensity `x_j → x*`; and
every country converges: `c_j → λ_jc*` with `λ_j = c_j(0)/ĉ(0)`, and
`k_j → λ_jx* + (λ_j − A_j)p^L*/(ρ − n)` (the country's transversality condition selects the
stable solution of its unstable `AK` budget, `capitalFlows_forced_limit`). -/
theorem proposition_19_8 [Nonempty ι] (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    (P : CassPrimitives f (AKMM.ContinuousTime.crraUtility θ) (ρ0 - n) (n + δ))
    (hA : ∀ j, 0 < A j) {pK pL : ℝ → ℝ} {k c xK xL : ι → ℝ → ℝ}
    (E : heckscherOhlin_Equilibrium f θ n δ (fun _ => ρ0) A pK pL k c xK xL) :
    Tendsto (heckscherOhlin_perA A k) atTop (𝓝 (cassSteady P)) ∧
      Tendsto (heckscherOhlin_perA A c) atTop (𝓝 (cassSteadyConsumption P)) ∧
      Tendsto pK atTop (𝓝 (ρ0 + δ)) ∧
      Tendsto pL atTop (𝓝 (f (cassSteady P) - cassSteady P * deriv f (cassSteady P))) ∧
      (∀ j, Tendsto (fun t => xK j t / xL j t) atTop (𝓝 (cassSteady P))) ∧
      (∀ j, Tendsto (c j) atTop
        (𝓝 (c j 0 / heckscherOhlin_perA A c 0 * cassSteadyConsumption P))) ∧
      ∀ j, Tendsto (k j) atTop (𝓝 (c j 0 / heckscherOhlin_perA A c 0 * cassSteady P +
        (c j 0 / heckscherOhlin_perA A c 0 - A j) *
          (f (cassSteady P) - cassSteady P * deriv f (cassSteady P)) / (ρ0 - n))) := by
  have hsum : 0 < ∑ j, A j := Finset.sum_pos (fun j _ => hA j) Finset.univ_nonempty
  have hspec := cassSteady_spec P
  have hdpos : 0 < ρ0 - n := P.d_pos
  have hconc : StrictConcaveOn ℝ (Ioi 0) f := P.f_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)
  obtain ⟨hsol, hKpos, htvc, hpK, hpL, hCd, hKd, hcC⟩ := heckscherOhlin_world hθ hθ1 P hA E
  obtain ⟨-, -, ks, cs, μs, h0, -, -, -, -, hlimk, hlimc, -, -, -, huniq⟩ :=
    proposition_8_4 P (saddle_crra_uprime_tendsto hθ hθ1) (hKpos 0 le_rfl)
  have hsame := huniq _ _ _ hsol hKpos rfl (Or.inl htvc)
  set xs := cassSteady P with hxs
  set pLs := f xs - xs * deriv f xs with hpLs
  have hK : Tendsto (heckscherOhlin_perA A k) atTop (𝓝 xs) :=
    hlimk.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (hsame t ht).1.symm)
  have hC : Tendsto (heckscherOhlin_perA A c) atTop (𝓝 (cassSteadyConsumption P)) :=
    hlimc.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (hsame t ht).2.symm)
  have hfp : Tendsto (fun t => deriv f (heckscherOhlin_perA A k t)) atTop (𝓝 (deriv f xs)) :=
    (P.f_prime_cont.continuousAt (Ioi_mem_nhds hspec.1)).tendsto.comp hK
  have hff : Tendsto (fun t => f (heckscherOhlin_perA A k t)) atTop (𝓝 (f xs)) :=
    (P.f_diff xs hspec.1).continuousAt.tendsto.comp hK
  have hpKlim : Tendsto pK atTop (𝓝 (ρ0 + δ)) := by
    rw [show ρ0 + δ = deriv f xs by rw [hspec.2]; ring]
    exact hfp.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (hpK t ht).symm)
  have hpLlim : Tendsto pL atTop (𝓝 pLs) :=
    (hff.sub (hK.mul hfp)).congr' (by filter_upwards [eventually_ge_atTop 0] with t ht
                                      using (hpL t ht).symm)
  have hcj : ∀ j, Tendsto (c j) atTop
      (𝓝 (c j 0 / heckscherOhlin_perA A c 0 * cassSteadyConsumption P)) := fun j =>
    (hC.const_mul _).congr' (by filter_upwards [eventually_ge_atTop 0] with t ht
                                 using (hcC j t ht).symm)
  refine ⟨hK, hC, hpKlim, hpLlim, fun j => ?_, hcj, fun j => ?_⟩
  · refine hK.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (proposition_19_5 hconc P.f_diff (fun i => E.xKpos i t ht) (fun i => E.xLpos i t ht)
      (fun i => E.focK i t ht) (E.clearL t ht) (E.clearK t ht) hsum j).symm
  · set lam := c j 0 / heckscherOhlin_perA A c 0 with hlam
    have hlampos : 0 < lam := div_pos (E.cpos j 0 le_rfl) (hsol.1 0 le_rfl)
    set L := (lam - A j) * pLs / (ρ0 - n) with hL
    set D : ℝ → ℝ := fun t => Real.exp (-(ρ0 - n) * t) * heckscherOhlin_perA A c t ^ (-θ)
      with hD
    have hKD : Tendsto (fun t => heckscherOhlin_perA A k t * D t) atTop (𝓝 0) := by
      refine htvc.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [((AKMM.ContinuousTime.continuousHamiltonian_crra_derivs hθ1 (hsol.1 t ht)).1).deriv]
      simp only [hD]
      ring
    have hD0 : Tendsto D atTop (𝓝 0) := by
      have h := hKD.div hK hspec.1.ne'
      rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [Pi.div_apply]
      field_simp [(hKpos t ht).ne']
    have hkD : Tendsto (fun t => k j t * D t) atTop (𝓝 0) := by
      have h := (E.tvc j).const_mul (lam ^ θ)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [hD]
      rw [heckscherOhlin_rpow_scale (θ := θ) hlampos (hsol.1 t ht), ← hcC j t ht]
      ring
    have hz := capitalFlows_forced_limit
      (z := fun t => k j t - lam * heckscherOhlin_perA A k t - L)
      (β := fun t => pK t - δ - n) (e := fun t => (pK t - δ - n) * L + pL t * (A j - lam))
      (D := D) hdpos (by simpa [show ρ0 + δ - δ - n = ρ0 - n by ring] using
        (hpKlim.sub_const δ).sub_const n) ?_ (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht => by simp only [hD]; have := hsol.1 t ht.le; positivity) ?_
    · have h := (hz.add (hK.const_mul lam)).add_const L
      rw [zero_add] at h
      refine h.congr fun t => ?_
      ring
    · have h := (((hpKlim.sub_const δ).sub_const n).mul_const L).add (hpLlim.mul_const (A j - lam))
      rw [show (ρ0 + δ - δ - n) * L + pLs * (A j - lam) = 0 by
        rw [hL]; field_simp; ring] at h
      exact h
    · have h := ((heckscherOhlin_budget E j ht.le).sub ((hKd t ht.le).const_mul lam)).sub_const L
      convert h using 1
      rw [hcC j t ht.le]
      ring
    · have h := hsol.2.2.2.2 t ht.le
      rw [← hpK t ht.le] at h
      convert h using 1
      ring
    · have h := (hkD.sub (hKD.const_mul lam)).sub (hD0.const_mul L)
      simp only [mul_zero, sub_zero] at h
      refine h.congr fun t => ?_
      ring

end HeckscherOhlinStability

section HeckscherOhlinMiracles

variable {ι : Type} [Fintype ι] {f : ℝ → ℝ} {θ n δ : ℝ} {A : ι → ℝ}

/-- Acemoglu, **Proposition 19.9**, MS p. 769, in the small-country idealisation: country `1`
takes world prices as exogenous, with the steady-state rental rate `p^K = ρ + δ` (so
`r = ρ`) and wage `w = p^LA_1 > 0`, while its discount rate falls to `ρ' < ρ`. With
`0 < θ ≠ 1` and `g₁ = (ρ − ρ')/θ < ρ − n` (bounded utility), its optimal plan is the `AK`-type
plan with total wealth `W(t) = (k₀ + w/(ρ − n))e^{g₁t}` (capital plus human wealth),
`k = W − w/(ρ − n)`, `c = (ρ − n − g₁)W`: it is optimal (Chapter 8's `household_sufficiency`),
it is the unique optimal plan (`ak_household_unique`), consumption grows at `g₁ > 0` at every
date and capital never falls below `k₀`. For finite `J` with endogenous world prices the
claim fails (`proposition_19_9_printed_false`). -/
theorem proposition_19_9 {ρ ρ1 w k0 : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hρ1 : ρ1 < ρ)
    (hw : 0 < w) (hk0 : 0 ≤ k0) (hbound : (ρ - ρ1) / θ < ρ - n) :
    let g1 := (ρ - ρ1) / θ
    let W := fun t => (k0 + w / (ρ - n)) * Real.exp (g1 * t)
    let k := fun t => W t - w / (ρ - n)
    let c := fun t => (ρ - n - g1) * W t
    HouseholdOptimal ρ1 n (AKMM.ContinuousTime.crraUtility θ) (fun _ => ρ) (fun _ => w) k0 k c ∧
      (∀ k' c' : ℝ → ℝ, HouseholdOptimal ρ1 n (AKMM.ContinuousTime.crraUtility θ) (fun _ => ρ)
        (fun _ => w) k0 k' c' → ∀ t, 0 ≤ t → c' t = c t ∧ k' t = k t) ∧
      0 < g1 ∧ (∀ t, HasDerivAt c (g1 * c t) t) ∧ ∀ t, 0 ≤ t → k0 ≤ k t := by
  intro g1 W k c
  have hg1 : 0 < g1 := div_pos (sub_pos.mpr hρ1) hθ
  have hρn : 0 < ρ - n := lt_trans hg1 hbound
  have hm : 0 < ρ - n - g1 := sub_pos.mpr hbound
  have hW0 : 0 < k0 + w / (ρ - n) := by positivity
  have hWd : ∀ t, HasDerivAt W (g1 * W t) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g1).exp.const_mul (k0 + w / (ρ - n))
    convert this using 1
    simp only [W]
    ring
  have hcd : ∀ t, HasDerivAt c (g1 * c t) t := fun t => by
    convert (hWd t).const_mul (ρ - n - g1) using 1
    simp only [c]
    ring
  have hcpos : ∀ t, 0 < c t := fun t => by simp only [c, W]; positivity
  have hconc : ConcaveOn ℝ (Ioi 0) (AKMM.ContinuousTime.crraUtility θ) :=
    (Acemoglu.EndogenousGrowth.ak_crra_strictConcaveOn hθ hθ1).concaveOn
  have hu : ∀ y, 0 < y → HasDerivAt (AKMM.ContinuousTime.crraUtility θ) (y ^ (-θ)) y :=
    fun y hy => Acemoglu.EndogenousGrowth.ak_crra_hasDerivAt hθ1 hy
  have h812 : ∀ t, 0 ≤ t → HasDerivAt (fun s => c s ^ (-θ)) (-(ρ - ρ1) * c t ^ (-θ)) t :=
    fun t _ => by
    convert capitalFlows_marginal_hasDerivAt (θ := θ) (hcpos t)
      ((hcd t).congr_deriv (mul_comm _ _)) using 1
    simp only [g1]
    field_simp
  have hμ0 : 0 < c 0 ^ (-θ) := Real.rpow_pos_of_pos (hcpos 0) _
  have hdisc : Tendsto (fun t => household_discount n (fun _ => ρ) t * k t) atTop (𝓝 0) := by
    have h1 := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hm).const_mul
      (k0 + w / (ρ - n))
    have h2 := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hρn).const_mul (w / (ρ - n))
    have h3 := h1.sub h2
    simp only [mul_zero, sub_zero] at h3
    refine h3.congr fun t => ?_
    rw [Acemoglu.EndogenousGrowth.ak_discount_const]
    simp only [k, W]
    rw [mul_sub, ← mul_assoc, mul_comm (Real.exp _) (k0 + w / (ρ - n)), mul_assoc,
      ← Real.exp_add]
    ring_nf
  have htvc := (household_tvc_iff_strict_npg (ρ := ρ1) (n := n) (a := k) continuous_const
    h812 hμ0).2 hdisc
  have hopt : HouseholdOptimal ρ1 n (AKMM.ContinuousTime.crraUtility θ) (fun _ => ρ)
      (fun _ => w) k0 k c := by
    refine (household_sufficiency continuous_const hconc hu (fun y hy => Real.rpow_pos_of_pos hy _)
      (by simp [k, W]) (fun t _ => hcpos t) (fun t _ => (hcd t).continuousAt.continuousWithinAt)
      (fun t _ => ?_) (fun t _ => rfl) h812 htvc).2
    convert (hWd t).sub_const (w / (ρ - n)) using 1
    simp only [k, c]
    field_simp
    ring
  refine ⟨hopt, fun k' c' hopt' t ht => ?_, hg1, hcd, fun t ht => ?_⟩
  · exact Acemoglu.EndogenousGrowth.ak_household_unique continuous_const
      (Acemoglu.EndogenousGrowth.ak_crra_strictConcaveOn hθ hθ1) hu hopt' hopt t ht
  · simp only [k, W]
    have : 1 ≤ Real.exp (g1 * t) := Real.one_le_exp (by positivity)
    nlinarith

/-- Acemoglu, Proposition 19.9, MS p. 769, the medium-run growth rate in any world
equilibrium: on any interval `[0, T)` on which the world rental rate stays at its old
steady-state value `p^K = ρ + δ`, a country with discount rate `ρ'` has consumption growth
`ċ/c = (ρ − ρ')/θ` (from its Euler equation). -/
theorem proposition_19_9_medium_run {ρ : ι → ℝ} {ρ0 T : ℝ} {pK pL : ℝ → ℝ}
    {k c xK xL : ι → ℝ → ℝ} (E : heckscherOhlin_Equilibrium f θ n δ ρ A pK pL k c xK xL)
    (hp : ∀ t, 0 ≤ t → t < T → pK t = ρ0 + δ) (i : ι) :
    ∀ t, 0 ≤ t → t < T → HasDerivAt (c i) (c i t * ((ρ0 - ρ i) / θ)) t := fun t ht hT =>
  (E.euler i t ht).congr_deriv (by rw [hp t ht hT]; ring)

/-- Acemoglu, Proposition 19.9, MS p. 769: **false for finite `J`** (missing small-country
hypothesis). In a world equilibrium with finitely many countries, endogenous prices, country
`i`'s discount rate `ρ_i < ρ` and all others at `ρ`, country `i` cannot grow at
`(ρ − ρ_i)/θ` on any interval `[0, T)`: that would keep `p^K = ρ + δ`, hence world capital
constant (Proposition 19.5), while world consumption strictly rises, contradicting world
capital accumulation (Proposition 19.6). The statement needs the exogenous-price idealisation
of `proposition_19_9`. -/
theorem proposition_19_9_printed_false [Nonempty ι] (hconc : StrictConcaveOn ℝ (Ioi 0) f)
    (hdiff : ∀ x, 0 < x → DifferentiableAt ℝ f x) (hθ : 0 < θ) (hA : ∀ j, 0 < A j)
    {ρ : ι → ℝ} {ρ0 : ℝ} {i : ι} (hρi : ρ i < ρ0) (hρ : ∀ j, j ≠ i → ρ j = ρ0)
    {pK pL : ℝ → ℝ} {k c xK xL : ι → ℝ → ℝ}
    (E : heckscherOhlin_Equilibrium f θ n δ ρ A pK pL k c xK xL) :
    ¬ ∃ T > 0, ∀ t, 0 ≤ t → t < T → HasDerivAt (c i) (c i t * ((ρ0 - ρ i) / θ)) t := by
  rintro ⟨T, hT, hgrow⟩
  have hsum : 0 < ∑ j, A j := Finset.sum_pos (fun j _ => hA j) Finset.univ_nonempty
  have hanti : StrictAntiOn (deriv f) (Ioi 0) := hconc.strictAntiOn_deriv fun x hx => hdiff x hx
  -- the rental rate stays at `ρ + δ`
  have hp : ∀ t, 0 ≤ t → t < T → pK t = ρ0 + δ := by
    intro t ht htT
    have h := (hgrow t ht htT).unique (E.euler i t ht)
    have hc := E.cpos i t ht
    have : (ρ0 - ρ i) / θ = (pK t - δ - ρ i) / θ := mul_left_cancel₀ hc.ne' h
    rw [div_left_inj' hθ.ne'] at this
    linarith
  -- so intensities and the labour-intermediate price are constant
  set x : ℝ → ℝ := fun t => (∑ j, k j t) / ∑ j, A j with hx
  have hx195 : ∀ t, 0 ≤ t → ∀ j, xK j t / xL j t = x t := fun t ht =>
    proposition_19_5 hconc hdiff (fun j => E.xKpos j t ht) (fun j => E.xLpos j t ht)
      (fun j => E.focK j t ht) (E.clearL t ht) (E.clearK t ht) hsum
  obtain j0 : ι := Classical.arbitrary ι
  have hxpos : ∀ t, 0 ≤ t → 0 < x t := fun t ht =>
    (hx195 t ht j0) ▸ div_pos (E.xKpos j0 t ht) (E.xLpos j0 t ht)
  have hxc : ∀ t, 0 ≤ t → t < T → x t = x 0 := fun t ht htT => by
    refine hanti.injOn (hxpos t ht) (hxpos 0 le_rfl) ?_
    rw [← hx195 t ht j0, ← hx195 0 le_rfl j0, E.focK j0 t ht, E.focK j0 0 le_rfl,
      hp t ht htT, hp 0 le_rfl hT]
  have hpL : ∀ t, 0 ≤ t → t < T → pL t = pL 0 := fun t ht htT => by
    rw [← E.focL j0 t ht, ← E.focL j0 0 le_rfl, hx195 t ht j0, hx195 0 le_rfl j0,
      hxc t ht htT]
  have hIoo : ∀ t ∈ Ioo 0 T, Ioo 0 T ∈ 𝓝 t := fun t ht => Ioo_mem_nhds ht.1 ht.2
  -- world consumption is constant on `(0, T)`
  have hC : ∀ t ∈ Ioo 0 T, ∑ j, c j t = (ρ0 - n) * (x 0 * ∑ j, A j) + pL 0 * ∑ j, A j := by
    intro t ht
    have hS := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => heckscherOhlin_budget E j ht.1.le
    have hev : (fun s => ∑ j, k j s) =ᶠ[𝓝 t] fun _ => x 0 * ∑ j, A j := by
      filter_upwards [hIoo t ht] with s hs
      rw [← hxc s hs.1.le hs.2]
      simp only [hx]
      field_simp
    have h0 := hS.unique ((hasDerivAt_const t (x 0 * ∑ j, A j)).congr_of_eventuallyEq hev)
    have e : ∑ j, ((pK t - δ - n) * k j t + pL t * A j - c j t) =
        (pK t - δ - n) * ∑ j, k j t + pL t * ∑ j, A j - ∑ j, c j t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [e, hp t ht.1.le ht.2, hpL t ht.1.le ht.2] at h0
    have hk : ∑ j, k j t = x 0 * ∑ j, A j := by
      rw [← hxc t ht.1.le ht.2]; simp only [hx]; field_simp
    rw [hk] at h0
    linarith
  -- but its derivative at `T/2` is positive
  set t0 := T / 2 with ht0
  have ht0m : t0 ∈ Ioo 0 T := ⟨by positivity, by linarith⟩
  have hCd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => E.euler j t0 ht0m.1.le
  have hev : (fun s => ∑ j, c j s) =ᶠ[𝓝 t0]
      fun _ => (ρ0 - n) * (x 0 * ∑ j, A j) + pL 0 * ∑ j, A j := by
    filter_upwards [hIoo t0 ht0m] with s hs using hC s hs
  have h0 := hCd.unique ((hasDerivAt_const t0 _).congr_of_eventuallyEq hev)
  have hterm : ∀ j, 0 ≤ c j t0 * ((pK t0 - δ - ρ j) / θ) := fun j => by
    have hc := E.cpos j t0 ht0m.1.le
    have : ρ j ≤ ρ0 := by
      by_cases hj : j = i
      · rw [hj]; exact hρi.le
      · rw [hρ j hj]
    rw [hp t0 ht0m.1.le ht0m.2]
    exact mul_nonneg hc.le (div_nonneg (by linarith) hθ.le)
  have hpos : 0 < c i t0 * ((pK t0 - δ - ρ i) / θ) := by
    rw [hp t0 ht0m.1.le ht0m.2]
    exact mul_pos (E.cpos i t0 ht0m.1.le) (div_pos (by linarith) hθ)
  have := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
  linarith

/-- Acemoglu, Exercise 19.8, MS p. 802: with different discount rates across countries the
Heckscher–Ohlin world has no steady-state equilibrium (constant consumption would force
`p^K = ρ_j + δ` for every `j`). -/
theorem exercise_19_8 (hθ : 0 < θ) {ρ : ι → ℝ} {j j' : ι} (hρ : ρ j ≠ ρ j') :
    ¬ ∃ (pK pL : ℝ → ℝ) (k c xK xL : ι → ℝ → ℝ),
      heckscherOhlin_Equilibrium f θ n δ ρ A pK pL k c xK xL ∧
        heckscherOhlin_Stationary pK pL k c xK xL := by
  rintro ⟨pK, pL, k, c, xK, xL, E, S⟩
  have h1 := heckscherOhlin_stationary_price hθ E S j 0 le_rfl
  have h2 := heckscherOhlin_stationary_price hθ E S j' 0 le_rfl
  exact hρ (by linarith)

/-- Acemoglu, Exercise 19.9, MS p. 802 (capital-intensive productivity `Y^K_j = B_jK_j`),
characterisation: (1) the rental rate is `R_j = B_jp^K` (conditional factor-price equalisation
with `B_j`); (2) intensities are still equal across countries, now
`x_j = Σ_j B_jk_j/Σ_j A_j` (market clearing `Σx^K = ΣB_jk_j`); (3) returns differ,
`r_j − r_{j'} = (B_j − B_{j'})p^K`, so with `B_j ≠ B_{j'}` and `p^K ≠ 0` the two countries'
Euler equations cannot both have constant consumption: there is no steady state with all
countries' consumption constant, and consumption in the high-`B` country grows faster
relative to the other at rate `(B_j − B_{j'})p^K/θ`. -/
theorem exercise_19_9 [Nonempty ι] (hconc : StrictConcaveOn ℝ (Ioi 0) f)
    (hdiff : ∀ x, 0 < x → DifferentiableAt ℝ f x) {B : ι → ℝ} {pK R Kbar : ℝ} {j : ι}
    (hK : 0 < Kbar) (hmax : ∀ X, 0 ≤ X → (pK * B j - R) * X ≤ (pK * B j - R) * Kbar)
    {k xK xL : ι → ℝ} (hxK : ∀ i, 0 < xK i) (hxL : ∀ i, 0 < xL i)
    (hfoc : ∀ i, deriv f (xK i / xL i) = pK) (hL : ∑ i, xL i = ∑ i, A i)
    (hKc : ∑ i, xK i = ∑ i, B i * k i) (hA : 0 < ∑ i, A i) {ρ0 : ℝ} {j' : ι}
    (hB : B j ≠ B j') (hp : pK ≠ 0) :
    R = B j * pK ∧ (∀ i, xK i / xL i = (∑ i, B i * k i) / ∑ i, A i) ∧
      ¬ (B j * pK - δ - ρ0 = 0 ∧ B j' * pK - δ - ρ0 = 0) ∧
      (B j * pK - δ - ρ0) / θ - (B j' * pK - δ - ρ0) / θ = (B j - B j') * pK / θ := by
  refine ⟨heckscherOhlin_conditional_fpe hK hmax,
    proposition_19_5 (k := fun i => B i * k i) hconc hdiff hxK hxL hfoc hL hKc hA,
    fun ⟨h1, h2⟩ => hB ?_, by ring⟩
  have : (B j - B j') * pK = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hp

/-- Acemoglu, Exercise 19.10 (1), MS p. 802: with a general strictly increasing, strictly
concave `u`, the Euler equation is `ċ = −(u'(c)/u''(c))(p^K − δ − ρ)`; a steady state (constant
`c`) still forces `p^K = ρ + δ`, so (19.16)–(19.18) are unchanged (`proposition_19_5` and the
aggregation do not involve `u`). -/
theorem exercise_19_10_1 {u' u'' pK ρ0 cbar t : ℝ} (hu' : 0 < u') (hu'' : u'' < 0)
    (h : HasDerivAt (fun _ : ℝ => cbar) (-(u' / u'') * (pK - δ - ρ0)) t) : pK = ρ0 + δ := by
  have h0 := h.unique (hasDerivAt_const t cbar)
  have : -(u' / u'') ≠ 0 := neg_ne_zero.mpr (div_ne_zero hu'.ne' hu''.ne)
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 this
  · linarith

/-- Acemoglu, Exercise 19.10 (2), MS p. 803: with labour-augmenting progress
`A_j(t) = A_je^{gt}`: (1) Proposition 19.5 holds at each date with effective labour,
`x_j(t) = Σk_j(t)/(e^{gt}ΣA_j)`; (2) on a balanced growth path with constant `p^K` and
consumption growing at `g`, the Euler equation forces `p^K = ρ + δ + θg`, so the intensity is
the unique `x*` with `f'(x*) = ρ + δ + θg` (the analogue of Proposition 19.7; the exercise's
"Proposition 19.4" is presumably 19.7). -/
theorem exercise_19_10_2 [Nonempty ι] (hconc : StrictConcaveOn ℝ (Ioi 0) f)
    (hdiff : ∀ x, 0 < x → DifferentiableAt ℝ f x) {g pK ρ0 t c0 : ℝ}
    {k xK xL : ι → ℝ} (hxK : ∀ i, 0 < xK i) (hxL : ∀ i, 0 < xL i)
    (hfoc : ∀ i, deriv f (xK i / xL i) = pK)
    (hL : ∑ i, xL i = ∑ i, A i * Real.exp (g * t)) (hKc : ∑ i, xK i = ∑ i, k i)
    (hA : 0 < ∑ i, A i) (hθ : 0 < θ) (hc0 : 0 < c0)
    (heul : HasDerivAt (fun s => c0 * Real.exp (g * s))
      (c0 * Real.exp (g * t) * ((pK - δ - ρ0) / θ)) t) :
    (∀ i, xK i / xL i = (∑ i, k i) / (Real.exp (g * t) * ∑ i, A i)) ∧ pK = ρ0 + δ + θ * g := by
  have hsum : 0 < ∑ i, A i * Real.exp (g * t) := by
    rw [← Finset.sum_mul]; positivity
  refine ⟨fun i => ?_, ?_⟩
  · rw [proposition_19_5 hconc hdiff hxK hxL hfoc hL hKc hsum i, ← Finset.sum_mul, mul_comm]
  · have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul c0
    have h0 := heul.unique (by simpa using h)
    have hE : 0 < c0 * Real.exp (g * t) := by positivity
    have : (pK - δ - ρ0) / θ = g := by
      have h1 : c0 * Real.exp (g * t) * ((pK - δ - ρ0) / θ) = c0 * Real.exp (g * t) * g := by
        rw [h0]; ring
      exact mul_left_cancel₀ hE.ne' h1
    rw [div_eq_iff hθ.ne'] at this
    linarith

end HeckscherOhlinMiracles

end Acemoglu.TradeAndGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The household of the Acemoglu–Ventura world economy (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, §19.4.1–§19.4.3, MS pp. 771–782.
A country's household has log utility (19.19) and the budget (19.20)
`p^I K̇ + p^C C = rK + w`, with time-varying prices of the investment and consumption goods.

* The ratio ODE behind every consumption rule of the section: if `ψ̇ = ρψ − b` on `[0, ∞)` and
  `e^{−ρt}ψ(t) → 0`, then `ψ ≡ b/ρ` (`armington_ratio_ode`).
* (19.30), the AK consumption rule `p^C C = ρ p^I K`, follows from the Euler equation (19.28)
  and the transversality condition (19.29) (`equation_19_30`); the wealth ratio
  `p^I K/(p^C C)` obeys `ψ̇ = ρψ − 1` (`armington_wealth_ratio_hasDerivAt`).
* Exercise 19.12: the budget in consumption units is the Chapter 8 budget
  `ȧ = R a − C`, `a = p^I K/p^C`, `R = (r + ṗ^I)/p^I − ṗ^C/p^C` (from Chapter 11's
  `equation_11_31`); the costate `μ = 1/C` satisfies `μ̇ = −(R − ρ)μ` iff (19.28) holds
  (`exercise_19_12_costate`, `exercise_19_12_euler_of_costate`); (19.29) is the Chapter 8
  transversality condition (`exercise_19_12_tvc`); (19.28) and (19.29) are sufficient
  (`exercise_19_12`, through Chapter 8's `household_sufficiency`), and the plan (19.30) is
  optimal (`equation_19_30_optimal`).
* §19.4.3, with labour income: (19.42) `p^C C = ρ(p^I K + H)`, `H` human wealth in numeraire
  units (`equation_19_42`, `exercise_19_16`); with the labour-market condition (19.43)
  `w = (1−γ)(1−τ) p^C C`, human wealth is `H = (1−γ)(1−τ)p^C C/ρ` (`armington_human_wealth`)
  and (19.44) `p^C C = ρ p^I K/(1 − (1−γ)(1−τ))` (`equation_19_44`); then the law of motion
  (19.34) holds in the general model (`armington_general_capital_growth`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology Set Real
open Acemoglu.NeoclassicalGrowth

section ArmingtonHousehold

/-- The ratio ODE behind (19.30), (19.42) and (19.44): if `ψ̇ = ρψ − b` on `[0, ∞)`, `ρ > 0`,
and `e^{−ρt}ψ(t) → 0`, then `ψ(t) = b/ρ` for every `t ≥ 0`. (The deviation `ψ − b/ρ` grows
like `e^{ρt}`, so the limit condition forces it to vanish.) -/
theorem armington_ratio_ode {ρ b : ℝ} {ψ : ℝ → ℝ} (hρ : 0 < ρ)
    (hψ : ∀ t, 0 ≤ t → HasDerivAt ψ (ρ * ψ t - b) t)
    (htvc : Tendsto (fun t => Real.exp (-ρ * t) * ψ t) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → ψ t = b / ρ := by
  set φ : ℝ → ℝ := fun t => Real.exp (-ρ * t) * (ψ t - b / ρ) with hφ
  have hd : ∀ t, 0 ≤ t → HasDerivAt φ 0 t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
    refine (hE.mul ((hψ t ht).sub_const (b / ρ))).congr_deriv ?_
    field_simp
    ring
  have hconst : ∀ t, 0 ≤ t → φ t = φ 0 := by
    intro T hT
    have hc : ContinuousOn φ (Icc 0 T) := fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
    exact constant_of_has_deriv_right_zero hc
      (fun x hx => (hd x hx.1).hasDerivWithinAt) T ⟨hT, le_rfl⟩
  have hE0 : Tendsto (fun t => Real.exp (-ρ * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ)
    refine this.congr fun t => ?_
    simp [neg_mul]
  have hlim : Tendsto φ atTop (𝓝 0) := by
    have := htvc.sub (hE0.mul_const (b / ρ))
    simp only [zero_mul, sub_zero] at this
    refine this.congr fun t => ?_
    simp only [hφ]
    ring
  have hlim' : Tendsto φ atTop (𝓝 (φ 0)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hconst t ht).symm)
  have h00 : φ 0 = 0 := tendsto_nhds_unique hlim' hlim
  intro t ht
  have h := hconst t ht
  rw [h00] at h
  simp only [hφ] at h
  have hne := (Real.exp_pos (-ρ * t)).ne'
  have : ψ t - b / ρ = 0 := by
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hne
    · exact h1
  linarith

/-- The wealth-to-spending ratio `ψ = p^I K/(p^C C)` under the budget (19.20) (no labour income,
`K̇ = (rK − p^C C)/p^I`) and the Euler equation (19.28) `Ċ/C = (r + ṗ^I)/p^I − ṗ^C/p^C − ρ`
satisfies `ψ̇ = ρψ − 1`. -/
theorem armington_wealth_ratio_hasDerivAt {ρ t rt pI' pC' : ℝ} {pI pC K C : ℝ → ℝ}
    (hpI : 0 < pI t) (hpC : 0 < pC t) (hK : 0 < K t) (hC : 0 < C t)
    (hdpI : HasDerivAt pI pI' t) (hdpC : HasDerivAt pC pC' t)
    (hdK : HasDerivAt K ((rt * K t - pC t * C t) / pI t) t)
    (hdC : HasDerivAt C (C t * ((rt + pI') / pI t - pC' / pC t - ρ)) t) :
    HasDerivAt (fun s => pI s * K s / (pC s * C s))
      (ρ * (pI t * K t / (pC t * C t)) - 1) t := by
  have hden : pC t * C t ≠ 0 := (mul_pos hpC hC).ne'
  refine ((hdpI.mul hdK).div (hdpC.mul hdC) hden).congr_deriv ?_
  simp only [Pi.mul_apply]
  have := hpI.ne'
  have := hpC.ne'
  have := hK.ne'
  have := hC.ne'
  field_simp
  ring

/-- Acemoglu, (19.30), MS p. 776: integrating the budget (19.20) (`w = 0`) and using the Euler
equation (19.28) and the transversality condition (19.29), consumption spending is the fraction
`ρ` of wealth, `p^C(t) C(t) = ρ p^I(t) K(t)`, at every `t ≥ 0`. -/
theorem equation_19_30 {ρ : ℝ} {pI pC r K C pI' pC' : ℝ → ℝ} (hρ : 0 < ρ)
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t)
    (hK : ∀ t, 0 ≤ t → 0 < K t) (hC : ∀ t, 0 ≤ t → 0 < C t)
    (hdpI : ∀ t, 0 ≤ t → HasDerivAt pI (pI' t) t) (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1920 : ∀ t, 0 ≤ t → HasDerivAt K ((r t * K t - pC t * C t) / pI t) t)
    (h1928 : ∀ t, 0 ≤ t →
      HasDerivAt C (C t * ((r t + pI' t) / pI t - pC' t / pC t - ρ)) t)
    (h1929 : Tendsto (fun t => Real.exp (-ρ * t) * (pI t * K t / (pC t * C t))) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → pC t * C t = ρ * pI t * K t := by
  have h := armington_ratio_ode (b := 1) hρ (fun t ht => armington_wealth_ratio_hasDerivAt
    (hpI t ht) (hpC t ht) (hK t ht) (hC t ht) (hdpI t ht) (hdpC t ht) (h1920 t ht)
    (h1928 t ht)) h1929
  intro t ht
  have e := h t ht
  have h1 := (mul_pos (hpC t ht) (hC t ht)).ne'
  rw [div_eq_div_iff h1 hρ.ne'] at e
  linarith

/-- Acemoglu, Exercise 19.12, MS p. 803 (the budget in consumption units): with
`a = p^I K/p^C` the budget (19.20) (`w = 0`) is the Chapter 8 budget
`ȧ = R a − C` with the consumption-denominated return
`R = (r + ṗ^I)/p^I − ṗ^C/p^C`. From Chapter 11's `equation_11_31`. -/
theorem exercise_19_12_budget {t rt pI' pC' : ℝ} {pI pC K C : ℝ → ℝ}
    (hpI : 0 < pI t) (hpC : 0 < pC t) (hdpI : HasDerivAt pI pI' t) (hdpC : HasDerivAt pC pC' t)
    (hdK : HasDerivAt K ((rt * K t - pC t * C t) / pI t) t) :
    HasDerivAt (fun s => pI s * K s / pC s)
      (((rt + pI') / pI t - pC' / pC t - 0) * (pI t * K t / pC t) + 0 - C t) t := by
  have h := Acemoglu.EndogenousGrowth.equation_11_31 (w := 0) (c := C t) (rI := rt) hpI hpC
    hdpI hdpC (by convert hdK using 2; ring)
  convert h using 1
  field_simp
  ring

/-- Acemoglu, Exercise 19.12, MS p. 803 (the Euler equation (19.28) as a costate equation):
with log utility the current-value costate of the consumption-units problem is `μ = 1/C`, and
(19.28) `Ċ = C(R − ρ)` gives `μ̇ = −(R − ρ)μ`, the Chapter 8 condition (8.12). -/
theorem exercise_19_12_costate {t ρ R : ℝ} {C : ℝ → ℝ} (hC : 0 < C t)
    (h1928 : HasDerivAt C (C t * (R - ρ)) t) :
    HasDerivAt (fun s => (C s)⁻¹) (-(R - ρ) * (C t)⁻¹) t := by
  refine (h1928.inv hC.ne').congr_deriv ?_
  field_simp

/-- Acemoglu, Exercise 19.12, MS p. 803 (conversely): if the costate `μ = 1/C` obeys
`μ̇ = −(R − ρ)μ`, consumption obeys the Euler equation (19.28) `Ċ = C(R − ρ)`. -/
theorem exercise_19_12_euler_of_costate {t ρ R : ℝ} {C : ℝ → ℝ} (hC : 0 < C t)
    (hμ : HasDerivAt (fun s => (C s)⁻¹) (-(R - ρ) * (C t)⁻¹) t) :
    HasDerivAt C (C t * (R - ρ)) t := by
  have hinv : (C t)⁻¹ ≠ 0 := inv_ne_zero hC.ne'
  have h : HasDerivAt (fun y => ((C y)⁻¹)⁻¹) _ t := hμ.inv hinv
  simp only [inv_inv] at h
  refine h.congr_deriv ?_
  field_simp

/-- Acemoglu, (19.29), MS p. 775: the transversality condition (19.29)
`e^{−ρt} p^I K/(p^C C) → 0` is the Chapter 8 condition `e^{−ρt} μ(t) a(t) → 0` for the costate
`μ = 1/C` and the consumption-units wealth `a = p^I K/p^C`. -/
theorem exercise_19_12_tvc {ρ : ℝ} {pI pC K C : ℝ → ℝ} :
    (fun t => Real.exp (-(ρ - 0) * t) * (C t)⁻¹ * (pI t * K t / pC t)) =
      fun t => Real.exp (-ρ * t) * (pI t * K t / (pC t * C t)) := by
  funext t
  rw [sub_zero]
  field_simp

/-- Acemoglu, Exercise 19.12, MS p. 803 (sufficiency of (19.28)–(19.29), MS p. 775): a plan
satisfying the budget (19.20) (`w = 0`), the Euler equation (19.28) and the transversality
condition (19.29) is optimal for log utility (19.19): in consumption units `a = p^I K/p^C`
it is optimal (catching-up) against every plan satisfying the budget `ȧ = R a − C` and the
no-Ponzi condition, `R = (r + ṗ^I)/p^I − ṗ^C/p^C`. From Chapter 8's `household_sufficiency`. -/
theorem exercise_19_12 {ρ : ℝ} {pI pC r K C pI' pC' : ℝ → ℝ}
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t)
    (hC : ∀ t, 0 ≤ t → 0 < C t) (hCc : ContinuousOn C (Ici 0))
    (hR : Continuous fun t => (r t + pI' t) / pI t - pC' t / pC t)
    (hdpI : ∀ t, 0 ≤ t → HasDerivAt pI (pI' t) t) (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1920 : ∀ t, 0 ≤ t → HasDerivAt K ((r t * K t - pC t * C t) / pI t) t)
    (h1928 : ∀ t, 0 ≤ t →
      HasDerivAt C (C t * ((r t + pI' t) / pI t - pC' t / pC t - ρ)) t)
    (h1929 : Tendsto (fun t => Real.exp (-ρ * t) * (pI t * K t / (pC t * C t))) atTop (𝓝 0)) :
    HouseholdOptimal ρ 0 Real.log (fun t => (r t + pI' t) / pI t - pC' t / pC t) (fun _ => 0)
      (pI 0 * K 0 / pC 0) (fun t => pI t * K t / pC t) C := by
  have hconc : ConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hu : ∀ y : ℝ, 0 < y → HasDerivAt Real.log (y⁻¹) y := fun y hy =>
    Real.hasDerivAt_log hy.ne'
  refine (household_sufficiency (μ := fun t => (C t)⁻¹) hR hconc hu
    (fun y hy => inv_pos.mpr hy) rfl hC hCc (fun t ht => exercise_19_12_budget (hpI t ht)
    (hpC t ht) (hdpI t ht) (hdpC t ht) (h1920 t ht)) (fun _ _ => rfl)
    (fun t ht => exercise_19_12_costate (hC t ht) (h1928 t ht)) ?_).2
  rw [exercise_19_12_tvc]
  exact h1929

/-- Acemoglu, (19.30), MS p. 776 (the rule is optimal): with `ρ > 0`, the plan that spends
`p^C C = ρ p^I K` and accumulates according to (19.20) satisfies (19.28) and (19.29) and is
therefore optimal (`exercise_19_12`). -/
theorem equation_19_30_optimal {ρ : ℝ} {pI pC r K pI' pC' : ℝ → ℝ} (hρ : 0 < ρ)
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t)
    (hK : ∀ t, 0 ≤ t → 0 < K t)
    (hR : Continuous fun t => (r t + pI' t) / pI t - pC' t / pC t)
    (hdpI : ∀ t, 0 ≤ t → HasDerivAt pI (pI' t) t) (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1920 : ∀ t, 0 ≤ t →
      HasDerivAt K ((r t * K t - pC t * (ρ * pI t * K t / pC t)) / pI t) t) :
    HouseholdOptimal ρ 0 Real.log (fun t => (r t + pI' t) / pI t - pC' t / pC t) (fun _ => 0)
      (pI 0 * K 0 / pC 0) (fun t => pI t * K t / pC t) (fun t => ρ * pI t * K t / pC t) := by
  have hC : ∀ t, 0 ≤ t → 0 < ρ * pI t * K t / pC t := fun t ht => by
    have := hpI t ht; have := hK t ht; have := hpC t ht
    positivity
  have hCc : ContinuousOn (fun t => ρ * pI t * K t / pC t) (Ici 0) := fun t ht =>
    ((((hdpI t ht).continuousAt.const_mul ρ).mul (h1920 t ht).continuousAt).div
      (hdpC t ht).continuousAt (hpC t ht).ne').continuousWithinAt
  have hE0 : Tendsto (fun t => Real.exp (-ρ * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ)
    refine this.congr fun t => ?_
    simp [neg_mul]
  refine exercise_19_12 hpI hpC hC hCc hR hdpI hdpC h1920 ?_ ?_
  · intro t ht
    have hpIt := (hpI t ht).ne'
    have hpCt := (hpC t ht).ne'
    have hKt := (hK t ht).ne'
    refine ((((hdpI t ht).const_mul ρ).mul (h1920 t ht)).div (hdpC t ht) hpCt).congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    ring
  · have h := hE0.mul_const ρ⁻¹
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hpIt := (hpI t ht).ne'
    have hpCt := (hpC t ht).ne'
    have hKt := (hK t ht).ne'
    field_simp

/-- Total wealth over spending, `ψ = (p^I K + H)/(p^C C)`, with labour income: under the budget
(19.20) `K̇ = (rK + w − p^C C)/p^I`, human wealth `Ḣ = iH − w` with `i = (r + ṗ^I)/p^I` (the
numeraire return on capital) and the Euler equation (19.28), `ψ̇ = ρψ − 1`. -/
theorem armington_total_wealth_ratio_hasDerivAt {ρ t rt wt pI' pC' : ℝ} {pI pC K C H : ℝ → ℝ}
    (hpI : 0 < pI t) (hpC : 0 < pC t) (hC : 0 < C t)
    (hdpI : HasDerivAt pI pI' t) (hdpC : HasDerivAt pC pC' t)
    (hdK : HasDerivAt K ((rt * K t + wt - pC t * C t) / pI t) t)
    (hdC : HasDerivAt C (C t * ((rt + pI') / pI t - pC' / pC t - ρ)) t)
    (hdH : HasDerivAt H ((rt + pI') / pI t * H t - wt) t) :
    HasDerivAt (fun s => (pI s * K s + H s) / (pC s * C s))
      (ρ * ((pI t * K t + H t) / (pC t * C t)) - 1) t := by
  have hden : pC t * C t ≠ 0 := (mul_pos hpC hC).ne'
  refine (((hdpI.mul hdK).add hdH).div (hdpC.mul hdC) hden).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply]
  have := hpI.ne'
  have := hpC.ne'
  have := hC.ne'
  field_simp
  ring

/-- Acemoglu, (19.42), MS p. 781: with labour income, the Euler equation (19.28), the
transversality condition (19.29) and the terminal condition on human wealth give
`p^C C = ρ(p^I K + H)`. Here human wealth `H` (numeraire units) is characterised by
`Ḣ = iH − w`, `i = (r + ṗ^I)/p^I`, together with `e^{−ρt} H/(p^C C) → 0`; this is the
differential form of the book's integral `∫_t^∞ exp(−∫_t^z i) w(z) dz`. -/
theorem equation_19_42 {ρ : ℝ} {pI pC r w K C H pI' pC' : ℝ → ℝ} (hρ : 0 < ρ)
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t)
    (hC : ∀ t, 0 ≤ t → 0 < C t)
    (hdpI : ∀ t, 0 ≤ t → HasDerivAt pI (pI' t) t) (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1920 : ∀ t, 0 ≤ t → HasDerivAt K ((r t * K t + w t - pC t * C t) / pI t) t)
    (h1928 : ∀ t, 0 ≤ t →
      HasDerivAt C (C t * ((r t + pI' t) / pI t - pC' t / pC t - ρ)) t)
    (hH : ∀ t, 0 ≤ t → HasDerivAt H ((r t + pI' t) / pI t * H t - w t) t)
    (h1929 : Tendsto (fun t => Real.exp (-ρ * t) * (pI t * K t / (pC t * C t))) atTop (𝓝 0))
    (hHT : Tendsto (fun t => Real.exp (-ρ * t) * (H t / (pC t * C t))) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → pC t * C t = ρ * (pI t * K t + H t) := by
  have hT : Tendsto (fun t => Real.exp (-ρ * t) * ((pI t * K t + H t) / (pC t * C t)))
      atTop (𝓝 0) := by
    have := h1929.add hHT
    rw [add_zero] at this
    refine this.congr fun t => ?_
    rw [add_div]; ring
  have h := armington_ratio_ode (b := 1) hρ (fun t ht => armington_total_wealth_ratio_hasDerivAt
    (hpI t ht) (hpC t ht) (hC t ht) (hdpI t ht) (hdpC t ht) (h1920 t ht) (h1928 t ht)
    (hH t ht)) hT
  intro t ht
  have e := h t ht
  have h1 := (mul_pos (hpC t ht) (hC t ht)).ne'
  rw [div_eq_div_iff h1 hρ.ne'] at e
  linarith

/-- Acemoglu, Exercise 19.16, MS p. 803: derive (19.42) (`equation_19_42`). -/
theorem exercise_19_16 {ρ : ℝ} {pI pC r w K C H pI' pC' : ℝ → ℝ} (hρ : 0 < ρ)
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t)
    (hC : ∀ t, 0 ≤ t → 0 < C t)
    (hdpI : ∀ t, 0 ≤ t → HasDerivAt pI (pI' t) t) (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1920 : ∀ t, 0 ≤ t → HasDerivAt K ((r t * K t + w t - pC t * C t) / pI t) t)
    (h1928 : ∀ t, 0 ≤ t →
      HasDerivAt C (C t * ((r t + pI' t) / pI t - pC' t / pC t - ρ)) t)
    (hH : ∀ t, 0 ≤ t → HasDerivAt H ((r t + pI' t) / pI t * H t - w t) t)
    (h1929 : Tendsto (fun t => Real.exp (-ρ * t) * (pI t * K t / (pC t * C t))) atTop (𝓝 0))
    (hHT : Tendsto (fun t => Real.exp (-ρ * t) * (H t / (pC t * C t))) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → pC t * C t = ρ * (pI t * K t + H t) :=
  equation_19_42 hρ hpI hpC hC hdpI hdpC h1920 h1928 hH h1929 hHT

/-- Acemoglu, MS pp. 781–782: when labour income is the fixed share `s = (1−γ)(1−τ)` of
consumption spending, (19.43) `w = s p^C C`, human wealth is `H = s p^C C/ρ` (its ratio to
spending obeys `φ̇ = ρφ − s`). -/
theorem armington_human_wealth {ρ s : ℝ} {pI pC r w C H pI' pC' : ℝ → ℝ} (hρ : 0 < ρ)
    (hpI : ∀ t, 0 ≤ t → 0 < pI t) (hpC : ∀ t, 0 ≤ t → 0 < pC t) (hC : ∀ t, 0 ≤ t → 0 < C t)
    (hdpC : ∀ t, 0 ≤ t → HasDerivAt pC (pC' t) t)
    (h1928 : ∀ t, 0 ≤ t →
      HasDerivAt C (C t * ((r t + pI' t) / pI t - pC' t / pC t - ρ)) t)
    (h1943 : ∀ t, 0 ≤ t → w t = s * (pC t * C t))
    (hH : ∀ t, 0 ≤ t → HasDerivAt H ((r t + pI' t) / pI t * H t - w t) t)
    (hHT : Tendsto (fun t => Real.exp (-ρ * t) * (H t / (pC t * C t))) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → H t = s * (pC t * C t) / ρ := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun u => H u / (pC u * C u))
      (ρ * (H t / (pC t * C t)) - s) t := by
    intro t ht
    have hden : pC t * C t ≠ 0 := (mul_pos (hpC t ht) (hC t ht)).ne'
    refine ((hH t ht).div ((hdpC t ht).mul (h1928 t ht)) hden).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [h1943 t ht]
    have := (hpI t ht).ne'
    have := (hpC t ht).ne'
    have := (hC t ht).ne'
    field_simp
    ring
  have h := armington_ratio_ode hρ hd hHT
  intro t ht
  have e := h t ht
  have h1 := (mul_pos (hpC t ht) (hC t ht)).ne'
  rw [div_eq_div_iff h1 hρ.ne'] at e
  rw [eq_div_iff hρ.ne']
  linarith

/-- Acemoglu, (19.44), MS p. 782: combining (19.42) with human wealth `H = s p^C C/ρ`
(`armington_human_wealth`), `s = (1−γ)(1−τ) < 1`, consumption spending is
`p^C C = ρ p^I K/(1 − (1−γ)(1−τ))`. -/
theorem equation_19_44 {ρ γ τ E pIK H : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ)
    (h1942 : E = ρ * (pIK + H)) (hH : H = (1 - γ) * (1 - τ) * E / ρ) (hρ : 0 < ρ) :
    E = ρ / (1 - (1 - γ) * (1 - τ)) * pIK := by
  have hs : 0 < 1 - (1 - γ) * (1 - τ) := by nlinarith [mul_pos (sub_pos.2 hγ1) hτ]
  rw [div_mul_eq_mul_div, eq_div_iff hs.ne']
  rw [hH] at h1942
  field_simp at h1942
  linarith

/-- The return on capital in units of the investment good, `r/p^I = r^τ/ζ` when
`p^I = ζ r^{1−τ}` (19.32). -/
theorem armington_return_investment_units {r ζ τ : ℝ} (hr : 0 < r) :
    r / (ζ * r ^ (1 - τ)) = r ^ τ / ζ := by
  rw [Real.rpow_sub hr, Real.rpow_one]
  have := (Real.rpow_pos_of_pos hr τ).ne'
  rcases eq_or_ne ζ 0 with hζ | hζ
  · simp [hζ]
  · field_simp

/-- Acemoglu, MS p. 782 (the law of motion (19.34) in the general model): with (19.43)
`w = s p^C C` and (19.44) `(1 − s) p^C C = ρ p^I K`, the budget (19.20) gives
`K̇ = K(r^τ/ζ − ρ)` when `p^I = ζ r^{1−τ}`. -/
theorem armington_general_capital_growth {r w E K ζ τ ρ s : ℝ} (hr : 0 < r)
    (hζ : 0 < ζ) (h1943 : w = s * E) (h1944 : (1 - s) * E = ρ * (ζ * r ^ (1 - τ) * K)) :
    (r * K + w - E) / (ζ * r ^ (1 - τ)) = K * (r ^ τ / ζ - ρ) := by
  have hp : 0 < ζ * r ^ (1 - τ) := mul_pos hζ (Real.rpow_pos_of_pos hr _)
  have e : r * K + w - E = r * K - ρ * (ζ * r ^ (1 - τ) * K) := by
    rw [h1943, ← h1944]; ring
  rw [e, ← armington_return_investment_units hr]
  field_simp

end ArmingtonHousehold

end Acemoglu.TradeAndGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Prices in the Acemoglu–Ventura world economy (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, §19.4.2–§19.4.3,
MS pp. 773–783.

* Exercise 19.11, the Cobb–Douglas layer: the technology `χ K^{1−τ} X^τ` (X the bundle of
  intermediates, price index `P`) has unit cost `r^{1−τ} P^τ` exactly when
  `χ = (1−τ)^{−(1−τ)} τ^{−τ}` (`armingtonChi`, `exercise_19_11`); the investment technology
  `ζ^{−1} χ K^{1−τ} X^τ` has unit cost `ζ r^{1−τ} P^τ` (`exercise_19_11_investment`). These are
  (19.26)–(19.27) with `P` the ideal index; with the normalisation (19.31) `P = 1` they give
  (19.32) (`equation_19_32`).
* Exercise 19.11, the CES layer, for two countries (`μ` and `1 − μ` varieties, `N = 1`):
  the ideal price index `(μ p₁^{1−ε} + (1−μ) p₂^{1−ε})^{1/(1−ε)}` is the least cost of one unit
  of the CES bundle (`exercise_19_11_ces`), from Obstfeld–Rogoff's `cesPrice_isLeast_cost`
  through `armington_ces_two_country` (per-variety quantities ↔ country totals).
  (19.31) `1 = Σ μ_j p_j^{1−ε}` (`equation_19_31`).
* Exercise 19.13: (1) the trade balance (19.33) `Y_j = μ_j r_j^{1−ε} Y` from capital-market
  clearing (19.25) (`exercise_19_13_1`); (2) imports equal exports and the import share of GDP
  is `τ(1 − μ_j r_j^{1−ε})`, which is `τ` only in the small-country limit
  (`exercise_19_13_2`).
* §19.4.3: three-factor Cobb–Douglas duality (`armington_cobbDouglas3_cost`); with the corrected
  consumption technology `K^{(1−τ)γ} L^{(1−τ)(1−γ)} X^τ` the unit cost is (19.41)
  `p^C = w^{(1−τ)(1−γ)} r^{(1−τ)γ}` and labour's cost share is `(1−γ)(1−τ)`, as (19.43) uses
  (`equation_19_41`). The production function printed on MS p. 780 has the two exponents
  swapped: no normalising constant makes its unit cost equal to the printed one
  (`armington_consumption_technology_printed_false`).
* MS p. 783: `p^I/p^C = ζ (r/w)^{(1−γ)(1−τ)}` (`armington_relative_investment_price`).
-/

namespace Acemoglu.TradeAndGrowth

open Real
open ObstfeldRogoff.RealExchangeRate.CESIndex

section ArmingtonPrices

/-- Acemoglu, Exercise 19.11, MS p. 803: the normalising constant of (19.23)–(19.24),
`χ = (1−τ)^{−(1−τ)} τ^{−τ}`. -/
noncomputable def armingtonChi (τ : ℝ) : ℝ := (1 - τ) ^ (-(1 - τ)) * τ ^ (-τ)

theorem armingtonChi_pos {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) : 0 < armingtonChi τ := by
  unfold armingtonChi
  have : 0 < 1 - τ := by linarith
  positivity

/-- `(x/y)^a` for nonnegative `x`, positive `y`. -/
theorem armington_div_rpow {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x / y) ^ a = x ^ a / y ^ a := Real.div_rpow hx hy.le a

/-- Acemoglu, Exercise 19.11, MS p. 803 (the Cobb–Douglas layer of (19.26)): with
`χ = armingtonChi τ`, every input bundle `(K, X) ≥ 0` producing at least one unit of
`χ K^{1−τ} X^τ` costs at least `r^{1−τ} P^τ`, and the bundle `K = (1−τ)c/r`, `X = τc/P`,
`c = r^{1−τ} P^τ`, produces exactly one unit at cost `c`. So `r^{1−τ}P^τ` is the unit cost. -/
theorem exercise_19_11 {τ r P : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hr : 0 < r) (hP : 0 < P) :
    (∀ K X : ℝ, 0 ≤ K → 0 ≤ X → 1 ≤ armingtonChi τ * K ^ (1 - τ) * X ^ τ →
      r ^ (1 - τ) * P ^ τ ≤ r * K + P * X) ∧
    armingtonChi τ * ((1 - τ) * (r ^ (1 - τ) * P ^ τ) / r) ^ (1 - τ) *
        (τ * (r ^ (1 - τ) * P ^ τ) / P) ^ τ = 1 ∧
    r * ((1 - τ) * (r ^ (1 - τ) * P ^ τ) / r) + P * (τ * (r ^ (1 - τ) * P ^ τ) / P) =
      r ^ (1 - τ) * P ^ τ := by
  have h1τ : 0 < 1 - τ := by linarith
  have hc : 0 < r ^ (1 - τ) * P ^ τ := by positivity
  refine ⟨fun K X hK hX hprod => ?_, ?_, ?_⟩
  · have hAM := Real.geom_mean_le_arith_mean2_weighted h1τ.le hτ.le
      (div_nonneg (mul_nonneg hr.le hK) h1τ.le) (div_nonneg (mul_nonneg hP.le hX) hτ.le)
      (by ring : (1 - τ) + τ = 1)
    have e1 : (1 - τ) * (r * K / (1 - τ)) + τ * (P * X / τ) = r * K + P * X := by
      field_simp
    have e2 : (r * K / (1 - τ)) ^ (1 - τ) * (P * X / τ) ^ τ =
        r ^ (1 - τ) * P ^ τ * (armingtonChi τ * K ^ (1 - τ) * X ^ τ) := by
      rw [armington_div_rpow (mul_nonneg hr.le hK) h1τ, armington_div_rpow (mul_nonneg hP.le hX) hτ,
        Real.mul_rpow hr.le hK, Real.mul_rpow hP.le hX, armingtonChi,
        Real.rpow_neg h1τ.le, Real.rpow_neg hτ.le]
      have := (Real.rpow_pos_of_pos h1τ (1 - τ)).ne'
      have := (Real.rpow_pos_of_pos hτ τ).ne'
      field_simp
    rw [e1, e2] at hAM
    nlinarith
  · set c := r ^ (1 - τ) * P ^ τ with hcdef
    have e : (1 - τ) * c / r = c * ((1 - τ) / r) := by ring
    have e' : τ * c / P = c * (τ / P) := by ring
    rw [e, e', Real.mul_rpow hc.le (div_nonneg h1τ.le hr.le), Real.mul_rpow hc.le
      (div_nonneg hτ.le hP.le), armington_div_rpow h1τ.le hr, armington_div_rpow hτ.le hP,
      armingtonChi, Real.rpow_neg h1τ.le, Real.rpow_neg hτ.le]
    have hcc : c ^ (1 - τ) * c ^ τ = c := by
      rw [← Real.rpow_add hc]; simp
    have := (Real.rpow_pos_of_pos h1τ (1 - τ)).ne'
    have := (Real.rpow_pos_of_pos hτ τ).ne'
    have := (Real.rpow_pos_of_pos hr (1 - τ)).ne'
    have := (Real.rpow_pos_of_pos hP τ).ne'
    calc ((1 - τ) ^ (1 - τ))⁻¹ * (τ ^ τ)⁻¹ * (c ^ (1 - τ) * ((1 - τ) ^ (1 - τ) / r ^ (1 - τ))) *
          (c ^ τ * (τ ^ τ / P ^ τ))
        = (c ^ (1 - τ) * c ^ τ) / (r ^ (1 - τ) * P ^ τ) := by field_simp
      _ = 1 := by rw [hcc, hcdef, div_self hc.ne']
  · field_simp
    ring

/-- Acemoglu, Exercise 19.11 / (19.27), MS p. 775: the investment technology
`ζ^{−1} χ K^{1−τ} X^τ` has unit cost `ζ r^{1−τ} P^τ`: every bundle producing one unit costs at
least that (by homogeneity from `exercise_19_11`). -/
theorem exercise_19_11_investment {τ r P ζ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hr : 0 < r)
    (hP : 0 < P) (hζ : 0 < ζ) (K X : ℝ) (hK : 0 ≤ K) (hX : 0 ≤ X)
    (hprod : 1 ≤ ζ⁻¹ * armingtonChi τ * K ^ (1 - τ) * X ^ τ) :
    ζ * (r ^ (1 - τ) * P ^ τ) ≤ r * K + P * X := by
  have h1τ : 0 < 1 - τ := by linarith
  have hscale : armingtonChi τ * (K / ζ) ^ (1 - τ) * (X / ζ) ^ τ =
      ζ⁻¹ * armingtonChi τ * K ^ (1 - τ) * X ^ τ := by
    rw [armington_div_rpow hK hζ, armington_div_rpow hX hζ]
    have hζζ : ζ ^ (1 - τ) * ζ ^ τ = ζ := by rw [← Real.rpow_add hζ]; simp
    calc armingtonChi τ * (K ^ (1 - τ) / ζ ^ (1 - τ)) * (X ^ τ / ζ ^ τ)
        = (ζ ^ (1 - τ) * ζ ^ τ)⁻¹ * armingtonChi τ * K ^ (1 - τ) * X ^ τ := by ring
      _ = _ := by rw [hζζ]
  have h := (exercise_19_11 hτ hτ1 hr hP).1 (K / ζ) (X / ζ) (div_nonneg hK hζ.le)
    (div_nonneg hX hζ.le) (by rw [hscale]; exact hprod)
  have e : r * (K / ζ) + P * (X / ζ) = (r * K + P * X) / ζ := by ring
  rw [e, le_div_iff₀ hζ] at h
  linarith

/-- Acemoglu, (19.32), MS p. 776: with the normalisation (19.31) `P = 1`, the unit costs
(19.26)–(19.27) give `p^C = r^{1−τ}` and `p^I = ζ r^{1−τ}`. -/
theorem equation_19_32 (τ r ζ : ℝ) :
    r ^ (1 - τ) * (1 : ℝ) ^ τ = r ^ (1 - τ) ∧
      ζ * (r ^ (1 - τ) * (1 : ℝ) ^ τ) = ζ * r ^ (1 - τ) := by
  simp

/-- Per-variety quantities and country totals in the two-country CES bundle: with `μ ∈ (0,1)`
varieties from country 1 bought in quantity `x₁` each and `1 − μ` from country 2 in quantity
`x₂` each, the CES aggregate `(μ x₁^{(ε−1)/ε} + (1−μ) x₂^{(ε−1)/ε})^{ε/(ε−1)}` equals
Obstfeld–Rogoff's index `cesIndex μ ε (μx₁) ((1−μ)x₂)` of the country totals. -/
theorem armington_ces_two_country {μ ε x₁ x₂ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hε : 0 < ε)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    cesIndex μ ε (μ * x₁) ((1 - μ) * x₂) =
      (μ * x₁ ^ ((ε - 1) / ε) + (1 - μ) * x₂ ^ ((ε - 1) / ε)) ^ (ε / (ε - 1)) := by
  unfold cesIndex
  have h1μ : 0 < 1 - μ := by linarith
  have key : ∀ m x : ℝ, 0 < m → 0 ≤ x →
      m ^ (1 / ε) * (m * x) ^ ((ε - 1) / ε) = m * x ^ ((ε - 1) / ε) := by
    intro m x hm hx
    rw [Real.mul_rpow hm.le hx, ← mul_assoc, ← Real.rpow_add hm]
    have : 1 / ε + (ε - 1) / ε = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  rw [key μ x₁ hμ hx₁, key (1 - μ) x₂ h1μ hx₂]

/-- Acemoglu, Exercise 19.11 and (19.31), MS pp. 775–776 (the CES layer, two countries,
`N = 1`): with country 1's varieties priced at the numeraire `1` and country 2's at `p`, any
positive per-variety purchases `x₁, x₂` delivering one unit of the CES bundle cost at least the
ideal price index `(μ + (1−μ)p^{1−ε})^{1/(1−ε)}`, and that cost is attained. From
Obstfeld–Rogoff's `cesPrice_isLeast_cost`. -/
theorem exercise_19_11_ces {μ ε p : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hε : 0 < ε) (hε1 : ε ≠ 1)
    (hp : 0 < p) :
    (∀ x₁ x₂ : ℝ, 0 < x₁ → 0 < x₂ →
      (μ * x₁ ^ ((ε - 1) / ε) + (1 - μ) * x₂ ^ ((ε - 1) / ε)) ^ (ε / (ε - 1)) = 1 →
      (μ * (1 : ℝ) ^ (1 - ε) + (1 - μ) * p ^ (1 - ε)) ^ (1 / (1 - ε)) ≤
        μ * x₁ + (1 - μ) * (p * x₂)) ∧
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ 0 < x₂ ∧
      (μ * x₁ ^ ((ε - 1) / ε) + (1 - μ) * x₂ ^ ((ε - 1) / ε)) ^ (ε / (ε - 1)) = 1 ∧
      μ * x₁ + (1 - μ) * (p * x₂) =
        (μ * (1 : ℝ) ^ (1 - ε) + (1 - μ) * p ^ (1 - ε)) ^ (1 / (1 - ε)) := by
  have h1μ : 0 < 1 - μ := by linarith
  obtain ⟨hmin, hone, hcost⟩ := cesPrice_isLeast_cost (p := p) hμ hμ1 hε hε1 hp
  have hP : cesPrice μ ε p = (μ * (1 : ℝ) ^ (1 - ε) + (1 - μ) * p ^ (1 - ε)) ^ (1 / (1 - ε)) := by
    rw [cesPrice, Real.one_rpow, mul_one]
  refine ⟨fun x₁ x₂ hx₁ hx₂ h1 => ?_, ?_⟩
  · rw [← armington_ces_two_country hμ hμ1 hε hx₁.le hx₂.le] at h1
    have := hmin (μ * x₁) ((1 - μ) * x₂) (by positivity) (by positivity) h1
    rw [← hP]
    linarith
  · set T := cesDemandT μ ε p (cesPrice μ ε p)
    set NN := cesDemandN μ ε p (cesPrice μ ε p)
    have hPpos := cesPrice_pos (θ := ε) hμ hμ1 hp
    have hD := cesDenom_pos (θ := ε) hμ hμ1 hp
    have hT : 0 < T := by
      simp only [T, cesDemandT_eq]; positivity
    have hN : 0 < NN := by
      simp only [NN, cesDemandN_eq]
      exact mul_pos (by positivity) (div_pos hPpos hD)
    refine ⟨T / μ, NN / (1 - μ), div_pos hT hμ, div_pos hN h1μ, ?_, ?_⟩
    · rw [← armington_ces_two_country hμ hμ1 hε (div_pos hT hμ).le (div_pos hN h1μ).le]
      rw [mul_div_cancel₀ _ hμ.ne', mul_div_cancel₀ _ h1μ.ne']
      exact hone
    · rw [← hP, ← hcost]
      field_simp

/-- Acemoglu, (19.31), MS p. 776: with all `μ_j` varieties of country `j` priced at `p_j`, the
ideal price index `(Σ μ_j p_j^{1−ε})^{1/(1−ε)}` equals the numeraire `1` iff
`Σ_j μ_j p_j^{1−ε} = 1`. -/
theorem equation_19_31 {J : ℕ} {μ p : Fin J → ℝ} {ε : ℝ} (hε : ε ≠ 1)
    (hS : 0 ≤ ∑ j, μ j * p j ^ (1 - ε)) :
    (∑ j, μ j * p j ^ (1 - ε)) ^ (1 / (1 - ε)) = 1 ↔ ∑ j, μ j * p j ^ (1 - ε) = 1 := by
  have hne : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε)
  constructor
  · intro h
    have h2 : ((∑ j, μ j * p j ^ (1 - ε)) ^ (1 / (1 - ε))) ^ (1 - ε) = 1 := by
      rw [h, Real.one_rpow]
    rwa [← Real.rpow_mul hS, one_div_mul_cancel hne, Real.rpow_one] at h2
  · intro h
    rw [h, Real.one_rpow]

/-- Acemoglu, Exercise 19.13(1), MS p. 803 (the trade balance (19.33) from capital-market
clearing (19.25)): country `j` earns `Y_j = r_j K_j`, spends the share `1 − τ` of its income on
domestic capital services (Cobb–Douglas demand `(1−τ)Y_j/r_j`) and the world spends `τY` on
intermediates, buying `τ Y r_j^{−ε}` of each of `j`'s `μ_j` varieties (CES demand, `P = 1`).
If capital clears, `K_j = (1−τ)Y_j/r_j + μ_j τ Y r_j^{−ε}`, then (19.33)
`Y_j = μ_j r_j^{1−ε} Y`. -/
theorem exercise_19_13_1 {τ ε r K μ Y : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (h1925 : K = (1 - τ) * (r * K) / r + μ * (τ * Y) * r ^ (-ε)) :
    r * K = μ * r ^ (1 - ε) * Y := by
  have hre : r ^ (1 - ε) = r * r ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  have h : r * K = r * ((1 - τ) * (r * K) / r + μ * (τ * Y) * r ^ (-ε)) := by
    rw [← h1925]
  have e : r * ((1 - τ) * (r * K) / r + μ * (τ * Y) * r ^ (-ε)) =
      (1 - τ) * (r * K) + τ * (μ * (r * r ^ (-ε)) * Y) := by
    field_simp
  rw [e, ← hre] at h
  have : τ * (r * K) = τ * (μ * r ^ (1 - ε) * Y) := by linarith
  exact mul_left_cancel₀ hτ.ne' this

/-- Acemoglu, Exercise 19.13(2), MS p. 803: country `j` spends `τ Y_j` on intermediates, of
which the share `s_j = μ_j r_j^{1−ε}` buys its own varieties; its imports are
`τ Y_j (1 − s_j)` and its exports `τ (Y − Y_j) s_j`. Under (19.33) `Y_j = s_j Y` trade is
balanced and the import share of GDP is `τ(1 − s_j)`: it equals `τ` only up to the
small-country term `τ s_j` (gross purchases of intermediates are exactly `τ Y_j`). -/
theorem exercise_19_13_2 {τ s Yj Y : ℝ} (hYj : 0 < Yj) (h1933 : Yj = s * Y) :
    τ * Yj * (1 - s) = τ * (Y - Yj) * s ∧ τ * Yj * (1 - s) / Yj = τ * (1 - s) := by
  refine ⟨by rw [h1933]; ring, ?_⟩
  field_simp

/-- Three-factor Cobb–Douglas duality: for exponents `a, b, c > 0` with `a + b + c = 1` and a
constant `χ > 0`, the least cost of one unit of `χ K^a L^b X^c` at prices `r, w, P` is
`m = (r/a)^a (w/b)^b (P/c)^c / χ`: every bundle producing one unit costs at least `m`, and
`K = am/r`, `L = bm/w`, `X = cm/P` produces one unit at cost `m`. -/
theorem armington_cobbDouglas3_cost {a b c χ r w P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (habc : a + b + c = 1) (hχ : 0 < χ) (hr : 0 < r) (hw : 0 < w) (hP : 0 < P) :
    (∀ K L X : ℝ, 0 ≤ K → 0 ≤ L → 0 ≤ X → 1 ≤ χ * K ^ a * L ^ b * X ^ c →
      (r / a) ^ a * (w / b) ^ b * (P / c) ^ c / χ ≤ r * K + w * L + P * X) ∧
    (let m := (r / a) ^ a * (w / b) ^ b * (P / c) ^ c / χ
     χ * (a * m / r) ^ a * (b * m / w) ^ b * (c * m / P) ^ c = 1 ∧
       r * (a * m / r) + w * (b * m / w) + P * (c * m / P) = m) := by
  have hA : 0 < (r / a) ^ a := by positivity
  have hB : 0 < (w / b) ^ b := by positivity
  have hC : 0 < (P / c) ^ c := by positivity
  refine ⟨fun K L X hK hL hX hprod => ?_, ?_⟩
  · have hAM := Real.geom_mean_le_arith_mean3_weighted ha.le hb.le hc.le
      (div_nonneg (mul_nonneg hr.le hK) ha.le) (div_nonneg (mul_nonneg hw.le hL) hb.le)
      (div_nonneg (mul_nonneg hP.le hX) hc.le) habc
    have e1 : a * (r * K / a) + b * (w * L / b) + c * (P * X / c) = r * K + w * L + P * X := by
      field_simp
    have e2 : (r * K / a) ^ a * (w * L / b) ^ b * (P * X / c) ^ c =
        (r / a) ^ a * (w / b) ^ b * (P / c) ^ c * (K ^ a * L ^ b * X ^ c) := by
      rw [mul_div_right_comm r K a, mul_div_right_comm w L b, mul_div_right_comm P X c,
        Real.mul_rpow (div_nonneg hr.le ha.le) hK, Real.mul_rpow (div_nonneg hw.le hb.le) hL,
        Real.mul_rpow (div_nonneg hP.le hc.le) hX]
      ring
    rw [e1, e2] at hAM
    have hprod' : 1 / χ ≤ K ^ a * L ^ b * X ^ c := by
      rw [div_le_iff₀ hχ]; linarith
    calc (r / a) ^ a * (w / b) ^ b * (P / c) ^ c / χ
        = (r / a) ^ a * (w / b) ^ b * (P / c) ^ c * (1 / χ) := by ring
      _ ≤ (r / a) ^ a * (w / b) ^ b * (P / c) ^ c * (K ^ a * L ^ b * X ^ c) :=
          mul_le_mul_of_nonneg_left hprod' (by positivity)
      _ ≤ _ := hAM
  · intro m
    have hm : 0 < m := by positivity
    have e1 : r * (a * m / r) = a * m := by field_simp
    have e2 : w * (b * m / w) = b * m := by field_simp
    have e3 : P * (c * m / P) = c * m := by field_simp
    refine ⟨?_, by rw [e1, e2, e3, ← add_mul, ← add_mul, habc, one_mul]⟩
    have e : ∀ (e x y : ℝ), 0 < e → 0 < x → 0 < y →
        (e * m / x) ^ e = m ^ e / (x / e) ^ e := by
      intro e x y he hx _
      rw [show e * m / x = m / (x / e) by field_simp, armington_div_rpow hm.le (div_pos hx he)]
    rw [e a r r ha hr hr, e b w w hb hw hw, e c P P hc hP hP]
    have hmm : m ^ a * m ^ b * m ^ c = m := by
      rw [← Real.rpow_add hm, ← Real.rpow_add hm, habc, Real.rpow_one]
    have hmdef : m * χ = (r / a) ^ a * (w / b) ^ b * (P / c) ^ c := by
      simp only [m]; field_simp
    calc χ * (m ^ a / (r / a) ^ a) * (m ^ b / (w / b) ^ b) * (m ^ c / (P / c) ^ c)
        = χ * (m ^ a * m ^ b * m ^ c) / ((r / a) ^ a * (w / b) ^ b * (P / c) ^ c) := by
          field_simp
      _ = 1 := by rw [hmm, ← hmdef]; field_simp

/-- Acemoglu, (19.41) and (19.43), MS p. 781 (with the corrected technology): for the
consumption technology `χ K^{(1−τ)γ} L^{(1−τ)(1−γ)} X^τ`, `χ` normalised so that
`χ · a^a b^b τ^τ = 1` (`a = (1−τ)γ`, `b = (1−τ)(1−γ)`), the unit cost at `P = 1` is
`w^{(1−τ)(1−γ)} r^{(1−τ)γ}`, and at the cost-minimising bundle labour's cost is the share
`(1−γ)(1−τ)` of the unit cost, as (19.43) uses. -/
theorem equation_19_41 {γ τ χ r w : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hχ : χ * (((1 - τ) * γ) ^ ((1 - τ) * γ) * ((1 - τ) * (1 - γ)) ^ ((1 - τ) * (1 - γ)) *
      τ ^ τ) = 1) (hr : 0 < r) (hw : 0 < w) :
    (r / ((1 - τ) * γ)) ^ ((1 - τ) * γ) * (w / ((1 - τ) * (1 - γ))) ^ ((1 - τ) * (1 - γ)) *
        (1 / τ) ^ τ / χ = w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ) ∧
      w * ((1 - τ) * (1 - γ) * (w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ)) / w) =
        (1 - γ) * (1 - τ) * (w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ)) := by
  have h1τ : 0 < 1 - τ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have ha : 0 < (1 - τ) * γ := mul_pos h1τ hγ
  have hb : 0 < (1 - τ) * (1 - γ) := mul_pos h1τ h1γ
  refine ⟨?_, by field_simp⟩
  rw [armington_div_rpow hr.le ha, armington_div_rpow hw.le hb,
    armington_div_rpow zero_le_one hτ, Real.one_rpow]
  have hχ' : χ = 1 / (((1 - τ) * γ) ^ ((1 - τ) * γ) * ((1 - τ) * (1 - γ)) ^ ((1 - τ) * (1 - γ)) *
      τ ^ τ) := by
    rw [eq_div_iff (by positivity)]; exact hχ
  rw [hχ']
  have := (Real.rpow_pos_of_pos ha ((1 - τ) * γ)).ne'
  have := (Real.rpow_pos_of_pos hb ((1 - τ) * (1 - γ))).ne'
  have := (Real.rpow_pos_of_pos hτ τ).ne'
  field_simp

/-- Acemoglu, MS p. 780, as printed: the consumption technology
`χ K^{(1−τ)(1−γ)} L^{(1−τ)γ} X^τ` together with the unit cost printed on MS p. 781,
`w^{(1−τ)(1−γ)} r^{(1−τ)γ}` (`P = 1`), is the claim that for some normalising `χ > 0` this
formula is the least cost of one unit at all positive `r, w`. -/
def armington_consumption_technology_printed (γ τ : ℝ) : Prop :=
  ∃ χ : ℝ, 0 < χ ∧ ∀ r w : ℝ, 0 < r → 0 < w →
    (∀ K L X : ℝ, 0 ≤ K → 0 ≤ L → 0 ≤ X →
      1 ≤ χ * K ^ ((1 - τ) * (1 - γ)) * L ^ ((1 - τ) * γ) * X ^ τ →
      w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ) ≤ r * K + w * L + X) ∧
    ∃ K L X : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ 0 ≤ X ∧
      1 ≤ χ * K ^ ((1 - τ) * (1 - γ)) * L ^ ((1 - τ) * γ) * X ^ τ ∧
      r * K + w * L + X = w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ)

/-- Acemoglu, MS pp. 780–781, refuted: with `γ = 1/4`, `τ = 1/2` no normalising constant makes
the printed unit cost the least cost of the printed consumption technology (the printed
exponents of `K^C` and `L` are swapped). Proof: the least cost is `κ r^{3/8} w^{1/8}` by
`armington_cobbDouglas3_cost`; equality with `w^{3/8} r^{1/8}` at `(r,w) = (1,1)` forces
`κ = 1` and then fails at `(1, e)`. -/
theorem armington_consumption_technology_printed_false :
    ¬ armington_consumption_technology_printed (1 / 4) (1 / 2) := by
  rintro ⟨χ, hχ, h⟩
  have ea : (1 - 1 / 2 : ℝ) * (1 - 1 / 4) = 3 / 8 := by norm_num
  have eb : (1 - 1 / 2 : ℝ) * (1 / 4) = 1 / 8 := by norm_num
  simp only [ea, eb] at h
  -- exponents: a = 3/8 on K, b = 1/8 on L, c = 1/2 on X
  have key : ∀ r w : ℝ, 0 < r → 0 < w →
      w ^ (3 / 8 : ℝ) * r ^ (1 / 8 : ℝ) =
        (r / (3 / 8)) ^ (3 / 8 : ℝ) * (w / (1 / 8)) ^ (1 / 8 : ℝ) * (1 / (1 / 2)) ^ (1 / 2 : ℝ)
          / χ := by
    intro r w hr hw
    obtain ⟨hlow, K, L, X, hK, hL, hX, hprod, hcost⟩ := h r w hr hw
    obtain ⟨hmin, hatt⟩ := armington_cobbDouglas3_cost (a := 3 / 8) (b := 1 / 8) (c := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hχ hr hw one_pos
    simp only at hatt
    apply le_antisymm
    · set m := (r / (3 / 8)) ^ (3 / 8 : ℝ) * (w / (1 / 8)) ^ (1 / 8 : ℝ) *
        (1 / (1 / 2)) ^ (1 / 2 : ℝ) / χ
      have hm : 0 < m := by positivity
      have := hlow (3 / 8 * m / r) (1 / 8 * m / w) (1 / 2 * m / 1) (by positivity)
        (by positivity) (by positivity) hatt.1.ge
      linarith [hatt.2]
    · have := hmin K L X hK hL hX hprod
      linarith
  set κ := (1 / (3 / 8) : ℝ) ^ (3 / 8 : ℝ) * (1 / (1 / 8) : ℝ) ^ (1 / 8 : ℝ) *
    (1 / (1 / 2) : ℝ) ^ (1 / 2 : ℝ) / χ with hκ
  have key' : ∀ r w : ℝ, 0 < r → 0 < w →
      w ^ (3 / 8 : ℝ) * r ^ (1 / 8 : ℝ) = κ * (r ^ (3 / 8 : ℝ) * w ^ (1 / 8 : ℝ)) := by
    intro r w hr hw
    rw [key r w hr hw, hκ, div_eq_mul_one_div r, div_eq_mul_one_div w,
      Real.mul_rpow hr.le (by norm_num), Real.mul_rpow hw.le (by norm_num)]
    ring
  have k1 := key' 1 1 one_pos one_pos
  have k2 := key' 1 (Real.exp 1) one_pos (Real.exp_pos 1)
  have hw : ∀ x : ℝ, Real.exp 1 ^ x = Real.exp x := fun x => by
    rw [← Real.exp_mul, one_mul]
  simp only [Real.one_rpow, one_mul, mul_one, hw] at k1 k2
  rw [← k1, one_mul] at k2
  have := Real.exp_injective k2
  norm_num at this

/-- Acemoglu, MS p. 783: with `p^I = ζ r^{1−τ}` and (19.41) `p^C = w^{(1−τ)(1−γ)} r^{(1−τ)γ}`,
the relative price of investment goods is `p^I/p^C = ζ (r/w)^{(1−γ)(1−τ)}`. -/
theorem armington_relative_investment_price {γ τ ζ r w : ℝ} (hr : 0 < r) (hw : 0 < w) :
    ζ * r ^ (1 - τ) / (w ^ ((1 - τ) * (1 - γ)) * r ^ ((1 - τ) * γ)) =
      ζ * (r / w) ^ ((1 - γ) * (1 - τ)) := by
  rw [armington_div_rpow hr.le hw]
  have hsplit : r ^ (1 - τ) = r ^ ((1 - γ) * (1 - τ)) * r ^ ((1 - τ) * γ) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hw' : w ^ ((1 - τ) * (1 - γ)) = w ^ ((1 - γ) * (1 - τ)) := by rw [mul_comm]
  rw [hsplit, hw']
  have := (Real.rpow_pos_of_pos hr ((1 - τ) * γ)).ne'
  have := (Real.rpow_pos_of_pos hw ((1 - γ) * (1 - τ))).ne'
  field_simp

end ArmingtonPrices

end Acemoglu.TradeAndGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The world equilibrium of the Acemoglu–Ventura model (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, §19.4.2–§19.4.3 and Exercises
19.15–19.22, MS pp. 776–784 and 803–804.

* `ArmingtonWorld`: a world path of `J` countries with capital `K_j(t) > 0`, rental rates
  `r_j(t) > 0`, a growth law `K̇_j = K_j φ_j(r_j)` and the trade balance
  `K_j h_j(r_j) = μ_j r_j^{1−ε} Σ_i K_i h_i(r_i)` (income `Y_j = K_j h_j(r_j)`). The AK model is
  `φ_j(r) = r^τ/ζ_j − ρ_j` (19.34) (`armingtonAKGrowth`) with `h_j(r) = r` (19.35); the general
  model has the same `φ` (`armington_general_capital_growth`) and
  `h_j(r) = r + β_j r^{1−τ}` (`armingtonGeneralIncome`).
* Generic steady state: income shares sum to one (`armington_world_normalisation`); constant
  rental rates force a common growth rate, exponential capital, (19.31) and the income shares
  (`armington_steady_state_characterisation`); conversely such data give a steady-state path
  (`armington_steady_state_path`).
* AK model: (19.37) has a unique root `g* > −min ρ_j` (`equation_19_37`, from
  `armingtonF_strictAntiOn`, `armingtonF_root_exists`); (19.38) (`equation_19_38`), (19.36)
  (`equation_19_36`), (19.39) (`equation_19_39`); Proposition 19.10 (steady-state part:
  `proposition_19_10`; global stability in `ArmingtonStability`).
* Exercise 19.15: (19.39) (`exercise_19_15_1`), (19.40) for the Solow model
  (`equation_19_40`), a numerical comparison (`exercise_19_15_3`).
* §19.4.3: (19.46) corrected (`equation_19_46`) and refuted as printed
  (`equation_19_46_printed_false`); Proposition 19.11 (`proposition_19_11`, `exercise_19_17`);
  Proposition 19.12, steady-state part (`proposition_19_12`, `exercise_19_18`).
* Exercise 19.19: `τ` raises `g*` if every `ζ_j(ρ_j+g*) > 1` and lowers it if every
  `ζ_j(ρ_j+g*) < 1` (`exercise_19_19_4`, `exercise_19_19_4_lower`), both cases occur
  (`exercise_19_19_1`); part (2) is false under the text's normalisation
  (`exercise_19_19_2_printed_false`).
* Exercise 19.20: with constant saving rates the steady state is not degenerate
  (`exercise_19_20`, `exercise_19_20_printed_false`).
* Exercise 19.21: with `ε < 1` the root is unique and patient countries are poorer
  (`exercise_19_21`).
* Exercise 19.22(1): a country planner would restrict exports, so the competitive allocation is
  not the planner's (`exercise_19_22_1`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology Set Real

section ArmingtonSteadyState

/-- Acemoglu, §19.4.2, MS pp. 776–777: a world path. `K j t > 0` is country `j`'s capital,
`r j t > 0` its rental rate (= its terms of trade, (19.22)); capital grows at `φ_j(r_j)` and the
trade balance (19.33) holds with income `Y_j = K_j h_j(r_j)`. -/
structure ArmingtonWorld (J : ℕ) (μ : Fin J → ℝ) (ε : ℝ) (φ h r K : Fin J → ℝ → ℝ) : Prop where
  K_pos : ∀ j t, 0 ≤ t → 0 < K j t
  r_pos : ∀ j t, 0 ≤ t → 0 < r j t
  law : ∀ j t, 0 ≤ t → HasDerivAt (K j) (K j t * φ j (r j t)) t
  trade : ∀ j t, 0 ≤ t →
    K j t * h j (r j t) = μ j * r j t ^ (1 - ε) * ∑ i, K i t * h i (r i t)

/-- Acemoglu, (19.34), MS p. 777: the AK growth law `K̇_j/K_j = r_j^τ/ζ_j − ρ_j`. -/
noncomputable def armingtonAKGrowth {J : ℕ} (ζ ρ : Fin J → ℝ) (τ : ℝ) : Fin J → ℝ → ℝ :=
  fun j x => x ^ τ / ζ j - ρ j

/-- Acemoglu, (19.37), MS p. 778: the left side `Σ_j μ_j [ζ_j(ρ_j + g)]^{(1−ε)/τ}`. -/
noncomputable def armingtonF {J : ℕ} (μ ζ ρ : Fin J → ℝ) (τ ε g : ℝ) : ℝ :=
  ∑ j, μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ)

/-- Acemoglu, (19.38), MS p. 778: the steady-state rental rate `[ζ_j(ρ_j + g)]^{1/τ}`. -/
noncomputable def armingtonSteadyRate {J : ℕ} (ζ ρ : Fin J → ℝ) (τ g : ℝ) (j : Fin J) : ℝ :=
  (ζ j * (ρ j + g)) ^ (1 / τ)

/-- `K̇ = gK` on `[0, ∞)` gives `K(t) = K(0)e^{gt}`. -/
theorem armington_exp_solution {g : ℝ} {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → HasDerivAt f (f t * g) t) :
    ∀ t, 0 ≤ t → f t = f 0 * Real.exp (g * t) := by
  set φ : ℝ → ℝ := fun t => f t * Real.exp (-g * t) with hφ
  have hd : ∀ t, 0 ≤ t → HasDerivAt φ 0 t := by
    intro t ht
    have hE : HasDerivAt (fun s => Real.exp (-g * s)) (Real.exp (-g * t) * (-g)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-g)).exp
    refine ((hf t ht).mul hE).congr_deriv ?_
    ring
  intro T hT
  have hc : ContinuousOn φ (Icc 0 T) := fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  have h := constant_of_has_deriv_right_zero hc (fun x hx => (hd x hx.1).hasDerivWithinAt) T
    ⟨hT, le_rfl⟩
  simp only [hφ, mul_zero, Real.exp_zero, mul_one] at h
  have : f T = f T * Real.exp (-g * T) * Real.exp (g * T) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [this, h]

/-- World income is positive. -/
theorem armington_world_income_pos {J : ℕ} {μ : Fin J → ℝ} {ε : ℝ} {φ h r K : Fin J → ℝ → ℝ}
    (hw : ArmingtonWorld J μ ε φ h r K) (hh : ∀ j x, 0 < x → 0 < h j x) (hJ : 0 < J) {t : ℝ}
    (ht : 0 ≤ t) : 0 < ∑ i, K i t * h i (r i t) :=
  Finset.sum_pos (fun i _ => mul_pos (hw.K_pos i t ht) (hh i _ (hw.r_pos i t ht)))
    ⟨⟨0, hJ⟩, Finset.mem_univ _⟩

/-- Acemoglu, (19.31) and (19.33), MS p. 776: summing the trade balance over countries, the
income shares `μ_j r_j^{1−ε}` sum to one, which is the price normalisation (19.31). -/
theorem armington_world_normalisation {J : ℕ} {μ : Fin J → ℝ} {ε : ℝ} {φ h r K : Fin J → ℝ → ℝ}
    (hw : ArmingtonWorld J μ ε φ h r K) (hh : ∀ j x, 0 < x → 0 < h j x) (hJ : 0 < J) {t : ℝ}
    (ht : 0 ≤ t) : ∑ j, μ j * r j t ^ (1 - ε) = 1 := by
  have hY := armington_world_income_pos hw hh hJ ht
  have hsum : ∑ j, K j t * h j (r j t) =
      (∑ j, μ j * r j t ^ (1 - ε)) * ∑ i, K i t * h i (r i t) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => hw.trade j t ht
  have := hsum
  rw [eq_comm, mul_eq_right₀ hY.ne'] at this
  exact this

/-- Acemoglu, Proof of Proposition 19.10, MS p. 778 (generic form): along a world path with
constant rental rates `r_j(t) = r̄_j`, all countries grow at a common rate `g`, capital is
`K_j(0)e^{gt}`, the shares satisfy (19.31) and country `j`'s share of world income is
`μ_j r̄_j^{1−ε}`. -/
theorem armington_steady_state_characterisation {J : ℕ} {μ : Fin J → ℝ} {ε : ℝ}
    {φ h r K : Fin J → ℝ → ℝ} {rs : Fin J → ℝ} (hw : ArmingtonWorld J μ ε φ h r K)
    (hh : ∀ j x, 0 < x → 0 < h j x) (hμ : ∀ j, 0 < μ j) (hJ : 0 < J)
    (hconst : ∀ j t, 0 ≤ t → r j t = rs j) :
    ∃ g : ℝ, (∀ j, φ j (rs j) = g) ∧ (∀ j t, 0 ≤ t → K j t = K j 0 * Real.exp (g * t)) ∧
      ∑ j, μ j * rs j ^ (1 - ε) = 1 ∧
      ∀ j t, 0 ≤ t → K j t * h j (rs j) / ∑ i, K i t * h i (rs i) = μ j * rs j ^ (1 - ε) := by
  have hrs : ∀ j, 0 < rs j := fun j => by rw [← hconst j 0 le_rfl]; exact hw.r_pos j 0 le_rfl
  have htr : ∀ j t, 0 ≤ t →
      K j t * h j (rs j) = μ j * rs j ^ (1 - ε) * ∑ i, K i t * h i (rs i) := by
    intro j t ht
    have := hw.trade j t ht
    simp only [hconst _ t ht] at this
    exact this
  have hY : ∀ t, 0 ≤ t → 0 < ∑ i, K i t * h i (rs i) := fun t ht => by
    have := armington_world_income_pos hw hh hJ ht
    simp only [hconst _ t ht] at this
    exact this
  set j0 : Fin J := ⟨0, hJ⟩
  -- common growth rates
  have hcommon : ∀ j, φ j (rs j) = φ j0 (rs j0) := by
    intro j
    set A := h j (rs j) * (μ j0 * rs j0 ^ (1 - ε))
    set B := h j0 (rs j0) * (μ j * rs j ^ (1 - ε))
    have hA : 0 < A := mul_pos (hh j _ (hrs j)) (mul_pos (hμ j0) (Real.rpow_pos_of_pos (hrs j0) _))
    have hB : 0 < B := mul_pos (hh j0 _ (hrs j0)) (mul_pos (hμ j) (Real.rpow_pos_of_pos (hrs j) _))
    have hprop : ∀ t, 0 ≤ t → A * K j t = B * K j0 t := by
      intro t ht
      have e1 := htr j t ht
      have e2 := htr j0 t ht
      simp only [A, B]
      calc h j (rs j) * (μ j0 * rs j0 ^ (1 - ε)) * K j t
          = (K j t * h j (rs j)) * (μ j0 * rs j0 ^ (1 - ε)) := by ring
        _ = (K j0 t * h j0 (rs j0)) * (μ j * rs j ^ (1 - ε)) := by rw [e1, e2]; ring
        _ = _ := by ring
    have d1 := ((hw.law j 1 zero_le_one).const_mul A)
    have d2 := ((hw.law j0 1 zero_le_one).const_mul B)
    have heq : (fun t => A * K j t) =ᶠ[𝓝 1] fun t => B * K j0 t := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hprop t ht.le
    have hu := (d1.congr_of_eventuallyEq heq.symm).unique d2
    rw [hconst j 1 zero_le_one, hconst j0 1 zero_le_one] at hu
    have h1 := hprop 1 zero_le_one
    have hK : 0 < A * K j 1 := mul_pos hA (hw.K_pos j 1 zero_le_one)
    have : A * K j 1 * φ j (rs j) = A * K j 1 * φ j0 (rs j0) := by
      calc A * K j 1 * φ j (rs j) = A * (K j 1 * φ j (rs j)) := by ring
        _ = B * (K j0 1 * φ j0 (rs j0)) := hu
        _ = (B * K j0 1) * φ j0 (rs j0) := by ring
        _ = A * K j 1 * φ j0 (rs j0) := by rw [h1]
    exact mul_left_cancel₀ hK.ne' this
  refine ⟨φ j0 (rs j0), hcommon, ?_, ?_, ?_⟩
  · intro j
    apply armington_exp_solution
    intro t ht
    have := hw.law j t ht
    rwa [hconst j t ht, hcommon j] at this
  · have := armington_world_normalisation hw hh hJ le_rfl
    simp only [hconst _ 0 le_rfl] at this
    exact this
  · intro j t ht
    rw [htr j t ht, mul_div_assoc, div_self (hY t ht).ne', mul_one]

/-- Acemoglu, Proposition 19.10, MS p. 777 (generic existence): if the constant rates
`r̄_j > 0` give every country the same growth rate `g` and satisfy (19.31), then
`K_j(t) = K̄ μ_j r̄_j^{1−ε} e^{gt}/h_j(r̄_j)` with `r_j(t) = r̄_j` is a world path. -/
theorem armington_steady_state_path {J : ℕ} {μ : Fin J → ℝ} {ε g Kbar : ℝ}
    {φ h : Fin J → ℝ → ℝ} {rs : Fin J → ℝ} (hrs : ∀ j, 0 < rs j) (hμ : ∀ j, 0 < μ j)
    (hh : ∀ j, 0 < h j (rs j)) (hK : 0 < Kbar) (hg : ∀ j, φ j (rs j) = g)
    (hnorm : ∑ j, μ j * rs j ^ (1 - ε) = 1) :
    ArmingtonWorld J μ ε φ h (fun j _ => rs j)
      (fun j t => Kbar * μ j * rs j ^ (1 - ε) / h j (rs j) * Real.exp (g * t)) := by
  refine ⟨fun j t _ => ?_, fun j _ _ => hrs j, fun j t _ => ?_, fun j t _ => ?_⟩
  · have := hμ j; have := hrs j; have := hh j
    positivity
  · have hE : HasDerivAt (fun s => Real.exp (g * s)) (Real.exp (g * t) * g) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul g).exp
    refine (hE.const_mul (Kbar * μ j * rs j ^ (1 - ε) / h j (rs j))).congr_deriv ?_
    simp only [hg j]
    ring
  · have e : ∀ i, Kbar * μ i * rs i ^ (1 - ε) / h i (rs i) * Real.exp (g * t) * h i (rs i) =
        Kbar * Real.exp (g * t) * (μ i * rs i ^ (1 - ε)) := by
      intro i
      have := (hh i).ne'
      field_simp
    simp only [e]
    rw [← Finset.mul_sum, hnorm]
    ring

/-- Each term of (19.37) is strictly decreasing in `g` when `ε > 1`. -/
theorem armingtonF_strictAntiOn {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    StrictAntiOn (armingtonF μ ζ ρ τ ε) {g | ∀ j, 0 < ρ j + g} := by
  intro g₁ h₁ g₂ h₂ hlt
  have he : (1 - ε) / τ < 0 := div_neg_of_neg_of_pos (by linarith) hτ
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j _ => ?_
  refine mul_lt_mul_of_pos_left ?_ (hμ j)
  exact Real.rpow_lt_rpow_of_neg (mul_pos (hζ j) (h₁ j))
    (mul_lt_mul_of_pos_left (by linarith) (hζ j)) he

/-- `armingtonF` is continuous on `[a, ∞)` when `ρ_j + a > 0` for all `j`. -/
theorem armingtonF_continuousOn {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε a b : ℝ}
    (hζ : ∀ j, 0 < ζ j) (ha : ∀ j, 0 < ρ j + a) :
    ContinuousOn (armingtonF μ ζ ρ τ ε) (Icc a b) := by
  intro g hg
  refine ContinuousAt.continuousWithinAt ?_
  unfold armingtonF
  refine tendsto_finsetSum _ fun j _ => ?_
  refine ContinuousAt.mul continuousAt_const ?_
  refine ContinuousAt.rpow_const (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
    (Or.inl ?_)
  exact (mul_pos (hζ j) (by linarith [ha j, hg.1])).ne'

/-- Acemoglu, Proof of Proposition 19.10, MS p. 778 (existence of the root of (19.37)): for
`ε > 1` there is `g > −min_j ρ_j` with `Σ_j μ_j [ζ_j(ρ_j+g)]^{(1−ε)/τ} = 1`. The left side
exceeds one near `−min ρ_j` and tends to zero as `g → ∞`. -/
theorem armingtonF_root_exists {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    ∃ g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 := by
  set e := (1 - ε) / τ with he_def
  have he : e < 0 := div_neg_of_neg_of_pos (by linarith) hτ
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ ρ ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  -- the low end
  set x0 := μ j0 ^ (τ / (ε - 1)) / 2 with hx0
  have hx0pos : 0 < x0 := by have := hμ j0; positivity
  set glo := x0 / ζ j0 - ρ j0 with hglo
  have hlo : ∀ j, 0 < ρ j + glo := by
    intro j
    have := hj0 j (Finset.mem_univ _)
    have : 0 < x0 / ζ j0 := div_pos hx0pos (hζ j0)
    simp only [hglo]
    linarith
  have hFlo : 1 < armingtonF μ ζ ρ τ ε glo := by
    have hterm : μ j0 * (ζ j0 * (ρ j0 + glo)) ^ e = 2 ^ (-e) := by
      have : ζ j0 * (ρ j0 + glo) = x0 := by
        simp only [hglo]; field_simp [(hζ j0).ne']; ring
      rw [this, hx0, Real.div_rpow (by have := hμ j0; positivity) (by norm_num),
        ← Real.rpow_mul (hμ j0).le, Real.rpow_neg (by norm_num)]
      have : τ / (ε - 1) * e = -1 := by
        simp only [he_def]
        have : ε - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [this, Real.rpow_neg_one]
      have := (hμ j0).ne'
      field_simp
    have h2 : 1 < (2 : ℝ) ^ (-e) := Real.one_lt_rpow (by norm_num) (by linarith)
    calc 1 < μ j0 * (ζ j0 * (ρ j0 + glo)) ^ e := by rw [hterm]; exact h2
      _ ≤ armingtonF μ ζ ρ τ ε glo := by
        unfold armingtonF
        exact Finset.single_le_sum (f := fun j => μ j * (ζ j * (ρ j + glo)) ^ e)
          (fun j _ => mul_nonneg (hμ j).le (Real.rpow_nonneg (mul_pos (hζ j) (hlo j)).le _))
          (Finset.mem_univ j0)
  -- the high end
  have hlim : Tendsto (armingtonF μ ζ ρ τ ε) atTop (𝓝 0) := by
    have : Tendsto (fun g => ∑ j, μ j * (ζ j * (ρ j + g)) ^ e) atTop
        (𝓝 (∑ _j : Fin J, μ _j * 0)) := by
      refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
      have hb : Tendsto (fun g => ζ j * (ρ j + g)) atTop atTop :=
        (tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop (hζ j)
      have := (tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp hb
      simp only [neg_neg] at this
      exact this
    simp only [mul_zero, Finset.sum_const_zero] at this
    exact this
  obtain ⟨ghi, hFhi, hghi⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (eventually_ge_atTop glo)).exists
  obtain ⟨g, hg, hFg⟩ := intermediate_value_Icc' hghi (armingtonF_continuousOn hζ hlo)
    ⟨hFhi.le, hFlo.le⟩
  exact ⟨g, fun j => by linarith [hlo j, hg.1], hFg⟩

/-- Acemoglu, (19.37), MS p. 778: for `ε > 1` the world growth rate `g*` is the unique root of
`Σ_j μ_j [ζ_j(ρ_j + g*)]^{(1−ε)/τ} = 1` with `ρ_j + g* > 0` for all `j`. -/
theorem equation_19_37 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    ∃! g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 := by
  obtain ⟨g, hg, hF⟩ := armingtonF_root_exists (ρ := ρ) hJ hμ hζ hτ hε
  refine ⟨g, ⟨hg, hF⟩, fun g' ⟨hg', hF'⟩ => ?_⟩
  exact (armingtonF_strictAntiOn hJ hμ hζ hτ hε).injOn hg' hg (hF'.trans hF.symm)

/-- Acemoglu, (19.38), MS p. 778: a constant rental rate with `r̄_j^τ/ζ_j − ρ_j = g` is
`r̄_j = [ζ_j(ρ_j + g)]^{1/τ}`, and then `ρ_j + g > 0` and
`r̄_j^{1−ε} = [ζ_j(ρ_j+g)]^{(1−ε)/τ}`. -/
theorem equation_19_38 {ζ ρ τ ε g rs : ℝ} (hζ : 0 < ζ) (hτ : 0 < τ) (hrs : 0 < rs)
    (hg : rs ^ τ / ζ - ρ = g) :
    0 < ρ + g ∧ rs = (ζ * (ρ + g)) ^ (1 / τ) ∧
      rs ^ (1 - ε) = (ζ * (ρ + g)) ^ ((1 - ε) / τ) := by
  have hx : ζ * (ρ + g) = rs ^ τ := by rw [← hg]; field_simp; ring
  have hpos : 0 < ρ + g := by
    have : 0 < rs ^ τ / ζ := div_pos (Real.rpow_pos_of_pos hrs τ) hζ
    linarith
  have hr : rs = (ζ * (ρ + g)) ^ (1 / τ) := by
    rw [hx, one_div, Real.rpow_rpow_inv hrs.le hτ.ne']
  refine ⟨hpos, hr, ?_⟩
  rw [hr, ← Real.rpow_mul (mul_pos hζ hpos).le]
  congr 1
  ring

/-- `[ζ(ρ + g)]^{1/τ}` raised to `τ`, over `ζ`, minus `ρ`, is `g`. -/
theorem armington_steady_rate_growth {ζ ρ τ g : ℝ} (hζ : 0 < ζ) (hτ : 0 < τ)
    (hg : 0 < ρ + g) : ((ζ * (ρ + g)) ^ (1 / τ)) ^ τ / ζ - ρ = g := by
  rw [one_div, Real.rpow_inv_rpow (mul_pos hζ hg).le hτ.ne']
  field_simp
  ring

/-- `r̄_j^{1−ε}` at the steady-state rate (19.38). -/
theorem armington_steady_rate_share {ζ ρ τ ε g : ℝ} (hζ : 0 < ζ) (hg : 0 < ρ + g) :
    ((ζ * (ρ + g)) ^ (1 / τ)) ^ (1 - ε) = (ζ * (ρ + g)) ^ ((1 - ε) / τ) := by
  rw [← Real.rpow_mul (mul_pos hζ hg).le]
  congr 1
  ring

/-- Acemoglu, (19.36), MS p. 777: in a steady state with constant `r̄_j`, `K_j` and
`Y_j = r̄_j K_j` grow at the same rate `g`. -/
theorem equation_19_36 {g rs : ℝ} {K : ℝ → ℝ} (hK : ∀ t, 0 ≤ t → K t = K 0 * Real.exp (g * t)) :
    ∀ t, 0 ≤ t → rs * K t = rs * K 0 * Real.exp (g * t) := by
  intro t ht
  rw [hK t ht]; ring

/-- Acemoglu, (19.39), MS p. 779 (and Exercise 19.15(1)): in the steady state, country `j`'s
share of world income is `y_j* = μ_j [ζ_j(ρ_j + g*)]^{(1−ε)/τ}`. -/
theorem equation_19_39 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} {r K : Fin J → ℝ → ℝ}
    {rs : Fin J → ℝ} (hw : ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x) r K)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hJ : 0 < J)
    (hconst : ∀ j t, 0 ≤ t → r j t = rs j) :
    ∃ g, ∀ j t, 0 ≤ t → rs j * K j t / ∑ i, rs i * K i t =
      μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) := by
  obtain ⟨g, hg, -, -, hshare⟩ := armington_steady_state_characterisation hw
    (fun _ _ hx => hx) hμ hJ hconst
  have hrs : ∀ j, 0 < rs j := fun j => by rw [← hconst j 0 le_rfl]; exact hw.r_pos j 0 le_rfl
  refine ⟨g, fun j t ht => ?_⟩
  have := hshare j t ht
  simp only [mul_comm (K _ t)] at this
  rw [this, (equation_19_38 (ε := ε) (hζ j) hτ (hrs j) (hg j)).2.2]

/-- Acemoglu, Proposition 19.10, MS p. 777 (existence of the steady state, AK model): for a root
`g` of (19.37) and any scale `K̄ > 0`, constant rates (19.38) and
`K_j(t) = K̄ μ_j r̄_j^{1−ε} e^{gt}/r̄_j` form a world equilibrium. -/
theorem armington_ak_steady_state_path {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε g Kbar : ℝ}
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hg : ∀ j, 0 < ρ j + g)
    (hF : armingtonF μ ζ ρ τ ε g = 1) (hK : 0 < Kbar) :
    ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x)
      (fun j _ => armingtonSteadyRate ζ ρ τ g j)
      (fun j t => Kbar * μ j * armingtonSteadyRate ζ ρ τ g j ^ (1 - ε) /
        armingtonSteadyRate ζ ρ τ g j * Real.exp (g * t)) := by
  have hrs : ∀ j, 0 < armingtonSteadyRate ζ ρ τ g j := fun j =>
    Real.rpow_pos_of_pos (mul_pos (hζ j) (hg j)) _
  refine armington_steady_state_path hrs hμ hrs hK (fun j => ?_) ?_
  · exact armington_steady_rate_growth (hζ j) hτ (hg j)
  · refine (Finset.sum_congr rfl fun j _ => ?_).trans hF
    rw [armingtonSteadyRate, armington_steady_rate_share (hζ j) (hg j)]

/-- Acemoglu, Proof of Proposition 19.10, MS p. 778 (AK model, any `ε`): in every world
equilibrium with constant rental rates all countries grow at a common rate `g` solving (19.37),
the rates are (19.38) and capital is `K_j(0)e^{gt}`. -/
theorem armington_ak_steady_state_characterisation {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ}
    {r K : Fin J → ℝ → ℝ} {rs : Fin J → ℝ} (hJ : 0 < J) (hμ : ∀ j, 0 < μ j)
    (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ)
    (hw : ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x) r K)
    (hconst : ∀ j t, 0 ≤ t → r j t = rs j) :
    ∃ g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 ∧
      (∀ j, rs j = armingtonSteadyRate ζ ρ τ g j) ∧
      ∀ j t, 0 ≤ t → K j t = K j 0 * Real.exp (g * t) := by
  obtain ⟨g, hgφ, hK, hnorm, -⟩ := armington_steady_state_characterisation hw
    (fun _ _ hx => hx) hμ hJ hconst
  have hrs : ∀ j, 0 < rs j := fun j => by rw [← hconst j 0 le_rfl]; exact hw.r_pos j 0 le_rfl
  have h38 := fun j => equation_19_38 (ε := ε) (hζ j) hτ (hrs j) (hgφ j)
  refine ⟨g, fun j => (h38 j).1, ?_, fun j => (h38 j).2.1, hK⟩
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hnorm
  rw [(h38 j).2.2]

/-- Acemoglu, Proposition 19.10, MS p. 777 (steady state): for `ε > 1`, (i) the world growth
rate `g*` solving (19.37) exists and is unique; (ii) for every scale `K̄ > 0` there is a
steady-state world equilibrium with the rates (19.38) in which every country grows at `g*`;
(iii) in every world equilibrium with constant rental rates, all countries grow at a common
rate that solves (19.37) (hence equals `g*`), the rates are (19.38) and capital is
`K_j(0)e^{g t}` (19.36). Global stability: module `ArmingtonStability`. -/
theorem proposition_19_10 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    (∃! g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1) ∧
    (∀ g, (∀ j, 0 < ρ j + g) → armingtonF μ ζ ρ τ ε g = 1 → ∀ Kbar, 0 < Kbar →
      ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x)
        (fun j _ => armingtonSteadyRate ζ ρ τ g j)
        (fun j t => Kbar * μ j * armingtonSteadyRate ζ ρ τ g j ^ (1 - ε) /
          armingtonSteadyRate ζ ρ τ g j * Real.exp (g * t))) ∧
    (∀ (r K : Fin J → ℝ → ℝ) (rs : Fin J → ℝ),
      ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x) r K →
      (∀ j t, 0 ≤ t → r j t = rs j) →
      ∃ g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 ∧
        (∀ j, rs j = armingtonSteadyRate ζ ρ τ g j) ∧
        ∀ j t, 0 ≤ t → K j t = K j 0 * Real.exp (g * t)) :=
  ⟨equation_19_37 hJ hμ hζ hτ hε, fun _ hg hF _ hK =>
    armington_ak_steady_state_path hμ hζ hτ hg hF hK,
    fun _ _ _ hw hconst => armington_ak_steady_state_characterisation hJ hμ hζ hτ hw hconst⟩

/-- Acemoglu, Exercise 19.15(1), MS p. 803: derive (19.39) (`equation_19_39`). -/
theorem exercise_19_15_1 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} {r K : Fin J → ℝ → ℝ}
    {rs : Fin J → ℝ} (hw : ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (fun _ x => x) r K)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hJ : 0 < J)
    (hconst : ∀ j t, 0 ≤ t → r j t = rs j) :
    ∃ g, ∀ j t, 0 ≤ t → rs j * K j t / ∑ i, rs i * K i t =
      μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) :=
  equation_19_39 hw hμ hζ hτ hJ hconst

/-- Acemoglu, (19.40), MS p. 780 (and Exercise 19.15(1)): in the Solow model with
`f(k) = k^α` in effective units, saving rate `s` and world growth `g` (no depreciation or
population growth), the positive steady state `s k^α = g k` gives relative income
`A k^α = A (s/g)^{α/(1−α)}`. -/
theorem equation_19_40 {A s g α k : ℝ} (hg : 0 < g) (hα : α < 1) (hk : 0 < k)
    (hss : s * k ^ α - g * k = 0) : A * k ^ α = A * (s / g) ^ (α / (1 - α)) := by
  have h1α : 1 - α ≠ 0 := by linarith
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have hk1 : k ^ (1 - α) = s / g := by
    rw [Real.rpow_sub hk, Real.rpow_one, eq_div_iff hg.ne']
    field_simp
    linarith
  rw [← hk1, ← Real.rpow_mul hk.le]
  congr 2
  field_simp

/-- Acemoglu, Exercise 19.15(3), MS p. 803 (a numerical illustration): with `ε = 3` and
`τ = 1/4`, two countries that differ only in `ζ` by a factor of two have steady-state incomes
(19.39) in the ratio `256`; in the Solow model (19.40) with `α = 1/3` a doubling of the saving
rate raises relative income only by the factor `2^{1/2} < 2`. -/
theorem exercise_19_15_3 {μ ζ x : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ) (hx : 0 < x) :
    μ * (ζ * x) ^ ((1 - 3) / (1 / 4 : ℝ)) / (μ * (2 * ζ * x) ^ ((1 - 3) / (1 / 4 : ℝ))) = 256 ∧
      (2 : ℝ) ^ ((1 / 3 : ℝ) / (1 - 1 / 3)) < 2 := by
  have he : (1 - 3) / (1 / 4 : ℝ) = -8 := by norm_num
  rw [he]
  refine ⟨?_, ?_⟩
  · rw [mul_assoc 2 ζ x, Real.mul_rpow (x := 2) (y := ζ * x) (by norm_num) (by positivity)]
    have h2 : (2 : ℝ) ^ (-8 : ℝ) = 1 / 256 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [h2]
    have := (Real.rpow_pos_of_pos (mul_pos hζ hx) (-8)).ne'
    field_simp
  · have : (1 / 3 : ℝ) / (1 - 1 / 3) = 1 / 2 := by norm_num
    rw [this]
    calc (2 : ℝ) ^ (1 / 2 : ℝ) < 2 ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2

/-- Acemoglu, MS p. 782: the general model's income `Y_j = r K + w`, with
`w = β_j r^{1−τ} K` (from (19.43)–(19.44)), is `K h_j(r)`, `h_j(r) = r + β_j r^{1−τ}`. -/
noncomputable def armingtonGeneralIncome {J : ℕ} (β : Fin J → ℝ) (τ : ℝ) : Fin J → ℝ → ℝ :=
  fun j x => x + β j * x ^ (1 - τ)

/-- Acemoglu, (19.43)–(19.44), MS pp. 781–782: wages are
`w = β r^{1−τ} K` with `β = sρζ/(1−s)`, `s = (1−γ)(1−τ)`. -/
theorem armington_general_wage {r w E K ζ τ ρ s : ℝ} (hs : s < 1) (h1943 : w = s * E)
    (h1944 : (1 - s) * E = ρ * (ζ * r ^ (1 - τ) * K)) :
    r * K + w = K * (r + s * ρ * ζ / (1 - s) * r ^ (1 - τ)) := by
  have h1s : 1 - s ≠ 0 := (sub_pos.2 hs).ne'
  have hE : E = ρ * (ζ * r ^ (1 - τ) * K) / (1 - s) := by
    rw [eq_div_iff h1s]; linarith
  rw [h1943, hE]
  field_simp

/-- Acemoglu, (19.46), MS p. 782, corrected: with (19.43) `w = sE`, (19.44)
`(1−s)E = ρ p^I K`, `p^I = ζ r^{1−τ}`, `s = (1−γ)(1−τ)` (so `1 − s = γ + (1−γ)τ`), the labour
share of income is `w/(rK + w) = sρ/((γ + (1−γ)τ) r^τ/ζ + sρ)`: the rental rate enters as
`r^τ`, not `r`. -/
theorem equation_19_46 {r w E K ζ τ ρ γ : ℝ} (hr : 0 < r) (hK : 0 < K) (hζ : 0 < ζ)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h1943 : w = (1 - γ) * (1 - τ) * E)
    (h1944 : (1 - (1 - γ) * (1 - τ)) * E = ρ * (ζ * r ^ (1 - τ) * K)) :
    w / (r * K + w) = (1 - γ) * (1 - τ) * ρ /
      ((γ + (1 - γ) * τ) * (r ^ τ / ζ) + (1 - γ) * (1 - τ) * ρ) := by
  set s := (1 - γ) * (1 - τ) with hs
  have hs0 : 0 < s := mul_pos (by linarith) (by linarith)
  have h1s : 0 < 1 - s := by nlinarith [mul_pos (sub_pos.2 hγ1) hτ]
  have h1s' : 1 - s = γ + (1 - γ) * τ := by rw [hs]; ring
  set X := ζ * r ^ (1 - τ) with hX
  have hXpos : 0 < X := mul_pos hζ (Real.rpow_pos_of_pos hr _)
  have hrX : r = X * (r ^ τ / ζ) := by
    rw [hX, ← armington_return_investment_units (ζ := ζ) (τ := τ) hr]
    field_simp
  have hw : w = s * ρ * X * K / (1 - s) := by
    rw [h1943, eq_div_iff h1s.ne']; linear_combination s * h1944
  have hrK : r * K = X * (r ^ τ / ζ) * K := by rw [← hrX]
  rw [← h1s', hw, hrK]
  have hq : 0 < r ^ τ / ζ := div_pos (Real.rpow_pos_of_pos hr τ) hζ
  field_simp

/-- Acemoglu, (19.46), MS p. 782, as printed: `w/(rK+w) = sρ/((γ + (1−γ)τ) ζ^{−1} r + sρ)`
whenever (19.43)–(19.44) hold. -/
def equation_19_46_printed : Prop :=
  ∀ r w E K ζ τ ρ γ : ℝ, 0 < r → 0 < K → 0 < ζ → 0 < ρ → 0 < γ → γ < 1 → 0 < τ → τ < 1 →
    w = (1 - γ) * (1 - τ) * E →
    (1 - (1 - γ) * (1 - τ)) * E = ρ * (ζ * r ^ (1 - τ) * K) →
    w / (r * K + w) = (1 - γ) * (1 - τ) * ρ /
      ((γ + (1 - γ) * τ) * ζ⁻¹ * r + (1 - γ) * (1 - τ) * ρ)

/-- Acemoglu, (19.46), MS p. 782, refuted: at `γ = τ = 1/2`, `r = 4`, `ζ = ρ = K = 1` (so
`E = 8/3`, `w = 2/3`) the labour share is `1/7`, while the printed formula gives `1/13`. -/
theorem equation_19_46_printed_false : ¬ equation_19_46_printed := by
  intro h
  have h4 : (4 : ℝ) ^ (1 - 1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have := h 4 (2 / 3) (8 / 3) 1 1 (1 / 2) 1 (1 / 2) (by norm_num) one_pos one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [h4]; norm_num)
  norm_num at this

/-- Acemoglu, Proposition 19.11, MS p. 782: in the general model, at each date, the household
conditions (19.43) `w = sE` and (19.44) `(1−s)E = ρ p^I K` (`s = (1−γ)(1−τ)`,
`p^I = ζ r^{1−τ}`), the budget (19.20) `p^I K̇ + E = rK + w` and capital-market clearing
`rK = (1−τ)γE + (1−τ)p^I K̇ + μ τ Y r^{1−ε}` (cost shares of capital in the two final sectors,
world CES demand for the country's `μ` varieties) imply (19.34) `p^I K̇ = p^I K(r^τ/ζ − ρ)`,
the trade balance (19.45) `rK + w = μ r^{1−ε} Y`, and (19.46) corrected. -/
theorem proposition_19_11 {r w E K IK ζ τ ρ γ μ ε Y : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hζ : 0 < ζ) (hρ : 0 < ρ) (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h1920 : IK + E = r * K + w) (h1943 : w = (1 - γ) * (1 - τ) * E)
    (h1944 : (1 - (1 - γ) * (1 - τ)) * E = ρ * (ζ * r ^ (1 - τ) * K))
    (hcap : r * K = (1 - τ) * γ * E + (1 - τ) * IK + μ * τ * Y * r ^ (1 - ε)) :
    IK = ζ * r ^ (1 - τ) * K * (r ^ τ / ζ - ρ) ∧ r * K + w = μ * r ^ (1 - ε) * Y ∧
      w / (r * K + w) = (1 - γ) * (1 - τ) * ρ /
        ((γ + (1 - γ) * τ) * (r ^ τ / ζ) + (1 - γ) * (1 - τ) * ρ) := by
  refine ⟨?_, ?_, equation_19_46 hr hK hζ hρ hγ hγ1 hτ hτ1 h1943 h1944⟩
  · have hpI : 0 < ζ * r ^ (1 - τ) := mul_pos hζ (Real.rpow_pos_of_pos hr _)
    have hg := armington_general_capital_growth (K := K) (w := w) (E := E) (ρ := ρ) hr hζ
      h1943 h1944
    have : IK = r * K + w - E := by linarith
    rw [this, mul_assoc, ← hg]
    field_simp
  · have : τ * (r * K + w) = τ * (μ * r ^ (1 - ε) * Y) := by
      rw [h1943] at h1920 ⊢
      linear_combination hcap + (1 - τ) * h1920
    exact mul_left_cancel₀ hτ.ne' this

/-- Acemoglu, Exercise 19.17, MS p. 803: prove Proposition 19.11 (`proposition_19_11`). -/
theorem exercise_19_17 {r w E K IK ζ τ ρ γ μ ε Y : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hζ : 0 < ζ) (hρ : 0 < ρ) (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h1920 : IK + E = r * K + w) (h1943 : w = (1 - γ) * (1 - τ) * E)
    (h1944 : (1 - (1 - γ) * (1 - τ)) * E = ρ * (ζ * r ^ (1 - τ) * K))
    (hcap : r * K = (1 - τ) * γ * E + (1 - τ) * IK + μ * τ * Y * r ^ (1 - ε)) :
    IK = ζ * r ^ (1 - τ) * K * (r ^ τ / ζ - ρ) ∧ r * K + w = μ * r ^ (1 - ε) * Y ∧
      w / (r * K + w) = (1 - γ) * (1 - τ) * ρ /
        ((γ + (1 - γ) * τ) * (r ^ τ / ζ) + (1 - γ) * (1 - τ) * ρ) :=
  proposition_19_11 hr hK hζ hρ hγ hγ1 hτ hτ1 h1920 h1943 h1944 hcap

/-- Acemoglu, Proposition 19.12, MS p. 782 (steady state of the general model): with the law
(19.34) and income `Y_j = K_j(r_j + β_j r_j^{1−τ})`, `β_j > 0`, for `ε > 1`: (i) `g*` is the
unique root of (19.37); (ii) a steady-state world equilibrium exists at every scale; (iii) in
every equilibrium with constant rental rates all countries grow at a common rate solving
(19.37), the rates are (19.38), and country `j`'s income share is (19.39). Global stability:
module `ArmingtonStability`. -/
theorem proposition_19_12 {J : ℕ} {μ ζ ρ β : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ) (hε : 1 < ε) :
    (∃! g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1) ∧
    (∀ g, (∀ j, 0 < ρ j + g) → armingtonF μ ζ ρ τ ε g = 1 → ∀ Kbar, 0 < Kbar →
      ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (armingtonGeneralIncome β τ)
        (fun j _ => armingtonSteadyRate ζ ρ τ g j)
        (fun j t => Kbar * μ j * armingtonSteadyRate ζ ρ τ g j ^ (1 - ε) /
          armingtonGeneralIncome β τ j (armingtonSteadyRate ζ ρ τ g j) * Real.exp (g * t))) ∧
    (∀ (r K : Fin J → ℝ → ℝ) (rs : Fin J → ℝ),
      ArmingtonWorld J μ ε (armingtonAKGrowth ζ ρ τ) (armingtonGeneralIncome β τ) r K →
      (∀ j t, 0 ≤ t → r j t = rs j) →
      ∃ g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 ∧
        (∀ j, rs j = armingtonSteadyRate ζ ρ τ g j) ∧
        (∀ j t, 0 ≤ t → K j t = K j 0 * Real.exp (g * t)) ∧
        ∀ j t, 0 ≤ t → K j t * armingtonGeneralIncome β τ j (rs j) /
          ∑ i, K i t * armingtonGeneralIncome β τ i (rs i) =
            μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ)) := by
  have hh : ∀ j x, 0 < x → 0 < armingtonGeneralIncome β τ j x := fun j x hx => by
    unfold armingtonGeneralIncome
    have := hβ j
    positivity
  refine ⟨equation_19_37 hJ hμ hζ hτ hε, fun g hg hF Kbar hK => ?_, fun r K rs hw hconst => ?_⟩
  · have hrs : ∀ j, 0 < armingtonSteadyRate ζ ρ τ g j := fun j =>
      Real.rpow_pos_of_pos (mul_pos (hζ j) (hg j)) _
    refine armington_steady_state_path hrs hμ (fun j => hh j _ (hrs j)) hK (fun j => ?_) ?_
    · exact armington_steady_rate_growth (hζ j) hτ (hg j)
    · refine (Finset.sum_congr rfl fun j _ => ?_).trans hF
      rw [armingtonSteadyRate, armington_steady_rate_share (hζ j) (hg j)]
  · obtain ⟨g, hgφ, hK, hnorm, hshare⟩ := armington_steady_state_characterisation hw hh hμ hJ
      hconst
    have hrs : ∀ j, 0 < rs j := fun j => by rw [← hconst j 0 le_rfl]; exact hw.r_pos j 0 le_rfl
    have h38 := fun j => equation_19_38 (ε := ε) (hζ j) hτ (hrs j) (hgφ j)
    refine ⟨g, fun j => (h38 j).1, ?_, fun j => (h38 j).2.1, hK, fun j t ht => ?_⟩
    · refine (Finset.sum_congr rfl fun j _ => ?_).trans hnorm
      rw [(h38 j).2.2]
    · rw [hshare j t ht, (h38 j).2.2]

/-- Acemoglu, Exercise 19.18, MS p. 803: prove Proposition 19.12 (steady-state part,
`proposition_19_12`). -/
theorem exercise_19_18 {J : ℕ} {μ ζ ρ β : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ) (hε : 1 < ε) :
    ∃! g, (∀ j, 0 < ρ j + g) ∧ armingtonF μ ζ ρ τ ε g = 1 :=
  (proposition_19_12 (β := β) hJ hμ hζ hβ hτ hε).1

end ArmingtonSteadyState

end Acemoglu.TradeAndGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Global stability of the Acemoglu–Ventura world economy for every `J` (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, Proposition 19.10 (stability
part, MS pp. 777–778), Exercise 19.14 (MS p. 803), Proposition 19.12 (stability part, MS
p. 782) and Exercise 19.18 (MS p. 803), for any number `J ≥ 1` of countries. The module
`ArmingtonStability` proves these for `J = 2`; here the argument is a max/min consensus
argument on the growth rates `g_j = r_j^τ/ζ_j − ρ_j`.

* `armington_consensus_max_rate` (pointwise algebra): if `e_i x_i = L − g_i` with
  `0 < e_lo ≤ e_i ≤ ε` and `Σ s_i x_i = 0` (`s_i > 0`, `Σ s_i = 1`), then at a country with
  the highest growth rate `x_j ≤ −(e_lo/ε²) s_k (g_j − g_k)` for every `k`.
* `armington_max_barrier`: a finite family whose leaders satisfy `ġ_j ≤ −κ(g_j − g*)`, with
  some member at or above `g*`, obeys `max_j g_j(t) ≤ g* + C e^{−κ(t−a)/2}` (comparison with
  a barrier, `image_le_of_liminf_slope_right_lt_deriv_boundary'`).
* `armington_growth_bracket`: along any path with `Σ μ_j r_j^{1−ε} = 1` some growth rate is
  `≤ g*` and some is `≥ g*` (the `J`-country form of `armington_two_bracket`).
* `armington_consensus_convergence`: from the identities of the model (rate `x_j = ṙ_j/r_j`,
  elasticities `e_j ∈ [e_lo, ε]`) every growth rate tends to `g*`: the leader's share
  partner `k` (a country at or below `g*`) has share at least `s_k*`, which bounds the leader's
  decline from below; this gives the upper barrier and hence a uniform upper bound on all
  rates, which bounds every share from below and gives the lower barrier.
* AK model: `armington_global_stability` proves `armingtonGlobalStability J` for every
  `J ≥ 1` (`proposition_19_10_stability`, `exercise_19_14`).
* General model: `armington_general_global_stability` proves
  `armingtonGeneralGlobalStability J` for every `J ≥ 1` (`proposition_19_12_stability`,
  `exercise_19_18_stability`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology Set Real

section ArmingtonGlobalStability

/-- The pointwise algebra of the consensus argument: with `e_i x_i = L − g_i`,
`0 < e_lo ≤ e_i ≤ ε`, `Σ s_i x_i = 0`, `s_i > 0`, `Σ s_i = 1`, at a country `j` with the
highest `g`, `x_j ≤ 0` and `x_j ≤ −(e_lo/ε²) s_k (g_j − g_k)` for every `k`. -/
theorem armington_consensus_max_rate {J : ℕ} {s e x g : Fin J → ℝ} {L elo ε : ℝ}
    (hs : ∀ i, 0 < s i) (hsum : ∑ i, s i = 1) (helo : 0 < elo)
    (he : ∀ i, elo ≤ e i ∧ e i ≤ ε) (hB : ∀ i, e i * x i = L - g i)
    (hA : ∑ i, s i * x i = 0) {j : Fin J} (hj : ∀ i, g i ≤ g j) (k : Fin J) :
    x j ≤ 0 ∧ x j ≤ -(elo / ε ^ 2 * s k * (g j - g k)) := by
  have hepos : ∀ i, 0 < e i := fun i => helo.trans_le (he i).1
  have hε : 0 < ε := (hepos j).trans_le (he j).2
  have hx : ∀ i, x i = (L - g i) / e i := fun i => by
    rw [eq_div_iff (hepos i).ne']; linarith [hB i]
  have hq : ∀ i, s i * x i = s i / e i * (g j - g i) - s i / e i * (g j - L) := fun i => by
    rw [hx i]; ring
  rw [Finset.sum_congr rfl (fun i _ => hq i), Finset.sum_sub_distrib, ← Finset.sum_mul] at hA
  set Q := ∑ i, s i / e i with hQdef
  set T := ∑ i, s i / e i * (g j - g i) with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_pos (hs i) (hepos i)).le (sub_nonneg.2 (hj i))
  have hTk : s k / e k * (g j - g k) ≤ T :=
    Finset.single_le_sum (f := fun i => s i / e i * (g j - g i))
      (fun i _ => mul_nonneg (div_pos (hs i) (hepos i)).le (sub_nonneg.2 (hj i)))
      (Finset.mem_univ k)
  have hQ : Q ≤ 1 / elo := by
    calc Q ≤ ∑ i, s i / elo :=
          Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (hs i).le helo (he i).1
      _ = 1 / elo := by rw [← Finset.sum_div, hsum]
  have hQpos : 0 < Q :=
    Finset.sum_pos (fun i _ => div_pos (hs i) (hepos i)) ⟨j, Finset.mem_univ _⟩
  have hTQ : T = Q * (g j - L) := by linarith
  have hD : 0 ≤ g j - L := by
    by_contra h
    push Not at h
    nlinarith
  have hk : s k / ε * (g j - g k) ≤ s k / e k * (g j - g k) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (hs k).le (hepos k) (he k).2)
      (sub_nonneg.2 (hj k))
  have hDl : s k / ε * (g j - g k) ≤ (g j - L) / elo := by
    calc s k / ε * (g j - g k) ≤ T := hk.trans hTk
      _ = Q * (g j - L) := hTQ
      _ ≤ 1 / elo * (g j - L) := mul_le_mul_of_nonneg_right hQ hD
      _ = (g j - L) / elo := by ring
  have hD2 : elo * (s k / ε * (g j - g k)) ≤ g j - L := by
    rw [le_div_iff₀ helo] at hDl; linarith
  have hxj : x j = -((g j - L) / e j) := by rw [hx j]; ring
  have hxle : (g j - L) / ε ≤ (g j - L) / e j :=
    div_le_div_of_nonneg_left hD (hepos j) (he j).2
  refine ⟨by rw [hxj]; exact neg_nonpos.2 (div_nonneg hD (hepos j).le), ?_⟩
  rw [hxj, neg_le_neg_iff]
  refine le_trans ?_ hxle
  rw [le_div_iff₀ hε]
  calc elo / ε ^ 2 * s k * (g j - g k) * ε = elo * (s k / ε * (g j - g k)) := by
        field_simp
    _ ≤ g j - L := hD2

/-- The barrier argument: if every member of a finite family that attains the maximum at `t`
satisfies `ġ_j(t) ≤ −κ(g_j(t) − g*)` (`κ > 0`), and some member is at or above `g*` at the
start `a`, then `g_j(t) ≤ g* + C e^{−κ(t−a)/2}` for all `j` and `t ≥ a`, with `C > 0`. -/
theorem armington_max_barrier {J : ℕ} (hJ : 0 < J) {g g' : Fin J → ℝ → ℝ} {gs κ a : ℝ}
    (hκ : 0 < κ) (hd : ∀ j t, a ≤ t → HasDerivAt (g j) (g' j t) t)
    (hmax : ∀ j t, a ≤ t → (∀ i, g i t ≤ g j t) → g' j t ≤ -(κ * (g j t - gs)))
    (hbr : ∃ k, gs ≤ g k a) :
    ∃ C, 0 < C ∧ ∀ j t, a ≤ t → g j t ≤ gs + C * Real.exp (-(κ / 2) * (t - a)) := by
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  set M : ℝ → ℝ := fun t => Finset.univ.sup' hne (fun i => g i t) with hM
  have hgM : ∀ i t, g i t ≤ M t := fun i t =>
    Finset.le_sup' (fun i => g i t) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hbr
  set C := M a - gs + 1 with hC
  have hCpos : 0 < C := by linarith [hgM k a]
  refine ⟨C, hCpos, fun j t ht => (hgM j t).trans ?_⟩
  set B : ℝ → ℝ := fun u => gs + C * Real.exp (-(κ / 2) * (u - a)) with hB
  have hBd : ∀ u, HasDerivAt B (-(κ / 2) * (B u - gs)) u := by
    intro u
    have h1 : HasDerivAt (fun u => -(κ / 2) * (u - a)) (-(κ / 2)) u := by
      simpa using ((hasDerivAt_id u).sub_const a).const_mul (-(κ / 2))
    have := (h1.exp.const_mul C).const_add gs
    refine this.congr_deriv ?_
    simp only [hB]
    ring
  have hMc : ContinuousOn M (Icc a t) := fun u hu =>
    (ContinuousAt.finset_sup'_apply hne fun i _ => (hd i u hu.1).continuousAt).continuousWithinAt
  refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f' := fun u => -(κ * (M u - gs)))
    hMc ?_ ?_ (fun u _ => (hBd u).continuousAt.continuousWithinAt)
    (fun u _ => (hBd u).hasDerivWithinAt) ?_ (right_mem_Icc.2 ht)
  · intro x hx q hq
    refine Eventually.frequently ?_
    have hxa : a ≤ x := hx.1
    have hall : ∀ i, ∀ᶠ z in 𝓝[>] x, g i z < M x + q * (z - x) := by
      intro i
      rcases (hgM i x).lt_or_eq with hlt | heq
      · have hc : ContinuousAt (fun z => g i z - q * (z - x)) x :=
          (hd i x hxa).continuousAt.sub
            (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
        have hev : ∀ᶠ z in 𝓝 x, g i z - q * (z - x) < M x :=
          hc.eventually_lt continuousAt_const (by simpa using hlt)
        filter_upwards [nhdsWithin_le_nhds hev] with z hz
        linarith
      · have hact : ∀ l, g l x ≤ g i x := fun l => heq ▸ hgM l x
        have hlt : g' i x < q := (hmax i x hxa hact).trans_lt (by rw [heq]; exact hq)
        have hs := ((hd i x hxa).hasDerivWithinAt (s := Ioi x)).limsup_slope_le'
          (lt_irrefl x) hlt
        filter_upwards [hs, self_mem_nhdsWithin] with z hz hzx
        rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hzx)] at hz
        linarith
    filter_upwards [Filter.eventually_all.2 hall, self_mem_nhdsWithin] with z hz hzx
    have hMz : M z < M x + q * (z - x) := (Finset.sup'_lt_iff hne).2 fun i _ => hz i
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 (show x < z from hzx))]
    linarith
  · simp only [hB, sub_self, mul_zero, Real.exp_zero, mul_one, hC]
    linarith
  · intro x _ hMB
    have hpos : 0 < B x - gs := by
      have e : B x - gs = C * Real.exp (-(κ / 2) * (x - a)) := by simp only [hB]; ring
      rw [e]
      exact mul_pos hCpos (Real.exp_pos _)
    change -(κ * (M x - gs)) < -(κ / 2) * (B x - gs)
    rw [hMB]
    nlinarith

/-- Acemoglu, Proof of Proposition 19.10, MS p. 778 (the bracket, `J` countries): if `g`
solves (19.37) and the shares `μ_j r_j^{1−ε}` sum to one, some country grows at most at `g`
and some at least at `g` (`g_j = r_j^τ/ζ_j − ρ_j`; the share of each country falls in its
growth rate). -/
theorem armington_growth_bracket {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε g : ℝ} {r : Fin J → ℝ}
    (hJ : 0 < J) (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε)
    (hg : ∀ j, 0 < ρ j + g) (hF : armingtonF μ ζ ρ τ ε g = 1) (hr : ∀ j, 0 < r j)
    (hn : ∑ j, μ j * r j ^ (1 - ε) = 1) :
    (∃ k, armingtonAKGrowth ζ ρ τ k (r k) ≤ g) ∧ ∃ k, g ≤ armingtonAKGrowth ζ ρ τ k (r k) := by
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have he : (1 - ε) / τ < 0 := div_neg_of_neg_of_pos (by linarith) hτ
  have h38 := fun k => equation_19_38 (ε := ε) (hζ k) hτ (hr k)
    (show r k ^ τ / ζ k - ρ k = armingtonAKGrowth ζ ρ τ k (r k) from rfl)
  unfold armingtonF at hF
  constructor
  · by_contra h
    push Not at h
    have : ∑ j, μ j * r j ^ (1 - ε) < ∑ j, μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun k _ => ?_
      rw [(h38 k).2.2]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (mul_pos (hζ k) (hg k))
        (mul_lt_mul_of_pos_left (by linarith [h k]) (hζ k)) he) (hμ k)
    linarith
  · by_contra h
    push Not at h
    have : ∑ j, μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) < ∑ j, μ j * r j ^ (1 - ε) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun k _ => ?_
      rw [(h38 k).2.2]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (mul_pos (hζ k) (h38 k).1)
        (mul_lt_mul_of_pos_left (by linarith [h k]) (hζ k)) he) (hμ k)
    linarith

/-- A country growing at most at `G` has income share at least `μ [ζ(ρ + G)]^{(1−ε)/τ}`:
`r^τ/ζ − ρ ≤ G` gives `μ r^{1−ε} ≥ μ [ζ(ρ+G)]^{(1−ε)/τ}` (`ε > 1`). -/
theorem armington_share_lower {μ ζ ρ τ ε G r : ℝ} (hμ : 0 < μ) (hζ : 0 < ζ) (hτ : 0 < τ)
    (hε : 1 < ε) (hr : 0 < r) (hle : r ^ τ / ζ - ρ ≤ G) :
    μ * (ζ * (ρ + G)) ^ ((1 - ε) / τ) ≤ μ * r ^ (1 - ε) := by
  have he : (1 - ε) / τ < 0 := div_neg_of_neg_of_pos (by linarith) hτ
  have h38 := equation_19_38 (ε := ε) hζ hτ hr (rfl : r ^ τ / ζ - ρ = r ^ τ / ζ - ρ)
  rw [h38.2.2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hζ h38.1)
    (mul_le_mul_of_nonneg_left (by linarith) hζ.le) he.le) hμ.le

/-- A rental rate whose AK growth rate `r_j^τ/ζ_j − ρ_j` tends to `g` (with `ρ_j + g > 0`)
tends to the steady-state rate (19.38). -/
theorem armington_rate_tendsto_of_growth {J : ℕ} {ζ ρ : Fin J → ℝ} {τ g : ℝ} {j : Fin J}
    {r : ℝ → ℝ} (hζ : 0 < ζ j) (hτ : 0 < τ) (hg : 0 < ρ j + g) (hr : ∀ t, 0 ≤ t → 0 < r t)
    (hgj : Tendsto (fun t => armingtonAKGrowth ζ ρ τ j (r t)) atTop (𝓝 g)) :
    Tendsto r atTop (𝓝 (armingtonSteadyRate ζ ρ τ g j)) := by
  have hcont : ContinuousAt (fun x => (ζ j * (ρ j + x)) ^ (1 / τ)) g :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).rpow_const
      (Or.inl (mul_pos hζ hg).ne')
  refine (hcont.tendsto.comp hgj).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact ((equation_19_38 (ε := 0) hζ hτ (hr t ht) rfl).2.1).symm

/-- The consensus argument (Propositions 19.10 and 19.12, any `J`): suppose that along a path
with positive rental rates and shares `s_j = μ_j r_j^{1−ε}` summing to one, the growth rates
`g_j = r_j^τ/ζ_j − ρ_j` have derivative `τ (r_j^τ/ζ_j) x_j`, where `e_j x_j = L − g_j` with
`e_j ∈ [e_lo, ε]`, `e_lo > 0`, and `Σ s_j x_j = 0` (all for `t ≥ 1`). Then every `g_j` tends
to the root `g*` of (19.37). The leader's rate falls at least at `κ(g_max − g*)`, giving an
exponential upper barrier; the resulting bound on all rates bounds every share from below and
gives the lower barrier. -/
theorem armington_consensus_convergence {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε g elo : ℝ}
    (hJ : 0 < J) (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε)
    (hg : ∀ j, 0 < ρ j + g) (hF : armingtonF μ ζ ρ τ ε g = 1) (helo : 0 < elo)
    {r x e : Fin J → ℝ → ℝ} {L : ℝ → ℝ} (hr : ∀ j t, 1 ≤ t → 0 < r j t)
    (hn : ∀ t, 1 ≤ t → ∑ j, μ j * r j t ^ (1 - ε) = 1)
    (hd : ∀ j t, 1 ≤ t → HasDerivAt (fun u => armingtonAKGrowth ζ ρ τ j (r j u))
      (τ * (r j t ^ τ / ζ j) * x j t) t)
    (he : ∀ j t, 1 ≤ t → elo ≤ e j t ∧ e j t ≤ ε)
    (hB : ∀ j t, 1 ≤ t → e j t * x j t = L t - armingtonAKGrowth ζ ρ τ j (r j t))
    (hA : ∀ t, 1 ≤ t → ∑ j, μ j * r j t ^ (1 - ε) * x j t = 0) :
    ∀ j, Tendsto (fun t => armingtonAKGrowth ζ ρ τ j (r j t)) atTop (𝓝 g) := by
  set G : Fin J → ℝ → ℝ := fun j t => armingtonAKGrowth ζ ρ τ j (r j t) with hGdef
  set A : Fin J → ℝ → ℝ := fun j t => τ * (r j t ^ τ / ζ j) with hAdef
  set s : Fin J → ℝ → ℝ := fun j t => μ j * r j t ^ (1 - ε) with hsdef
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have hεpos : 0 < ε := by linarith
  have hspos : ∀ j t, 1 ≤ t → 0 < s j t := fun j t ht =>
    mul_pos (hμ j) (Real.rpow_pos_of_pos (hr j t ht) _)
  have hsum : ∀ t, 1 ≤ t → ∑ j, s j t = 1 := hn
  have hsle : ∀ j t, 1 ≤ t → s j t ≤ 1 := fun j t ht => by
    rw [← hsum t ht]
    exact Finset.single_le_sum (f := fun i => s i t) (fun i _ => (hspos i t ht).le)
      (Finset.mem_univ j)
  -- the lower bound on the coefficient `τ r_j^τ/ζ_j`
  set cf : Fin J → ℝ := fun j => τ * (μ j ^ (τ / (ε - 1)) / ζ j) with hcf
  set c := Finset.univ.inf' hne cf with hcdef
  have hcpos : 0 < c := (Finset.lt_inf'_iff hne).2 fun j _ => by
    have := hμ j; have := hζ j; simp only [hcf]; positivity
  have hcoef : ∀ j t, 1 ≤ t → c ≤ A j t := fun j t ht =>
    (Finset.inf'_le cf (Finset.mem_univ j)).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (armington_rpow_tau_lower (hμ j) (hr j t ht) hε hτ.le
        (hsle j t ht)) (hζ j).le) hτ.le)
  have hbr : ∀ t, 1 ≤ t → (∃ k, G k t ≤ g) ∧ ∃ k, g ≤ G k t := fun t ht =>
    armington_growth_bracket hJ hμ hζ hτ hε hg hF (fun j => hr j t ht) (hn t ht)
  -- shares of countries growing at most at a level `U` are bounded below
  have hshare : ∀ U, (∀ j, 0 < ρ j + U) → ∃ σ, 0 < σ ∧
      ∀ k t, 1 ≤ t → G k t ≤ U → σ ≤ s k t := by
    intro U hU
    set sf : Fin J → ℝ := fun k => μ k * (ζ k * (ρ k + U)) ^ ((1 - ε) / τ) with hsf
    refine ⟨Finset.univ.inf' hne sf, (Finset.lt_inf'_iff hne).2 fun k _ => ?_,
      fun k t ht hk => (Finset.inf'_le sf (Finset.mem_univ k)).trans ?_⟩
    · have := hμ k
      have := Real.rpow_pos_of_pos (mul_pos (hζ k) (hU k)) ((1 - ε) / τ)
      positivity
    · exact armington_share_lower (hμ k) (hζ k) hτ hε (hr k t ht) hk
  have hratio : 0 < elo / ε ^ 2 := by positivity
  -- stage 1: the upper barrier
  obtain ⟨σ, hσ, hσs⟩ := hshare g hg
  set κ := c * (elo / ε ^ 2) * σ with hκ
  have hκpos : 0 < κ := by positivity
  obtain ⟨C1, hC1, hup⟩ := armington_max_barrier (g := G) (gs := g) (a := 1) hJ hκpos hd
    (fun j t ht hj => by
      obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := hbr t ht
      obtain ⟨hx0, hxk⟩ := armington_consensus_max_rate (fun i => hspos i t ht) (hsum t ht) helo
        (fun i => he i t ht) (fun i => hB i t ht) (hA t ht) hj k
      have hgj : g ≤ G j t := hk'.trans (hj k')
      have hsk := hσs k t ht hk
      have h1 : elo / ε ^ 2 * σ * (G j t - g) ≤ elo / ε ^ 2 * s k t * (G j t - G k t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsk hratio.le) (by linarith)
          (by linarith) (mul_pos hratio (hspos k t ht)).le
      have h2 : A j t * x j t ≤ c * x j t := mul_le_mul_of_nonpos_right (hcoef j t ht) hx0
      have h3 : c * x j t ≤ c * -(elo / ε ^ 2 * σ * (G j t - g)) :=
        mul_le_mul_of_nonneg_left (by linarith) hcpos.le
      change A j t * x j t ≤ -(κ * (G j t - g))
      calc A j t * x j t ≤ c * -(elo / ε ^ 2 * σ * (G j t - g)) := h2.trans h3
        _ = -(κ * (G j t - g)) := by rw [hκ]; ring)
    ((hbr 1 le_rfl).2)
  -- stage 2: the lower barrier
  have hU : ∀ j, 0 < ρ j + (g + C1) := fun j => by linarith [hg j]
  obtain ⟨σ', hσ', hσs'⟩ := hshare (g + C1) hU
  have hGU : ∀ k t, 1 ≤ t → G k t ≤ g + C1 := fun k t ht => by
    have := hup k t ht
    have : Real.exp (-(κ / 2) * (t - 1)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ t - 1 := by linarith
      nlinarith)
    nlinarith
  set κ' := c * (elo / ε ^ 2) * σ' with hκ'
  have hκ'pos : 0 < κ' := by positivity
  obtain ⟨C2, -, hlo⟩ := armington_max_barrier (g := fun j t => -G j t)
    (g' := fun j t => -(A j t * x j t)) (gs := -g) (a := 1) hJ hκ'pos
    (fun j t ht => (hd j t ht).neg)
    (fun j t ht hj => by
      have hj' : ∀ i, G j t ≤ G i t := fun i => by linarith [hj i]
      obtain ⟨⟨k', hk'⟩, ⟨k, hk⟩⟩ := hbr t ht
      obtain ⟨hx0, hxk⟩ := armington_consensus_max_rate (x := fun i => -x i t)
        (g := fun i => -G i t) (L := -L t) (fun i => hspos i t ht) (hsum t ht) helo
        (fun i => he i t ht) (fun i => by rw [mul_neg, hB i t ht]; ring)
        (by rw [← neg_eq_zero, ← hA t ht, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring) hj k
      have hgj : G j t ≤ g := (hj' k').trans hk'
      have hsk := hσs' k t ht (hGU k t ht)
      have h1 : elo / ε ^ 2 * σ' * (g - G j t) ≤ elo / ε ^ 2 * s k t * (G k t - G j t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsk hratio.le) (by linarith)
          (by linarith) (mul_pos hratio (hspos k t ht)).le
      have h2 : c * x j t ≤ A j t * x j t :=
        mul_le_mul_of_nonneg_right (hcoef j t ht) (by linarith)
      have h3 : c * (elo / ε ^ 2 * σ' * (g - G j t)) ≤ c * x j t :=
        mul_le_mul_of_nonneg_left (by linarith) hcpos.le
      change -(A j t * x j t) ≤ -(κ' * (-G j t - -g))
      have : κ' * (-G j t - -g) = c * (elo / ε ^ 2 * σ' * (g - G j t)) := by rw [hκ']; ring
      rw [this]
      linarith)
    (by obtain ⟨k, hk⟩ := (hbr 1 le_rfl).1; exact ⟨k, show -g ≤ -G k 1 by linarith⟩)
  -- squeeze
  intro j
  have hE : ∀ (C k : ℝ), 0 < k →
      Tendsto (fun t : ℝ => C * Real.exp (-(k / 2) * (t - 1))) atTop (𝓝 0) := by
    intro C k hk
    have h0 : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) tendsto_id
    have h1 : Tendsto (fun t : ℝ => -(k / 2) * (t - 1)) atTop atBot :=
      h0.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  have hupper := (hE C1 κ hκpos).const_add g
  have hlower := (hE C2 κ' hκ'pos).const_sub g
  rw [add_zero] at hupper
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have := hlo j t ht
    linarith
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact hup j t ht

/-- Acemoglu, Proposition 19.10 (global stability) and Exercise 19.14, MS pp. 777–778, 803,
for every number `J ≥ 1` of countries: along every AK world path with differentiable rental
rates, each country's growth rate tends to `g*` (the root of (19.37)) and each rental rate to
(19.38). The identities `ε ṙ_j/r_j = Ẏ/Y − g_j`, `Σ s_j ṙ_j/r_j = 0`
(`armington_log_derivative_identities`) feed `armington_consensus_convergence` with
`e_j = ε`. -/
theorem armington_global_stability {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    armingtonGlobalStability J μ ζ ρ τ ε := by
  intro r K r' hw hr'
  obtain ⟨g, hg, hF⟩ := armingtonF_root_exists (ρ := ρ) hJ hμ hζ hτ hε
  have h1 : ∀ t : ℝ, 1 ≤ t → 0 < t := fun t ht => by linarith
  have hgj := armington_consensus_convergence (x := fun j t => r' j t / r j t)
    (e := fun _ _ => ε) (elo := ε)
    (L := fun t => (∑ i, (r' i t * K i t + r i t * (K i t *
      armingtonAKGrowth ζ ρ τ i (r i t)))) / (∑ i, r i t * K i t))
    hJ hμ hζ hτ hε hg hF (by linarith) (fun j t ht => hw.r_pos j t (h1 t ht).le)
    (fun t ht => armington_world_normalisation hw (fun _ _ hx => hx) hJ (h1 t ht).le)
    (fun j t ht => armington_growth_hasDerivAt (hw.r_pos j t (h1 t ht).le)
      (hr' j t (h1 t ht).le))
    (fun _ _ _ => ⟨le_rfl, le_rfl⟩)
    (fun j t ht => (armington_log_derivative_identities hw hr' hμ hJ hε (h1 t ht)).1 j)
    (fun t ht => (armington_log_derivative_identities hw hr' hμ hJ hε (h1 t ht)).2)
  exact ⟨g, hg, hF, fun j => ⟨armington_rate_tendsto_of_growth (hζ j) hτ (hg j)
    (fun t ht => hw.r_pos j t ht) (hgj j), hgj j⟩⟩

/-- Acemoglu, Proposition 19.10, MS p. 777 (global stability), every `J ≥ 1`
(`armington_global_stability`); unconditional form of the `J`-country claim
`armingtonGlobalStability`. -/
theorem proposition_19_10_stability {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    armingtonGlobalStability J μ ζ ρ τ ε :=
  armington_global_stability hJ hμ hζ hτ hε

/-- Acemoglu, Exercise 19.14, MS p. 803: a rigorous proof of the global stability in
Proposition 19.10, every `J ≥ 1` (`armington_global_stability`). -/
theorem exercise_19_14 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : 1 < ε) :
    armingtonGlobalStability J μ ζ ρ τ ε :=
  armington_global_stability hJ hμ hζ hτ hε

/-- `armingtonGlobalStability` needs `J ≥ 1`: with no countries the conditions of a world path
hold trivially but (19.37) has no root (its left side is the empty sum `0`). -/
theorem armington_global_stability_zero_false {μ ζ ρ : Fin 0 → ℝ} {τ ε : ℝ} :
    ¬ armingtonGlobalStability 0 μ ζ ρ τ ε := by
  intro h
  obtain ⟨g, -, hF, -⟩ := h (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0)
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    (fun j => j.elim0)
  simp [armingtonF] at hF

/-- Acemoglu, Proposition 19.12 (global stability) and Exercise 19.18, MS pp. 782, 803, for
every `J ≥ 1`, in the general model with income `Y_j = K_j(r_j + β_j r_j^{1−τ})`
(`β_j > 0`, `0 < τ < 1`, `ε > 1`): growth rates tend to `g*` and rental rates to (19.38).
The identities (`armington_general_log_derivative_identities`) have
`e_j = ε − 1 + η_j`, `η_j = r_j h_j'/h_j ∈ (0, 1]`, so `e_j ∈ [ε − 1, ε]`, and
`armington_consensus_convergence` applies. -/
theorem armington_general_global_stability {J : ℕ} {μ ζ ρ β : Fin J → ℝ} {τ ε : ℝ}
    (hJ : 0 < J) (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hε : 1 < ε) : armingtonGeneralGlobalStability J μ ζ ρ β τ ε := by
  intro r K r' hw hr'
  have hh : ∀ j x, 0 < x → 0 < armingtonGeneralIncome β τ j x := fun j x hx => by
    unfold armingtonGeneralIncome
    have := hβ j
    positivity
  set h' : Fin J → ℝ → ℝ := fun j x => 1 + β j * ((1 - τ) * x ^ (-τ)) with hh'
  have hhd : ∀ j x, 0 < x → HasDerivAt (armingtonGeneralIncome β τ j) (h' j x) x :=
    fun j x hx => armington_general_income_hasDerivAt j hx
  obtain ⟨g, hg, hF⟩ := armingtonF_root_exists (ρ := ρ) hJ hμ hζ hτ hε
  have h1 : ∀ t : ℝ, 1 ≤ t → 0 < t := fun t ht => by linarith
  have heb : ∀ j u, 0 ≤ u → ε - 1 ≤ ε - 1 + r j u * h' j (r j u) /
      armingtonGeneralIncome β τ j (r j u) ∧ ε - 1 + r j u * h' j (r j u) /
      armingtonGeneralIncome β τ j (r j u) ≤ ε := by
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
    constructor <;> linarith
  have hgj := armington_consensus_convergence (x := fun j t => r' j t / r j t)
    (e := fun j u => ε - 1 + r j u * h' j (r j u) / armingtonGeneralIncome β τ j (r j u))
    (elo := ε - 1)
    (L := fun t => (∑ i, (K i t * armingtonAKGrowth ζ ρ τ i (r i t) *
      armingtonGeneralIncome β τ i (r i t) + K i t * (h' i (r i t) * r' i t))) /
        (∑ i, K i t * armingtonGeneralIncome β τ i (r i t)))
    hJ hμ hζ hτ hε hg hF (by linarith) (fun j t ht => hw.r_pos j t (h1 t ht).le)
    (fun t ht => armington_world_normalisation hw hh hJ (h1 t ht).le)
    (fun j t ht => armington_growth_hasDerivAt (hw.r_pos j t (h1 t ht).le)
      (hr' j t (h1 t ht).le))
    (fun j t ht => heb j t (h1 t ht).le)
    (fun j t ht =>
      (armington_general_log_derivative_identities hw hh hhd hr' hμ hJ hε (h1 t ht)).1 j)
    (fun t ht => (armington_general_log_derivative_identities hw hh hhd hr' hμ hJ hε
      (h1 t ht)).2)
  exact ⟨g, hg, hF, fun j => ⟨armington_rate_tendsto_of_growth (hζ j) hτ (hg j)
    (fun t ht => hw.r_pos j t ht) (hgj j), hgj j⟩⟩

/-- Acemoglu, Proposition 19.12, MS p. 782 (global stability), every `J ≥ 1`
(`armington_general_global_stability`); unconditional form of
`armingtonGeneralGlobalStability`. -/
theorem proposition_19_12_stability {J : ℕ} {μ ζ ρ β : Fin J → ℝ} {τ ε : ℝ}
    (hJ : 0 < J) (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hε : 1 < ε) : armingtonGeneralGlobalStability J μ ζ ρ β τ ε :=
  armington_general_global_stability hJ hμ hζ hβ hτ hτ1 hε

/-- Acemoglu, Exercise 19.18, MS p. 803 (stability part of Proposition 19.12), every `J ≥ 1`
(`armington_general_global_stability`). -/
theorem exercise_19_18_stability {J : ℕ} {μ ζ ρ β : Fin J → ℝ} {τ ε : ℝ}
    (hJ : 0 < J) (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hβ : ∀ j, 0 < β j) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hε : 1 < ε) : armingtonGeneralGlobalStability J μ ζ ρ β τ ε :=
  armington_general_global_stability hJ hμ hζ hβ hτ hτ1 hε

end ArmingtonGlobalStability

end Acemoglu.TradeAndGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercises 19.19–19.22 on the Acemoglu–Ventura model (Acemoglu, §19.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 19, Exercises 19.19–19.22,
MS pp. 803–804.

* Exercise 19.19: openness `τ` raises the world growth rate `g*` when every
  `ζ_j(ρ_j + g*) > 1` (`exercise_19_19_4`) and lowers it when every `ζ_j(ρ_j + g*) < 1`
  (`exercise_19_19_4_lower`); both cases occur (`exercise_19_19_1`, two symmetric worlds with
  explicit roots `2^τ − 1` and `4·2^{−τ} − 1`). Part (2), "even when `τ` does not increase
  growth it increases world welfare", fails under the text's normalisation: in the second world
  steady-state consumption is `C_j = ρ_j ζ_j K_j` (`armington_consumption_from_capital`) and a
  rise of `τ` from `1/4` to `1/2` lowers growth and every country's welfare at every horizon
  (`armington_symmetric_world_path`, `exercise_19_19_2_printed_false`).
* Exercise 19.20: with constant saving rates `s_j` the law of motion is (19.34) with `ζ_j/s_j`
  and `ρ_j = 0` (`exercise_19_20_law`); there is a unique steady-state growth rate and a
  steady state with constant positive prices (`exercise_19_20`), so the steady state is not
  degenerate (`exercise_19_20_printed_false`).
* Exercise 19.21: with `ε < 1` the left side of (19.37) is increasing (`armingtonF_strictMonoOn`),
  the steady-state growth rate is unique, and more patient countries are relatively poorer
  (`exercise_19_21`).
* Exercise 19.23(2)–(3): per-variety profit `τYp^{1−ε}/ε` at the monopoly price
  (`exercise_19_23_2_profit`), labour clearing with R&D labour (`exercise_19_23_2_labour`),
  and the trade balance with varieties and markups (`exercise_19_23_3`).
* Exercise 19.22(1): with terms-of-trade effects, the marginal export revenue of capital is
  `(1 − 1/ε)p < p`, so a country planner would move capital out of exports
  (`exercise_19_22_1`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology Set Real
open Acemoglu.NeoclassicalGrowth

section ArmingtonExercises

/-- `(1−ε)/τ < (1−ε)/τ'` for `0 < τ < τ'` and `ε > 1`. -/
theorem armington_exponent_lt {ε τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ < τ') (hε : 1 < ε) :
    (1 - ε) / τ < (1 - ε) / τ' := by
  rw [div_lt_div_iff₀ hτ (hτ.trans hττ')]
  nlinarith

/-- Acemoglu, Exercise 19.19(4), MS p. 803: a sufficient condition for more openness to raise
world growth. If `g` solves (19.37) at `τ`, `g'` solves it at `τ' > τ`, and every
`ζ_j(ρ_j + g) > 1` (every steady-state rental rate exceeds one), then `g < g'`. -/
theorem exercise_19_19_4 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ τ' ε g g' : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hττ' : τ < τ') (hε : 1 < ε)
    (hF : armingtonF μ ζ ρ τ ε g = 1) (hg' : ∀ j, 0 < ρ j + g')
    (hF' : armingtonF μ ζ ρ τ' ε g' = 1) (hx : ∀ j, 1 < ζ j * (ρ j + g)) : g < g' := by
  have hg : ∀ j, 0 < ρ j + g := fun j => pos_of_mul_pos_right (one_pos.trans (hx j)) (hζ j).le
  have hlt : 1 < armingtonF μ ζ ρ τ' ε g := by
    rw [← hF]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j _ => ?_
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (hx j)
      (armington_exponent_lt hτ hττ' hε)) (hμ j)
  by_contra h
  have := (armingtonF_strictAntiOn hJ hμ hζ (hτ.trans hττ') hε).antitoneOn hg' hg (not_lt.mp h)
  linarith

/-- Acemoglu, Exercise 19.19(1), MS p. 803 (the opposite case): if every `ζ_j(ρ_j + g) < 1`,
more openness lowers world growth, `g' < g`. -/
theorem exercise_19_19_4_lower {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ τ' ε g g' : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hττ' : τ < τ') (hε : 1 < ε)
    (hg : ∀ j, 0 < ρ j + g) (hF : armingtonF μ ζ ρ τ ε g = 1) (hg' : ∀ j, 0 < ρ j + g')
    (hF' : armingtonF μ ζ ρ τ' ε g' = 1) (hx : ∀ j, ζ j * (ρ j + g) < 1) : g' < g := by
  have hlt : armingtonF μ ζ ρ τ' ε g < 1 := by
    rw [← hF]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j _ => ?_
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt
      (mul_pos (hζ j) (hg j)) (hx j) (armington_exponent_lt hτ hττ' hε)) (hμ j)
  by_contra h
  have := (armingtonF_strictAntiOn hJ hμ hζ (hτ.trans hττ') hε).antitoneOn hg hg' (not_lt.mp h)
  linarith

/-- `(2^a)^{−1/a} = 1/2` for `a ≠ 0`. -/
theorem armington_two_rpow_inv {a : ℝ} (ha : a ≠ 0) : ((2 : ℝ) ^ a) ^ ((1 - 2) / a) = 1 / 2 := by
  rw [← Real.rpow_mul (by norm_num)]
  have : a * ((1 - 2) / a) = -1 := by field_simp; ring
  rw [this, Real.rpow_neg_one, one_div]

/-- Acemoglu, Exercise 19.19(1), MS p. 803: more openness need not raise growth. In the
symmetric two-country world with `μ_j = ζ_j = ρ_j = 1`, `ε = 2`, the root of (19.37) is
`g*(τ) = 2^τ − 1`, increasing in `τ`; with `μ_j = ζ_j = 1/4`, `ρ_j = 1`, `ε = 2` it is
`g*(τ) = 4·2^{−τ} − 1`, decreasing in `τ`. (By `equation_19_37` these are the unique roots.) -/
theorem exercise_19_19_1 :
    (∀ τ : ℝ, 0 < τ → (∀ j : Fin 2, 0 < (fun _ => (1 : ℝ)) j + (2 ^ τ - 1)) ∧
      armingtonF (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) (fun _ => 1) τ 2 (2 ^ τ - 1) = 1) ∧
    (∀ τ τ' : ℝ, τ < τ' → (2 : ℝ) ^ τ - 1 < 2 ^ τ' - 1) ∧
    (∀ τ : ℝ, 0 < τ → (∀ j : Fin 2, 0 < (fun _ => (1 : ℝ)) j + (4 * 2 ^ (-τ) - 1)) ∧
      armingtonF (fun _ : Fin 2 => (1 / 4 : ℝ)) (fun _ => 1 / 4) (fun _ => 1) τ 2
        (4 * 2 ^ (-τ) - 1) = 1) ∧
    (∀ τ τ' : ℝ, τ < τ' → 4 * (2 : ℝ) ^ (-τ') - 1 < 4 * 2 ^ (-τ) - 1) := by
  refine ⟨fun τ hτ => ⟨fun _ => by simp only; linarith [Real.rpow_pos_of_pos two_pos τ], ?_⟩,
    fun τ τ' h => by linarith [Real.rpow_lt_rpow_of_exponent_lt one_lt_two h],
    fun τ hτ => ⟨fun _ => by simp only; linarith [Real.rpow_pos_of_pos two_pos (-τ)], ?_⟩,
    fun τ τ' h => by linarith [Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg h)]⟩
  · unfold armingtonF
    simp only [Fin.sum_univ_two, one_mul, add_sub_cancel]
    rw [armington_two_rpow_inv hτ.ne']
    norm_num
  · unfold armingtonF
    simp only [Fin.sum_univ_two]
    have e : (1 / 4 : ℝ) * (1 + (4 * 2 ^ (-τ) - 1)) = 2 ^ (-τ) := by ring
    have e2 : -τ * ((1 - 2) / τ) = 1 := by field_simp; ring
    rw [e, ← Real.rpow_mul (by norm_num), e2, Real.rpow_one]
    norm_num

/-- Acemoglu, (19.30) with (19.32), MS p. 776: with `p^C = r^{1−τ}` and `p^I = ζ r^{1−τ}`, the
consumption rule `p^C C = ρ p^I K` reads `C = ρ ζ K`. -/
theorem armington_consumption_from_capital {r τ ζ ρ K C : ℝ} (hr : 0 < r)
    (h1930 : r ^ (1 - τ) * C = ρ * (ζ * r ^ (1 - τ)) * K) : C = ρ * ζ * K := by
  have := (Real.rpow_pos_of_pos hr (1 - τ)).ne'
  have h : r ^ (1 - τ) * C = r ^ (1 - τ) * (ρ * ζ * K) := by rw [h1930]; ring
  exact mul_left_cancel₀ this h

/-- The symmetric steady state of the second world of `exercise_19_19_1`
(`μ_j = ζ_j = 1/4`, `ρ_j = 1`, `ε = 2`): for every `τ > 0`, `r_j = 1/2` and
`K_j(t) = e^{g t}`, `g = 4·2^{−τ} − 1`, is a world equilibrium from `K_j(0) = 1`. -/
theorem armington_symmetric_world_path {τ : ℝ} :
    ArmingtonWorld 2 (fun _ => 1 / 4) 2 (armingtonAKGrowth (fun _ => 1 / 4) (fun _ => 1) τ)
      (fun _ x => x) (fun _ _ => 1 / 2) (fun _ t => Real.exp ((4 * 2 ^ (-τ) - 1) * t)) := by
  refine ⟨fun _ _ _ => Real.exp_pos _, fun _ _ _ => by norm_num, fun j t _ => ?_,
    fun j t _ => ?_⟩
  · have hE : HasDerivAt (fun s => Real.exp ((4 * 2 ^ (-τ) - 1) * s))
        (Real.exp ((4 * 2 ^ (-τ) - 1) * t) * (4 * 2 ^ (-τ) - 1)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (4 * (2 : ℝ) ^ (-τ) - 1)).exp
    refine hE.congr_deriv ?_
    unfold armingtonAKGrowth
    rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow, Real.rpow_neg zero_le_two]
    field_simp
  · simp only [Fin.sum_univ_two]
    have : (1 / 2 : ℝ) ^ ((1 : ℝ) - 2) = 2 := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
    rw [this]
    ring

/-- Acemoglu, Exercise 19.19(2), MS p. 803, refuted under the text's normalisation (`χ` chosen
so that (19.32) holds for every `τ`): in the second world of `exercise_19_19_1`, raising `τ`
from `1/4` to `1/2` does not raise growth (`g*` falls), and from the same capital stocks
`K_j(0) = 1` (the symmetric steady state for both values of `τ`, with `C_j = ρζK_j`) every
country's discounted log utility `∫_0^T e^{−t} log C_j` is strictly lower at every horizon
`T > 0`. So openness that does not raise growth need not raise world welfare. -/
theorem exercise_19_19_2_printed_false :
    let g := 4 * (2 : ℝ) ^ (-(1 / 4 : ℝ)) - 1
    let g' := 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1
    g' < g ∧
      ∀ T : ℝ, 0 < T →
        household_objective 1 0 Real.log (fun t => 1 * (1 / 4) * Real.exp (g' * t)) T <
          household_objective 1 0 Real.log (fun t => 1 * (1 / 4) * Real.exp (g * t)) T := by
  intro g g'
  have hlt : g' < g := (exercise_19_19_1).2.2.2 (1 / 4) (1 / 2) (by norm_num)
  refine ⟨hlt, fun T hT => ?_⟩
  unfold household_objective
  have hlog : ∀ (a t : ℝ), Real.log (1 * (1 / 4) * Real.exp (a * t)) = Real.log (1 / 4) + a * t :=
    fun a t => by
      rw [one_mul, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  simp only [hlog]
  have hc : ∀ a : ℝ, ContinuousOn (fun t => Real.exp (-(1 - 0) * t) *
      (Real.log (1 / 4) + a * t)) (Icc 0 T) := fun a => by fun_prop
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
    (hc g') (hc g) (fun t ht => ?_) ⟨T, ⟨hT.le, le_rfl⟩, ?_⟩
  · have : g' * t ≤ g * t := mul_le_mul_of_nonneg_right hlt.le ht.1.le
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  · have : g' * T < g * T := mul_lt_mul_of_pos_right hlt hT
    exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)

/-- Acemoglu, Exercise 19.20, MS pp. 803–804 (the law of motion): if country `j` saves the
constant fraction `s` of its income, `p^I K̇ = s r K` with `p^I = ζ r^{1−τ}`, capital grows at
`s r^τ/ζ = r^τ/(ζ/s) − 0`: the AK law (19.34) with `ζ/s` in place of `ζ` and `ρ = 0`. -/
theorem exercise_19_20_law {s r K ζ τ : ℝ} (hr : 0 < r) :
    s * (r * K) / (ζ * r ^ (1 - τ)) = K * (r ^ τ / (ζ / s) - 0) := by
  have h := armington_return_investment_units (ζ := ζ) (τ := τ) hr
  rw [sub_zero, div_div_eq_mul_div]
  calc s * (r * K) / (ζ * r ^ (1 - τ)) = s * K * (r / (ζ * r ^ (1 - τ))) := by ring
    _ = _ := by rw [h]; ring

/-- Acemoglu, Exercise 19.20, MS pp. 803–804 (corrected): with constant saving rates
`s_j > 0` and `ε > 1`, there is a unique `g > 0` with
`Σ_j μ_j (ζ_j g/s_j)^{(1−ε)/τ} = 1`; by `armington_ak_steady_state_path` there is then, at every
scale, a steady-state world equilibrium in which every rental rate (terms of trade) is the
constant `(ζ_j g/s_j)^{1/τ} > 0`. -/
theorem exercise_19_20 {J : ℕ} {μ ζ s : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hs : ∀ j, 0 < s j) (hτ : 0 < τ) (hε : 1 < ε) :
    ∃! g, (∀ _j : Fin J, (0 : ℝ) < 0 + g) ∧
      armingtonF μ (fun j => ζ j / s j) (fun _ => 0) τ ε g = 1 := by
  exact equation_19_37 hJ hμ (fun j => div_pos (hζ j) (hs j)) hτ hε

/-- Acemoglu, Exercise 19.20, MS pp. 803–804, as printed, for a country `j` (e.g. the highest
saver): in every equilibrium of the constant-saving model, the price of `j`'s goods `r_j(t)`
tends to zero. -/
def exercise_19_20_printed {J : ℕ} (μ ζ s : Fin J → ℝ) (τ ε : ℝ) (j : Fin J) : Prop :=
  ∀ r K : Fin J → ℝ → ℝ,
    ArmingtonWorld J μ ε (armingtonAKGrowth (fun i => ζ i / s i) (fun _ : Fin J => (0 : ℝ)) τ)
      (fun _ x => x) r K → Tendsto (r j) atTop (𝓝 0)

/-- Acemoglu, Exercise 19.20, refuted: for every admissible world and every country `j` the
steady state of `exercise_19_20` has a constant positive price of `j`'s goods. -/
theorem exercise_19_20_printed_false {J : ℕ} {μ ζ s : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hs : ∀ j, 0 < s j) (hτ : 0 < τ) (hε : 1 < ε)
    (j : Fin J) : ¬ exercise_19_20_printed μ ζ s τ ε j := by
  intro h
  have hζ' : ∀ i, 0 < ζ i / s i := fun i => div_pos (hζ i) (hs i)
  obtain ⟨g, hg, hF⟩ := armingtonF_root_exists (ρ := fun _ => 0) hJ hμ hζ' hτ hε
  have hw := armington_ak_steady_state_path hμ hζ' hτ hg hF one_pos
  have hlim := h _ _ hw
  have hpos : 0 < armingtonSteadyRate (fun i => ζ i / s i) (fun _ => 0) τ g j :=
    Real.rpow_pos_of_pos (mul_pos (hζ' j) (hg j)) _
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- With `ε < 1`, the left side of (19.37) is strictly increasing in `g`. -/
theorem armingtonF_strictMonoOn {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : ε < 1) :
    StrictMonoOn (armingtonF μ ζ ρ τ ε) {g | ∀ j, 0 < ρ j + g} := by
  intro g₁ h₁ g₂ _ hlt
  have he : 0 < (1 - ε) / τ := div_pos (by linarith) hτ
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j _ => ?_
  refine mul_lt_mul_of_pos_left ?_ (hμ j)
  exact Real.rpow_lt_rpow (mul_pos (hζ j) (h₁ j)).le
    (mul_lt_mul_of_pos_left (by linarith) (hζ j)) he

/-- Acemoglu, Exercise 19.21, MS p. 804: with `ε < 1`, (i) the steady-state growth rate is the
unique root of (19.37) (the left side is now increasing in `g`); every equilibrium with constant
rates is characterised as in Proposition 19.10 (`armington_ak_steady_state_characterisation`,
which does not use `ε > 1`); and (ii) of two countries that differ only in patience, the more
patient one (lower `ρ_j`) has the lower steady-state income share (19.39). -/
theorem exercise_19_21 {J : ℕ} {μ ζ ρ : Fin J → ℝ} {τ ε : ℝ} (hJ : 0 < J)
    (hμ : ∀ j, 0 < μ j) (hζ : ∀ j, 0 < ζ j) (hτ : 0 < τ) (hε : ε < 1) :
    (∀ g g', (∀ j, 0 < ρ j + g) → armingtonF μ ζ ρ τ ε g = 1 →
      (∀ j, 0 < ρ j + g') → armingtonF μ ζ ρ τ ε g' = 1 → g = g') ∧
    ∀ g j k, (∀ i, 0 < ρ i + g) → μ j = μ k → ζ j = ζ k → ρ j < ρ k →
      μ j * (ζ j * (ρ j + g)) ^ ((1 - ε) / τ) < μ k * (ζ k * (ρ k + g)) ^ ((1 - ε) / τ) := by
  refine ⟨fun g g' hg hF hg' hF' =>
    (armingtonF_strictMonoOn hJ hμ hζ hτ hε).injOn hg hg' (hF.trans hF'.symm),
    fun g j k hg hμjk hζjk hρ => ?_⟩
  rw [← hμjk, ← hζjk]
  refine mul_lt_mul_of_pos_left ?_ (hμ j)
  exact Real.rpow_lt_rpow (mul_pos (hζ j) (hg j)).le
    (mul_lt_mul_of_pos_left (by linarith) (hζ j)) (div_pos (by linarith) hτ)

/-- Acemoglu, Exercise 19.22(1), MS p. 804: a country whose export revenue from supplying `x`
units of its varieties is `R(x) = A x^{1−1/ε}` (world CES demand, `A = (μ_j τY)^{1/ε}`, the
world taken as given) faces the export price `p(x) = A x^{−1/ε}`, but its marginal revenue is
`(1 − 1/ε)p(x) < p(x)`. The competitive allocation values capital in every use at the
competitive price `p_c = p(x_c)`; a country planner who internalises the terms of trade gains
by halving exports: `R(x_c/2) + p_c(K − x_c/2) > R(x_c) + p_c(K − x_c)`. So the equilibrium in
the text is not the country planners' equilibrium. -/
theorem exercise_19_22_1 {A ε x K : ℝ} (hA : 0 < A) (hε : 1 < ε) (hx : 0 < x) :
    HasDerivAt (fun y => A * y ^ (1 - 1 / ε)) ((1 - 1 / ε) * (A * x ^ (-(1 / ε)))) x ∧
      (1 - 1 / ε) * (A * x ^ (-(1 / ε))) < A * x ^ (-(1 / ε)) ∧
      A * x ^ (1 - 1 / ε) + A * x ^ (-(1 / ε)) * (K - x) <
        A * (x / 2) ^ (1 - 1 / ε) + A * x ^ (-(1 / ε)) * (K - x / 2) := by
  have hε0 : 0 < 1 / ε := by positivity
  have hq1 : 1 - 1 / ε < 1 := by linarith
  have hp : 0 < A * x ^ (-(1 / ε)) := mul_pos hA (Real.rpow_pos_of_pos hx _)
  refine ⟨?_, by nlinarith, ?_⟩
  · have := (Real.hasDerivAt_rpow_const (p := 1 - 1 / ε) (Or.inl hx.ne')).const_mul A
    refine this.congr_deriv ?_
    rw [show 1 - 1 / ε - 1 = -(1 / ε) by ring]
    ring
  · have hxq : x ^ (-(1 / ε)) * x = x ^ (1 - 1 / ε) := by
      rw [show (1 : ℝ) - 1 / ε = -(1 / ε) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
    have hhalf : (x / 2) ^ (1 - 1 / ε) = x ^ (1 - 1 / ε) * (1 / 2) ^ (1 - 1 / ε) := by
      rw [div_eq_mul_one_div x 2, Real.mul_rpow hx.le (by norm_num)]
    have hgt : (1 / 2 : ℝ) ^ (1 : ℝ) < (1 / 2) ^ (1 - 1 / ε) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hq1
    rw [Real.rpow_one] at hgt
    have hxpos : 0 < A * x ^ (1 - 1 / ε) := mul_pos hA (Real.rpow_pos_of_pos hx _)
    have key : A * x ^ (1 - 1 / ε) * (1 / 2) < A * x ^ (1 - 1 / ε) * (1 / 2) ^ (1 - 1 / ε) :=
      mul_lt_mul_of_pos_left hgt hxpos
    rw [hhalf]
    have e : A * x ^ (-(1 / ε)) * x = A * x ^ (1 - 1 / ε) := by rw [mul_assoc, hxq]
    nlinarith

/-- Acemoglu, Exercise 19.23(2), MS p. 804 (profits): a variety sold to the world at the
monopoly price `p = εr/(ε−1)` (part (1)) faces CES demand `x = τ Y p^{−ε}` (`P = 1`); its
flow profit is `(p − r)x = τ Y p^{1−ε}/ε`, the per-variety return that free entry equates with
the labour cost `w/η` of creating a variety. -/
theorem exercise_19_23_2_profit {ε r τ Y : ℝ} (hε : 1 < ε) (hr : 0 < r) :
    (ε * r / (ε - 1) - r) * (τ * Y * (ε * r / (ε - 1)) ^ (-ε)) =
      τ * Y * (ε * r / (ε - 1)) ^ (1 - ε) / ε := by
  have hp : 0 < ε * r / (ε - 1) := div_pos (by positivity) (by linarith)
  have e : (ε * r / (ε - 1)) ^ (1 - ε) = ε * r / (ε - 1) * (ε * r / (ε - 1)) ^ (-ε) := by
    rw [show (1 : ℝ) - ε = 1 + -ε by ring, Real.rpow_add hp, Real.rpow_one]
  rw [e]
  have : ε - 1 ≠ 0 := by linarith
  have : ε ≠ 0 := by linarith
  field_simp
  ring

/-- Acemoglu, Exercise 19.23(2), MS p. 804 (labour-market clearing): when creating `Ṅ` new
varieties uses `Ṅ/η` units of labour, labour clearing becomes
`(1−γ)(1−τ) p^C C/w + Ṅ/η = 1` instead of (19.43), i.e. `w = (1−γ)(1−τ) p^C C/(1 − Ṅ/η)`
(labour in final production is `1 − Ṅ/η < 1`). -/
theorem exercise_19_23_2_labour {γ τ E w Nd η : ℝ} (hw : 0 < w) (hη : 0 < η)
    (hN : Nd < η) (hclear : (1 - γ) * (1 - τ) * E / w + Nd / η = 1) :
    w = (1 - γ) * (1 - τ) * E / (1 - Nd / η) := by
  have h1 : 0 < 1 - Nd / η := by rw [sub_pos, div_lt_one hη]; exact hN
  rw [eq_div_iff h1.ne']
  have : (1 - γ) * (1 - τ) * E / w = 1 - Nd / η := by linarith
  rw [← this]
  field_simp

/-- Acemoglu, Exercise 19.23(3), MS p. 804 (the trade balance with endogenous varieties):
country `j` sells `N_j` varieties at `p_j = εr_j/(ε−1)` and the world spends `τY` on
intermediates (CES demand `τY p_j^{−ε}` per variety); if its imports `τY_j` equal its export
revenue `N_j p_j τ Y p_j^{−ε}`, then `Y_j = N_j (ε/(ε−1))^{1−ε} r_j^{1−ε} Y`: the trade balance
(19.33) with `μ_j` replaced by `N_j (ε/(ε−1))^{1−ε}`. So with constant variety counts the
income distribution is (19.39) with these weights (`equation_19_39` applied to
`ArmingtonWorld` with `μ_j = N_j(ε/(ε−1))^{1−ε}`). -/
theorem exercise_19_23_3 {ε r τ Y Yj N : ℝ} (hε : 1 < ε) (hr : 0 < r) (hτ : 0 < τ)
    (hbal : τ * Yj = N * (ε * r / (ε - 1)) * (τ * Y * (ε * r / (ε - 1)) ^ (-ε))) :
    Yj = N * (ε / (ε - 1)) ^ (1 - ε) * r ^ (1 - ε) * Y := by
  have hp : 0 < ε * r / (ε - 1) := div_pos (by positivity) (by linarith)
  have e : (ε * r / (ε - 1)) ^ (1 - ε) = ε * r / (ε - 1) * (ε * r / (ε - 1)) ^ (-ε) := by
    rw [show (1 : ℝ) - ε = 1 + -ε by ring, Real.rpow_add hp, Real.rpow_one]
  have e2 : (ε * r / (ε - 1)) ^ (1 - ε) = (ε / (ε - 1)) ^ (1 - ε) * r ^ (1 - ε) := by
    rw [show ε * r / (ε - 1) = ε / (ε - 1) * r by ring,
      Real.mul_rpow (div_pos (by linarith) (by linarith)).le hr.le]
  have : τ * Yj = τ * (N * (ε / (ε - 1)) ^ (1 - ε) * r ^ (1 - ε) * Y) := by
    rw [hbal, show N * (ε * r / (ε - 1)) * (τ * Y * (ε * r / (ε - 1)) ^ (-ε)) =
      τ * N * Y * (ε * r / (ε - 1) * (ε * r / (ε - 1)) ^ (-ε)) by ring, ← e, e2]
    ring
  exact mul_left_cancel₀ hτ.ne' this

end ArmingtonExercises

end Acemoglu.TradeAndGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The product cycle (Krugman 1979)

Acemoglu, *Introduction to Modern Economic Growth*, §19.5 (MS pp. 784–789), equations
(19.47)–(19.53), Figure 19.1, and Exercises 19.23 (1), 19.24, 19.25 (1), (3), 19.26
(MS pp. 804–805).

* (19.49): the CES first-order condition gives relative demand (`equation_19_49`).
* Static equilibrium (`ProductCycleEqm`): every equilibrium has `w^n/w^s = max{ω, 1}` with
  `ω = (N^nL^s/(N^oL^n))^{1/ε}` (19.51) and is of specialisation type iff `ω ≥ 1`
  (`productCycle_static`, `equation_19_51`); it exists (`productCycle_exists`). Figure 19.1:
  `productCycle_figure_19_1`.
* Dynamics: with the **corrected** imitation equation `Ṅ^o = ιN^n` (the book prints
  `Ṅ^n = ιN^n`), `N^n/N^o → η/ι` (`equation_19_52`); the printed equation fails
  (`productCycle_imitation_ode_printed_false`). The relative wage converges to (19.53)
  (`equation_19_53`).
* Exercise 19.23 (1), 19.25 (1): monopoly markup `ε/(ε−1)` (`productCycle_monopoly_price`, from
  Chapter 13's `exercise_13_2`); Exercise 19.25 (3): value with imitation hazard.
* Exercise 19.24: the gap falls with `ι` (`exercise_19_24_gap`) and rises with `η`
  (`productCycle_gap_mono_eta`); Northern real income and the
  exact condition under which a higher `ι` lowers it (`exercise_19_24_north_income`,
  `exercise_19_24_north_deriv`, `exercise_19_24_north_worse_off`).
* Exercise 19.26: autarky wages `N^{1/(ε−1)}`, when trade widens the gap, and both regions'
  real wages are at least their autarky levels under trade.
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology

section ProductCycle

/-- Inverting an isoelastic relation: for `x, y > 0` and `ε ≠ 0`,
`x^{−ε} = y ↔ x = (1/y)^{1/ε}`. -/
theorem productCycle_rpow_neg_eq_iff {ε x y : ℝ} (hε : ε ≠ 0) (hx : 0 < x) (hy : 0 < y) :
    x ^ (-ε) = y ↔ x = (1 / y) ^ (1 / ε) := by
  constructor
  · intro h
    have h1 : (x ^ (-ε)) ^ (-ε)⁻¹ = x := Real.rpow_rpow_inv hx.le (neg_ne_zero.mpr hε)
    rw [h] at h1
    rw [← h1, one_div, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, inv_neg, one_div]
  · intro h
    rw [h, ← Real.rpow_mul (by positivity), show 1 / ε * -ε = -1 by field_simp,
      Real.rpow_neg_one]
    field_simp

/-- Acemoglu, (19.47), MS p. 784: the CES consumption index `(∫₀^N c(z)^{(ε−1)/ε}dz)^{ε/(ε−1)}`
evaluated at an allocation that gives `c_n` to each of the `N^n` new goods and `c_o` to each of
the `N^o` old goods. -/
noncomputable def productCycle_ces (ε Nn No cn co : ℝ) : ℝ :=
  (Nn * cn ^ ((ε - 1) / ε) + No * co ^ ((ε - 1) / ε)) ^ (ε / (ε - 1))

/-- Acemoglu, (19.49), MS p. 786: **relative demand**. The partial derivatives of the CES index
(19.47) in `c_n` and `c_o` are `N^n d_n` and `N^o d_o`, where the marginal utilities per good
satisfy `d_n/d_o = (c_n/c_o)^{−1/ε}`; so the optimality condition `d_n/d_o = p^n/p^o` is
equivalent to `c_n/c_o = (p^n/p^o)^{−ε}`. -/
theorem equation_19_49 {ε Nn No cn co pn po : ℝ} (hε : 1 < ε) (hNn : 0 < Nn) (hNo : 0 < No)
    (hcn : 0 < cn) (hco : 0 < co) (hpn : 0 < pn) (hpo : 0 < po) :
    ∃ dn dO : ℝ, HasDerivAt (fun x => productCycle_ces ε Nn No x co) (Nn * dn) cn ∧
      HasDerivAt (fun x => productCycle_ces ε Nn No cn x) (No * dO) co ∧
      dn / dO = (cn / co) ^ (-(1 / ε)) ∧
      (dn / dO = pn / po ↔ cn / co = (pn / po) ^ (-ε)) := by
  have hε0 : 0 < ε := by linarith
  set q := (ε - 1) / ε with hq
  set S := Nn * cn ^ q + No * co ^ q with hS
  have hSpos : 0 < S := by positivity
  set A := ε / (ε - 1) * S ^ (ε / (ε - 1) - 1) * q with hA
  have hApos : 0 < A := by
    have : 0 < q := by rw [hq]; apply div_pos <;> linarith
    have : 0 < ε / (ε - 1) := div_pos hε0 (by linarith)
    positivity
  refine ⟨A * cn ^ (q - 1), A * co ^ (q - 1), ?_, ?_, ?_, ?_⟩
  · have h1 := ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hcn.ne')).const_mul Nn).add_const
      (No * co ^ q)
    have h2 := h1.rpow_const (p := ε / (ε - 1)) (Or.inl hSpos.ne')
    have e : (fun x => productCycle_ces ε Nn No x co) =
        fun y => (Nn * y ^ q + No * co ^ q) ^ (ε / (ε - 1)) := rfl
    rw [e]
    convert h2 using 1
    rw [hA]; ring
  · have h1 := ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hco.ne')).const_mul No).const_add
      (Nn * cn ^ q)
    have h2 := h1.rpow_const (p := ε / (ε - 1)) (Or.inl hSpos.ne')
    have e : (fun x => productCycle_ces ε Nn No cn x) =
        fun y => (Nn * cn ^ q + No * y ^ q) ^ (ε / (ε - 1)) := rfl
    rw [e]
    convert h2 using 1
    rw [hA]; ring
  · have hq1 : q - 1 = -(1 / ε) := by rw [hq]; field_simp; ring
    rw [mul_div_mul_left _ _ hApos.ne', ← Real.div_rpow hcn.le hco.le, hq1]
  · have hq1 : q - 1 = -(1 / ε) := by rw [hq]; field_simp; ring
    rw [mul_div_mul_left _ _ hApos.ne', ← Real.div_rpow hcn.le hco.le, hq1,
      productCycle_rpow_neg_eq_iff (by positivity) (by positivity) (by positivity),
      one_div_one_div, one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

/-- Acemoglu, (19.51), MS p. 786: the relative wage of a specialisation equilibrium,
`ω = (N^n L^s/(N^o L^n))^{1/ε}`. -/
noncomputable def productCycle_omega (ε Nn No Ln Ls : ℝ) : ℝ := (Nn * Ls / (No * Ln)) ^ (1 / ε)

/-- The share of Northern workers in new goods that equates consumption of new and old goods,
`φ = N^n(L^n+L^s)/(L^n N)` (solving `φL^n/N^n = (L^s+(1−φ)L^n)/N^o`), MS p. 786. -/
noncomputable def productCycle_phi (Nn No Ln Ls : ℝ) : ℝ := Nn * (Ln + Ls) / (Ln * (Nn + No))

/-- Acemoglu, §19.5.1, MS pp. 785–786: **a static equilibrium of the product-cycle model**
for given `N^n, N^o` (one worker makes one unit of any accessible good). The North puts the share
`φ ∈ (0, 1]` of its workers in new goods and the rest in old goods; the South makes old goods only.
Prices are `p^n = w^n`, `p^o = w^s` (19.48); Northern workers can make old goods, so `w^n ≥ w^s`,
and if some do (`φ < 1`) then `w^n = w^s`; consumption per good is `c^n = φL^n/N^n`,
`c^o = (L^s+(1−φ)L^n)/N^o` (19.50 at `φ = 1`), and relative demand is (19.49). -/
structure ProductCycleEqm (ε Nn No Ln Ls wn ws φ : ℝ) : Prop where
  ws_pos : 0 < ws
  wage_order : ws ≤ wn
  share_pos : 0 < φ
  share_le : φ ≤ 1
  equalize : φ < 1 → wn = ws
  demand : (φ * Ln / Nn) / ((Ls + (1 - φ) * Ln) / No) = (wn / ws) ^ (-ε)

/-- `ω < 1` iff `N^n L^s < N^o L^n` (for `ε > 0`). -/
theorem productCycle_omega_lt_one_iff {ε Nn No Ln Ls : ℝ} (hε : 0 < ε) (hNn : 0 < Nn)
    (hNo : 0 < No) (hLn : 0 < Ln) (hLs : 0 < Ls) :
    productCycle_omega ε Nn No Ln Ls < 1 ↔ Nn * Ls < No * Ln := by
  unfold productCycle_omega
  have hb : 0 < Nn * Ls / (No * Ln) := by positivity
  have he : 0 < 1 / ε := by positivity
  have hd : Nn * Ls / (No * Ln) < 1 ↔ Nn * Ls < No * Ln := div_lt_one (by positivity)
  rw [Real.rpow_lt_one_iff_of_pos hb]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · exact hd.1 h
  · intro h
    exact Or.inr ⟨hd.2 h, he⟩

/-- The equalisation condition `c^n = c^o` holds iff `φ` is `productCycle_phi`. -/
theorem productCycle_phi_spec {Nn No Ln Ls φ : ℝ} (hNn : 0 < Nn) (hNo : 0 < No) (hLn : 0 < Ln) :
    φ * Ln / Nn = (Ls + (1 - φ) * Ln) / No ↔ φ = productCycle_phi Nn No Ln Ls := by
  unfold productCycle_phi
  rw [div_eq_div_iff hNn.ne' hNo.ne', eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- The equalising share is below one iff `N^n L^s < N^o L^n`, i.e. iff `ω < 1`. -/
theorem productCycle_phi_lt_one_iff {Nn No Ln Ls : ℝ} (hNn : 0 < Nn) (hNo : 0 < No)
    (hLn : 0 < Ln) :
    productCycle_phi Nn No Ln Ls < 1 ↔ Nn * Ls < No * Ln := by
  unfold productCycle_phi
  rw [div_lt_one (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Acemoglu, §19.5.1, MS pp. 785–787: **specialisation versus equalisation**. In every static
equilibrium the relative wage is `w^n/w^s = max{ω, 1}` and the Northern share in new goods is
`φ = min{1, N^n(L^n+L^s)/(L^n N)}`; the equilibrium is a specialisation equilibrium (`φ = 1`)
iff `ω ≥ 1`. So when `ω < 1` the equilibrium is unique and of equalisation type with
`φ ∈ (0, 1)`. -/
theorem productCycle_static {ε Nn No Ln Ls wn ws φ : ℝ} (hε : 0 < ε) (hNn : 0 < Nn)
    (hNo : 0 < No) (hLn : 0 < Ln) (hLs : 0 < Ls) (hE : ProductCycleEqm ε Nn No Ln Ls wn ws φ) :
    wn / ws = max (productCycle_omega ε Nn No Ln Ls) 1 ∧
      φ = min 1 (productCycle_phi Nn No Ln Ls) ∧
      (φ = 1 ↔ 1 ≤ productCycle_omega ε Nn No Ln Ls) := by
  have hws := hE.ws_pos
  have hwn : 0 < wn := lt_of_lt_of_le hws hE.wage_order
  have hrat : 1 ≤ wn / ws := by rw [le_div_iff₀ hws]; linarith [hE.wage_order]
  have hlt := productCycle_omega_lt_one_iff hε hNn hNo hLn hLs
  have hplt := productCycle_phi_lt_one_iff (Ls := Ls) hNn hNo hLn
  rcases lt_or_eq_of_le hE.share_le with h | h
  · have hw := hE.equalize h
    have hd := hE.demand
    rw [hw, div_self hws.ne', Real.one_rpow] at hd
    have hd' : φ * Ln / Nn = (Ls + (1 - φ) * Ln) / No := by
      have hden : 0 < (Ls + (1 - φ) * Ln) / No := by
        have : 0 < 1 - φ := by linarith
        positivity
      field_simp at hd
      rw [div_eq_div_iff hNn.ne' hNo.ne']; linarith
    have hφ := (productCycle_phi_spec hNn hNo hLn).1 hd'
    have hp1 : productCycle_phi Nn No Ln Ls < 1 := hφ ▸ h
    have hom : productCycle_omega ε Nn No Ln Ls < 1 := hlt.2 (hplt.1 hp1)
    refine ⟨?_, ?_, ?_⟩
    · rw [hw, div_self hws.ne', max_eq_right hom.le]
    · rw [min_eq_right hp1.le, hφ]
    · constructor
      · intro h1; linarith
      · intro h1; linarith
  · subst h
    have hd := hE.demand
    have hratio : wn / ws = (Nn * Ls / (No * Ln)) ^ (1 / ε) := by
      have h2 := (productCycle_rpow_neg_eq_iff hε.ne' (by positivity : 0 < wn / ws)
        (by positivity : 0 < (1 * Ln / Nn) / ((Ls + (1 - 1) * Ln) / No))).1 hd.symm
      rw [h2]
      congr 1
      field_simp
      ring
    have hom : 1 ≤ productCycle_omega ε Nn No Ln Ls := by
      unfold productCycle_omega; rw [← hratio]; exact hrat
    have hp : 1 ≤ productCycle_phi Nn No Ln Ls := by
      by_contra hc; rw [not_le] at hc; linarith [hlt.2 (hplt.1 hc)]
    refine ⟨by rw [hratio, max_eq_left hom]; rfl, by rw [min_eq_left hp], ?_⟩
    simp [hom]

/-- Acemoglu, (19.51), MS p. 786: in a specialisation equilibrium `w^n/w^s = ω`, and
specialisation requires `ω ≥ 1`. -/
theorem equation_19_51 {ε Nn No Ln Ls wn ws : ℝ} (hε : 0 < ε) (hNn : 0 < Nn)
    (hNo : 0 < No) (hLn : 0 < Ln) (hLs : 0 < Ls) (hE : ProductCycleEqm ε Nn No Ln Ls wn ws 1) :
    wn / ws = productCycle_omega ε Nn No Ln Ls ∧ 1 ≤ productCycle_omega ε Nn No Ln Ls := by
  obtain ⟨h1, -, h3⟩ := productCycle_static hε hNn hNo hLn hLs hE
  have h := h3.1 rfl
  rw [h1, max_eq_left h]
  exact ⟨rfl, h⟩

/-- Acemoglu, §19.5.1, MS pp. 786–787: **existence**. With `w^s = 1`, `w^n = max{ω, 1}` and
`φ = min{1, N^n(L^n+L^s)/(L^n N)}` is an equilibrium (so, with `productCycle_static`, the
equilibrium exists and is unique). -/
theorem productCycle_exists {ε Nn No Ln Ls : ℝ} (hε : 0 < ε) (hNn : 0 < Nn)
    (hNo : 0 < No) (hLn : 0 < Ln) (hLs : 0 < Ls) :
    ProductCycleEqm ε Nn No Ln Ls (max (productCycle_omega ε Nn No Ln Ls) 1) 1
      (min 1 (productCycle_phi Nn No Ln Ls)) := by
  have hlt := productCycle_omega_lt_one_iff hε hNn hNo hLn hLs
  have hplt := productCycle_phi_lt_one_iff (Ls := Ls) hNn hNo hLn
  have hp0 : 0 < productCycle_phi Nn No Ln Ls := by unfold productCycle_phi; positivity
  rcases le_or_gt 1 (productCycle_omega ε Nn No Ln Ls) with h | h
  · have hp : 1 ≤ productCycle_phi Nn No Ln Ls := by
      by_contra hc; rw [not_le] at hc; linarith [hlt.2 (hplt.1 hc)]
    rw [max_eq_left h, min_eq_left hp]
    refine ⟨one_pos, h, one_pos, le_rfl, fun h' => absurd h' (lt_irrefl 1), ?_⟩
    rw [div_one, eq_comm, productCycle_rpow_neg_eq_iff hε.ne' (by linarith) (by positivity)]
    unfold productCycle_omega
    congr 1
    field_simp
    ring
  · have hp : productCycle_phi Nn No Ln Ls < 1 := hplt.2 (hlt.1 h)
    rw [max_eq_right h.le, min_eq_right hp.le]
    refine ⟨one_pos, le_rfl, hp0, hp.le, fun _ => rfl, ?_⟩
    rw [div_one, Real.one_rpow, (productCycle_phi_spec hNn hNo hLn).2 rfl]
    have : 0 < (Ls + (1 - productCycle_phi Nn No Ln Ls) * Ln) / No := by
      have : 0 < 1 - productCycle_phi Nn No Ln Ls := by linarith
      positivity
    exact div_self this.ne'


/-- Acemoglu, Figure 19.1, MS pp. 786–787: the specialisation relative wage
`ω = (N^n/(N^o·(L^n/L^s)))^{1/ε}` is strictly decreasing in the relative Northern labour supply
`L^n/L^s`, and the equilibrium relative wage `max{ω, 1}` is flat at `1` exactly when
`L^n/L^s ≥ N^n/N^o`. -/
theorem productCycle_figure_19_1 {ε Nn No : ℝ} (hε : 0 < ε) (hNn : 0 < Nn) (hNo : 0 < No) :
    StrictAntiOn (fun ℓ => (Nn / (No * ℓ)) ^ (1 / ε)) (Set.Ioi 0) ∧
      ∀ Ln Ls : ℝ, 0 < Ln → 0 < Ls →
        (max (productCycle_omega ε Nn No Ln Ls) 1 = 1 ↔ Nn / No ≤ Ln / Ls) ∧
        productCycle_omega ε Nn No Ln Ls = (Nn / (No * (Ln / Ls))) ^ (1 / ε) := by
  refine ⟨fun a ha b hb hab => ?_, fun Ln Ls hLn hLs => ⟨?_, ?_⟩⟩
  · simp only
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
    apply div_lt_div_of_pos_left hNn (by positivity)
    nlinarith
  · rw [max_eq_right_iff, div_le_div_iff₀ hNo hLs]
    unfold productCycle_omega
    have hb : 0 < Nn * Ls / (No * Ln) := by positivity
    have hd : Nn * Ls / (No * Ln) ≤ 1 ↔ Nn * Ls ≤ No * Ln := div_le_one (by positivity)
    rw [Real.rpow_le_one_iff_of_pos hb]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · have : 0 < 1 / ε := by positivity
        linarith
      · linarith [hd.1 h]
    · intro h
      exact Or.inr ⟨hd.2 (by linarith), by positivity⟩
  · unfold productCycle_omega
    congr 1
    field_simp

/-- `ẏ = ky` on `[0, ∞)` gives `y(t) = y(0)e^{kt}` (Chapter 8's `household_linear_ode`). -/
theorem productCycle_const_ode {k : ℝ} {y : ℝ → ℝ} (hy : ∀ t, 0 ≤ t → HasDerivAt y (k * y t) t)
    {t : ℝ} (ht : 0 ≤ t) : y t = y 0 * Real.exp (k * t) := by
  have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => k) continuous_const
    hy ht
  rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]

/-- Acemoglu, §19.5.2, MS p. 788 (with the corrected imitation equation): under `Ṅ = ηN` and
`Ṅ^o = ιN^n = ι(N − N^o)`, `N(t) = N(0)e^{ηt}` and the old-good share `x = N^o/N` solves
`ẋ = ι − (ι+η)x`, so `x(t) = ι/(ι+η) + (x(0) − ι/(ι+η))e^{−(ι+η)t}`. -/
theorem productCycle_share_path {η ι : ℝ} {N No : ℝ → ℝ} (hη : 0 < η) (hι : 0 < ι)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (η * N t) t)
    (hNo : ∀ t, 0 ≤ t → HasDerivAt No (ι * (N t - No t)) t) (hN0 : 0 < N 0) {t : ℝ}
    (ht : 0 ≤ t) :
    N t = N 0 * Real.exp (η * t) ∧
      No t / N t = ι / (ι + η) + (No 0 / N 0 - ι / (ι + η)) * Real.exp (-(ι + η) * t) := by
  have hNt : ∀ s, 0 ≤ s → N s = N 0 * Real.exp (η * s) := fun s hs => productCycle_const_ode hN hs
  have hNpos : ∀ s, 0 ≤ s → 0 < N s := fun s hs => by rw [hNt s hs]; positivity
  refine ⟨hNt t ht, ?_⟩
  set u : ℝ → ℝ := fun s => No s / N s - ι / (ι + η) with hu
  have hu' : ∀ s, 0 ≤ s → HasDerivAt u (-(ι + η) * u s) s := by
    intro s hs
    have hd := ((hNo s hs).div (hN s hs) (hNpos s hs).ne').sub_const (ι / (ι + η))
    convert hd using 1
    simp only [hu]
    have := (hNpos s hs).ne'
    field_simp
    ring
  have h := productCycle_const_ode hu' ht
  simp only [hu] at h
  linarith

/-- Acemoglu, (19.52), MS p. 788, **corrected**: with innovation `Ṅ = ηN` and imitation
`Ṅ^o = ιN^n` (the book prints `Ṅ^n = ιN^n`) and `0 < N^o(0) < N(0)`, both sets of goods stay
nonempty and `N^n/N^o → η/ι`. -/
theorem equation_19_52 {η ι : ℝ} {N No : ℝ → ℝ} (hη : 0 < η) (hι : 0 < ι)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (η * N t) t)
    (hNo : ∀ t, 0 ≤ t → HasDerivAt No (ι * (N t - No t)) t) (hNo0 : 0 < No 0)
    (hlt0 : No 0 < N 0) :
    (∀ t, 0 ≤ t → 0 < No t ∧ No t < N t) ∧
      Tendsto (fun t => (N t - No t) / No t) atTop (𝓝 (η / ι)) := by
  have hN0 : 0 < N 0 := hNo0.trans hlt0
  set xs := ι / (ι + η) with hxs
  set x0 := No 0 / N 0 with hx0
  have hxs0 : 0 < xs := by positivity
  have hxs1 : xs < 1 := by rw [hxs, div_lt_one (by positivity)]; linarith
  have hx00 : 0 < x0 := by positivity
  have hx01 : x0 < 1 := by rw [hx0, div_lt_one hN0]; exact hlt0
  have hpath := fun t (ht : 0 ≤ t) => productCycle_share_path hη hι hN hNo hN0 ht
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨hNt, hx⟩ := hpath t ht
    have hNp : 0 < N t := by rw [hNt]; positivity
    have he0 : 0 < Real.exp (-(ι + η) * t) := Real.exp_pos _
    have he1 : Real.exp (-(ι + η) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hxt0 : 0 < No t / N t := by rw [hx]; nlinarith
    have hxt1 : No t / N t < 1 := by rw [hx]; nlinarith
    exact ⟨(div_pos_iff_of_pos_right hNp).1 hxt0, (div_lt_one hNp).1 hxt1⟩
  · have hex : Tendsto (fun t => Real.exp (-(ι + η) * t)) atTop (𝓝 0) := by
      have : Tendsto (fun t => -(ι + η) * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      exact Real.tendsto_exp_atBot.comp this
    have hx : Tendsto (fun t => xs + (x0 - xs) * Real.exp (-(ι + η) * t)) atTop (𝓝 xs) := by
      simpa using (hex.const_mul (x0 - xs)).const_add xs
    have hlim : Tendsto (fun t => (1 - (xs + (x0 - xs) * Real.exp (-(ι + η) * t))) /
        (xs + (x0 - xs) * Real.exp (-(ι + η) * t))) atTop (𝓝 ((1 - xs) / xs)) :=
      (tendsto_const_nhds.sub hx).div hx hxs0.ne'
    have hval : (1 - xs) / xs = η / ι := by
      rw [hxs]; field_simp; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨hNt, hxt⟩ := hpath t ht
    have hNp : 0 < N t := by rw [hNt]; positivity
    rw [← hxt]
    field_simp

/-- Acemoglu, MS p. 788, **the imitation equation as printed is wrong**: with `Ṅ = ηN` and the
printed `Ṅ^n = ιN^n`, `N^n/N^o` need not converge to `η/ι`. Counterexample `η = ι = 1`,
`N = e^t`, `N^n = e^t/4`: the ratio is `1/3` for ever. -/
theorem productCycle_imitation_ode_printed_false :
    ¬ ∀ η ι : ℝ, 0 < η → 0 < ι → ∀ N Nn : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt N (η * N t) t) → (∀ t, 0 ≤ t → HasDerivAt Nn (ι * Nn t) t) →
      0 < Nn 0 → Nn 0 < N 0 →
      Tendsto (fun t => Nn t / (N t - Nn t)) atTop (𝓝 (η / ι)) := by
  intro h
  have hd : ∀ c : ℝ, ∀ t, 0 ≤ t → HasDerivAt (fun s => c * Real.exp s) (1 * (c * Real.exp t)) t :=
    fun c t _ => by simpa using (Real.hasDerivAt_exp t).const_mul c
  have h1 := h 1 1 one_pos one_pos (fun s => Real.exp s) (fun s => 1 / 4 * Real.exp s)
    (fun t ht => by simpa using hd 1 t ht) (hd (1 / 4)) (by simp) (by simp; norm_num)
  have e : (fun t => 1 / 4 * Real.exp t / (Real.exp t - 1 / 4 * Real.exp t)) = fun _ => 1 / 3 := by
    funext t
    have := Real.exp_pos t
    field_simp
    ring
  rw [e] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

/-- Acemoglu, (19.53), MS p. 788: along the corrected product cycle (`equation_19_52`) with
the static equilibrium at each date, the relative wage converges to
`max{(ηL^s/(ιL^n))^{1/ε}, 1}`. -/
theorem equation_19_53 {ε η ι Ln Ls : ℝ} {N No wn ws φ : ℝ → ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hι : 0 < ι) (hLn : 0 < Ln) (hLs : 0 < Ls)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (η * N t) t)
    (hNo : ∀ t, 0 ≤ t → HasDerivAt No (ι * (N t - No t)) t) (hNo0 : 0 < No 0)
    (hlt0 : No 0 < N 0)
    (hE : ∀ t, 0 ≤ t → ProductCycleEqm ε (N t - No t) (No t) Ln Ls (wn t) (ws t) (φ t)) :
    Tendsto (fun t => wn t / ws t) atTop
      (𝓝 (max ((η * Ls / (ι * Ln)) ^ (1 / ε)) 1)) := by
  obtain ⟨hpos, hlim⟩ := equation_19_52 hη hι hN hNo hNo0 hlt0
  have hω : Tendsto (fun t => ((N t - No t) / No t * (Ls / Ln)) ^ (1 / ε)) atTop
      (𝓝 ((η / ι * (Ls / Ln)) ^ (1 / ε))) :=
    (hlim.mul_const (Ls / Ln)).rpow_const (Or.inr (by positivity))
  have hm := hω.max (tendsto_const_nhds (x := (1 : ℝ)))
  rw [show η / ι * (Ls / Ln) = η * Ls / (ι * Ln) by field_simp] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨h0, h1⟩ := hpos t ht
  rw [(productCycle_static hε (by linarith) h0 hLn hLs (hE t ht)).1]
  unfold productCycle_omega
  congr 2
  field_simp

/-- Monopoly pricing against isoelastic demand `p^{−ε}D` (`ε > 1`) with constant marginal cost
`c`: the price `εc/(ε−1)` maximises `(p − c)p^{−ε}D` over `p > 0`. From Chapter 13's
`exercise_13_2` at `β = 1/ε`. -/
theorem productCycle_monopoly_price {ε c D p : ℝ} (hε : 1 < ε) (hc : 0 < c) (hD : 0 < D)
    (hp : 0 < p) :
    (p - c) * (p ^ (-ε) * D) ≤ (ε * c / (ε - 1) - c) * ((ε * c / (ε - 1)) ^ (-ε) * D) := by
  have hε0 : 0 < ε := by linarith
  have h := Acemoglu.ExpandingVariety.exercise_13_2 (β := 1 / ε) (by positivity)
    (by rw [div_lt_one hε0]; exact hε) hD hc hp
  have e : c / (1 - 1 / ε) = ε * c / (ε - 1) := by
    have : ε - 1 ≠ 0 := by linarith
    field_simp
  rw [one_div_one_div, e] at h
  exact h

/-- Acemoglu, Exercise 19.23 (1), MS p. 804: a firm in country `j` that sells a new variety to
the whole world, with marginal cost the rental rate `r_j` and CES demand of elasticity `ε`,
charges `p_j = εr_j/(ε−1)`. -/
theorem exercise_19_23_1 {ε r D p : ℝ} (hε : 1 < ε) (hr : 0 < r) (hD : 0 < D) (hp : 0 < p) :
    (p - r) * (p ^ (-ε) * D) ≤ (ε * r / (ε - 1) - r) * ((ε * r / (ε - 1)) ^ (-ε) * D) :=
  productCycle_monopoly_price hε hr hD hp

/-- Acemoglu, Exercise 19.24, MS p. 804 (first part): the long-run relative income
`max{(ηL^s/(ιL^n))^{1/ε}, 1}` of (19.53) is weakly decreasing in the imitation rate `ι`. -/
theorem exercise_19_24_gap {ε η Ln Ls : ℝ} (hε : 0 < ε) (hη : 0 < η) (hLn : 0 < Ln)
    (hLs : 0 < Ls) :
    AntitoneOn (fun ι => max ((η * Ls / (ι * Ln)) ^ (1 / ε)) 1) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  simp only
  apply max_le_max _ le_rfl
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

/-- Acemoglu, §19.5.2, MS pp. 788–789: the long-run relative income (19.53) is weakly increasing
in the innovation rate `η`: faster Northern innovation makes the South relatively poorer. -/
theorem productCycle_gap_mono_eta {ε ι Ln Ls : ℝ} (hε : 0 < ε) (hι : 0 < ι) (hLn : 0 < Ln)
    (hLs : 0 < Ls) :
    MonotoneOn (fun η => max ((η * Ls / (ι * Ln)) ^ (1 / ε)) 1) (Set.Ioi 0) := by
  intro a ha b _ hab
  have ha' : (0 : ℝ) < a := ha
  simp only
  apply max_le_max _ le_rfl
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-- The CES price index `P = (N^n (p^n)^{1−ε} + N^o (p^o)^{1−ε})^{1/(1−ε)}` dual to (19.47). -/
noncomputable def productCycle_priceIndex (ε Nn No pn po : ℝ) : ℝ :=
  (Nn * pn ^ (1 - ε) + No * po ^ (1 - ε)) ^ (1 / (1 - ε))

/-- With `p^n = ωw^s` and `p^o = w^s`, `P = w^s (N^n ω^{1−ε} + N^o)^{1/(1−ε)}`. -/
theorem productCycle_priceIndex_eq {ε Nn No ws ω : ℝ} (hε : 1 < ε) (hNn : 0 < Nn) (hNo : 0 < No)
    (hws : 0 < ws) (hω : 0 < ω) :
    productCycle_priceIndex ε Nn No (ω * ws) ws =
      ws * (Nn * ω ^ (1 - ε) + No) ^ (1 / (1 - ε)) := by
  unfold productCycle_priceIndex
  have h1 : (1 - ε) ≠ 0 := by linarith
  rw [Real.mul_rpow hω.le hws.le,
    show Nn * (ω ^ (1 - ε) * ws ^ (1 - ε)) + No * ws ^ (1 - ε) =
      ws ^ (1 - ε) * (Nn * ω ^ (1 - ε) + No) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hws.le,
    mul_one_div_cancel h1, Real.rpow_one]

/-- Real wages under trade: with `w^n = ωw^s`, `w^n/P = (N^n + N^o ω^{ε−1})^{1/(ε−1)}` and
`w^s/P = (N^n ω^{1−ε} + N^o)^{1/(ε−1)}` (`ε > 1`). -/
theorem productCycle_real_wages {ε Nn No ws ω : ℝ} (hε : 1 < ε) (hNn : 0 < Nn) (hNo : 0 < No)
    (hws : 0 < ws) (hω : 0 < ω) :
    ω * ws / productCycle_priceIndex ε Nn No (ω * ws) ws =
        (Nn + No * ω ^ (ε - 1)) ^ (1 / (ε - 1)) ∧
      ws / productCycle_priceIndex ε Nn No (ω * ws) ws =
        (Nn * ω ^ (1 - ε) + No) ^ (1 / (ε - 1)) := by
  rw [productCycle_priceIndex_eq hε hNn hNo hws hω]
  have hS : 0 < Nn * ω ^ (1 - ε) + No := by positivity
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hinv : 1 / (Nn * ω ^ (1 - ε) + No) ^ (1 / (1 - ε)) =
      (Nn * ω ^ (1 - ε) + No) ^ (1 / (ε - 1)) := by
    rw [one_div ((Nn * ω ^ (1 - ε) + No) ^ (1 / (1 - ε))), ← Real.rpow_neg hS.le]
    congr 1
    rw [show (1 : ℝ) - ε = -(ε - 1) by ring, div_neg, neg_neg]
  have hws' : ws / (ws * (Nn * ω ^ (1 - ε) + No) ^ (1 / (1 - ε))) =
      (Nn * ω ^ (1 - ε) + No) ^ (1 / (ε - 1)) := by
    rw [← hinv]; field_simp
  refine ⟨?_, hws'⟩
  rw [mul_div_assoc, hws']
  have hω' : ω = (ω ^ (ε - 1)) ^ (1 / (ε - 1)) := by
    rw [← Real.rpow_mul hω.le, mul_one_div_cancel hε1, Real.rpow_one]
  rw [show ω * (Nn * ω ^ (1 - ε) + No) ^ (1 / (ε - 1)) =
      (ω ^ (ε - 1)) ^ (1 / (ε - 1)) * (Nn * ω ^ (1 - ε) + No) ^ (1 / (ε - 1)) by rw [← hω'],
    ← Real.mul_rpow (by positivity) hS.le]
  congr 1
  rw [mul_add, ← mul_assoc, mul_comm (ω ^ (ε - 1)) Nn, mul_assoc, ← Real.rpow_add hω,
    show ε - 1 + (1 - ε) = 0 by ring, Real.rpow_zero]
  ring

/-- Acemoglu, Exercise 19.24, MS p. 804 (Northern real income): at the steady-state shares
`N^n = Nη/(η+ι)`, `N^o = Nι/(η+ι)` the term `N^n + N^o ω^{ε−1}` of the Northern real wage is
`N(η + Kι^{1/ε})/(η+ι)` with `K = (ηL^s/L^n)^{(ε−1)/ε}` in the specialisation regime, and `N`
(independent of `ι`) in the equalisation regime `ω = 1`. -/
theorem exercise_19_24_north_income {ε η ι N Ln Ls : ℝ} (hε : 1 < ε) (hη : 0 < η) (hι : 0 < ι)
    (hLn : 0 < Ln) (hLs : 0 < Ls) :
    N * η / (η + ι) + N * ι / (η + ι) * ((η * Ls / (ι * Ln)) ^ (1 / ε)) ^ (ε - 1) =
      N * ((η + (η * Ls / Ln) ^ ((ε - 1) / ε) * ι ^ (1 / ε)) / (η + ι)) ∧
    N * η / (η + ι) + N * ι / (η + ι) * (1 : ℝ) ^ (ε - 1) = N := by
  have hε0 : 0 < ε := by linarith
  have hc : 0 < η * Ls / Ln := by positivity
  constructor
  · have hkey : ι * ((η * Ls / (ι * Ln)) ^ (1 / ε)) ^ (ε - 1) =
        (η * Ls / Ln) ^ ((ε - 1) / ε) * ι ^ (1 / ε) := by
      rw [← Real.rpow_mul (by positivity), show η * Ls / (ι * Ln) = (η * Ls / Ln) / ι by
        field_simp, Real.div_rpow hc.le hι.le, show 1 / ε * (ε - 1) = (ε - 1) / ε by ring]
      have : ι ^ (1 / ε) = ι / ι ^ ((ε - 1) / ε) := by
        rw [eq_div_iff (by positivity), ← Real.rpow_add hι,
          show 1 / ε + (ε - 1) / ε = 1 by field_simp; ring, Real.rpow_one]
      rw [this]
      field_simp
    have : N * ι / (η + ι) * ((η * Ls / (ι * Ln)) ^ (1 / ε)) ^ (ε - 1) =
        N / (η + ι) * (ι * ((η * Ls / (ι * Ln)) ^ (1 / ε)) ^ (ε - 1)) := by ring
    rw [this, hkey]
    field_simp
  · rw [Real.one_rpow]
    field_simp

/-- Acemoglu, Exercise 19.24, MS p. 804: **when stronger imitation hurts the North**. The
derivative of `f(ι) = (η + Kι^{1/ε})/(η+ι)` (Northern real income relative to `N^{1/(ε−1)}`,
raised to `ε−1`) is negative iff `Kι^{1/ε}(η + (1−ε)ι) < εηι`. -/
theorem exercise_19_24_north_deriv {ε η ι K : ℝ} (hε : 1 < ε) (hη : 0 < η) (hι : 0 < ι) :
    HasDerivAt (fun x => (η + K * x ^ (1 / ε)) / (η + x))
      ((K * (1 / ε * ι ^ (1 / ε - 1)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) / (η + ι) ^ 2) ι ∧
    ((K * (1 / ε * ι ^ (1 / ε - 1)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) / (η + ι) ^ 2 < 0 ↔
      K * ι ^ (1 / ε) * (η + (1 - ε) * ι) < ε * η * ι) := by
  have hε0 : 0 < ε := by linarith
  constructor
  · have h1 : HasDerivAt (fun x => x ^ (1 / ε)) (1 / ε * ι ^ (1 / ε - 1)) ι :=
      Real.hasDerivAt_rpow_const (Or.inl hι.ne')
    have h2 := ((h1.const_mul K).const_add η).div ((hasDerivAt_id ι).const_add η)
      (by simp; linarith)
    exact h2
  · rw [div_neg_iff, Real.rpow_sub_one hι.ne']
    have hsq : 0 < (η + ι) ^ 2 := by positivity
    simp only [hsq, not_lt_of_gt hsq, and_true, and_false, false_or]
    have hp : 0 < ι ^ (1 / ε) := by positivity
    constructor <;> intro h
    · have h' : (K * (1 / ε * (ι ^ (1 / ε) / ι)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) *
          (ε * ι) < 0 := mul_neg_of_neg_of_pos h (by positivity)
      have e : (K * (1 / ε * (ι ^ (1 / ε) / ι)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) *
          (ε * ι) = K * ι ^ (1 / ε) * (η + (1 - ε) * ι) - ε * η * ι := by
        field_simp; ring
      linarith
    · have e : (K * (1 / ε * (ι ^ (1 / ε) / ι)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) =
          (K * ι ^ (1 / ε) * (η + (1 - ε) * ι) - ε * η * ι) / (ε * ι) := by
        field_simp; ring
      rw [e]
      have hn : K * ι ^ (1 / ε) * (η + (1 - ε) * ι) - ε * η * ι < 0 := by linarith
      exact div_neg_of_neg_of_pos hn (by positivity)

/-- Acemoglu, Exercise 19.24, MS p. 804: a sufficient condition: if `(ε−1)ι ≥ η`, a rise in `ι`
lowers Northern real income in the specialisation regime. -/
theorem exercise_19_24_north_worse_off {ε η ι K : ℝ} (hε : 1 < ε) (hη : 0 < η) (hι : 0 < ι)
    (hK : 0 < K) (hbig : η ≤ (ε - 1) * ι) :
    (K * (1 / ε * ι ^ (1 / ε - 1)) * (η + ι) - (η + K * ι ^ (1 / ε)) * 1) / (η + ι) ^ 2 < 0 := by
  rw [(exercise_19_24_north_deriv hε hη hι (K := K)).2]
  have h1 : η + (1 - ε) * ι ≤ 0 := by linarith
  have h2 : K * ι ^ (1 / ε) * (η + (1 - ε) * ι) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
  have hε0 : 0 < ε := by linarith
  have h3 : 0 < ε * η * ι := by positivity
  linarith

/-- Acemoglu, Exercise 19.25 (1), MS p. 805: an uncopied new good, made with Northern labour at
wage `w^n`, is priced at `ε w^n/(ε−1)`. -/
theorem exercise_19_25_1 {ε wn D p : ℝ} (hε : 1 < ε) (hw : 0 < wn) (hD : 0 < D) (hp : 0 < p) :
    (p - wn) * (p ^ (-ε) * D) ≤
      (ε / (ε - 1) * wn - wn) * ((ε / (ε - 1) * wn) ^ (-ε) * D) := by
  have h := productCycle_monopoly_price hε hw hD hp
  rwa [mul_div_right_comm] at h

/-- Acemoglu, Exercise 19.25 (3), MS p. 805: the value of a new product facing imitation at rate
`ι` solves `(r+ι)V − V̇ = π`; with constant `r` and profit `π` and no bubble, `V = π/(r+ι)`
(AKMM `quality_value`). The imitation hazard `ι` is what distinguishes it from §13.4. -/
theorem exercise_19_25_3 {r ι π : ℝ} {V : ℝ → ℝ} (hr : 0 < r + ι)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V ((r + ι) * V t - π) t)
    (hnb : Tendsto (fun T => Real.exp (-(r + ι) * T) * V T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → V t = π / (r + ι) :=
  AKMM.Growth.quality_value hr hV hnb

/-- Acemoglu, Exercise 19.26 (1), MS p. 805: **autarky wages**. In autarky with `N` goods each
priced at the wage `w`, the price-index normalisation `(N w^{1−ε})^{1/(1−ε)} = 1` holds iff
`w = N^{1/(ε−1)}` (North: `N`; South: `N^o`). -/
theorem exercise_19_26_1 {ε N w : ℝ} (hε : 1 < ε) (hN : 0 < N) (hw : 0 < w) :
    (N * w ^ (1 - ε)) ^ (1 / (1 - ε)) = 1 ↔ w = N ^ (1 / (ε - 1)) := by
  have h1 : (1 - ε) ≠ 0 := by linarith
  rw [Real.mul_rpow hN.le (by positivity), ← Real.rpow_mul hw.le, mul_one_div_cancel h1,
    Real.rpow_one]
  have hNp : 0 < N ^ (1 / (1 - ε)) := by positivity
  rw [show N ^ (1 / (ε - 1)) = 1 / N ^ (1 / (1 - ε)) by
    rw [one_div (N ^ (1 / (1 - ε))), ← Real.rpow_neg hN.le]
    congr 1
    rw [show (1 : ℝ) - ε = -(ε - 1) by ring, div_neg, neg_neg]]
  rw [eq_div_iff hNp.ne']
  constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 19.26 (2), MS p. 805: the autarky relative wage is
`(N/N^o)^{1/(ε−1)} > 1`, and trade gives a larger gap than autarky iff the specialisation ratio
`ω` exceeds it. -/
theorem exercise_19_26_2 {ε Nn No ω : ℝ} (hε : 1 < ε) (hNn : 0 < Nn) (hNo : 0 < No) :
    (Nn + No) ^ (1 / (ε - 1)) / No ^ (1 / (ε - 1)) = ((Nn + No) / No) ^ (1 / (ε - 1)) ∧
      1 < ((Nn + No) / No) ^ (1 / (ε - 1)) ∧
      (((Nn + No) / No) ^ (1 / (ε - 1)) < max ω 1 ↔ ((Nn + No) / No) ^ (1 / (ε - 1)) < ω) := by
  have hq : 0 < 1 / (ε - 1) := by apply div_pos one_pos; linarith
  have h1 : 1 < ((Nn + No) / No) ^ (1 / (ε - 1)) :=
    Real.one_lt_rpow (by rw [one_lt_div hNo]; linarith) hq
  refine ⟨(Real.div_rpow (by positivity) hNo.le _).symm, h1, ?_⟩
  rw [lt_max_iff]
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · exact Or.inl

/-- Acemoglu, Exercise 19.26 (3), MS p. 805: **trade does not hurt either region**. At any trade
equilibrium the Southern real wage exceeds its autarky level `(N^o)^{1/(ε−1)}` and the Northern
real wage is at least its autarky level `N^{1/(ε−1)}`, even when trade widens the relative gap. -/
theorem exercise_19_26_3 {ε Nn No Ln Ls wn ws φ : ℝ} (hε : 1 < ε) (hNn : 0 < Nn)
    (hNo : 0 < No) (hE : ProductCycleEqm ε Nn No Ln Ls wn ws φ) :
    No ^ (1 / (ε - 1)) < ws / productCycle_priceIndex ε Nn No wn ws ∧
      (Nn + No) ^ (1 / (ε - 1)) ≤ wn / productCycle_priceIndex ε Nn No wn ws := by
  have hws := hE.ws_pos
  have hω1 : 1 ≤ wn / ws := by rw [le_div_iff₀ hws]; linarith [hE.wage_order]
  have hω : 0 < wn / ws := by linarith
  have hwn : wn = wn / ws * ws := by field_simp
  obtain ⟨hN, hS⟩ := productCycle_real_wages hε hNn hNo hws hω
  rw [← hwn] at hN hS
  have hq : 0 < 1 / (ε - 1) := by apply div_pos one_pos; linarith
  refine ⟨?_, ?_⟩
  · rw [hS]
    apply Real.rpow_lt_rpow hNo.le _ hq
    have : 0 < Nn * (wn / ws) ^ (1 - ε) := by positivity
    linarith
  · rw [hN]
    apply Real.rpow_le_rpow (by positivity) _ hq.le
    have : 1 ≤ (wn / ws) ^ (ε - 1) := Real.one_le_rpow hω1 (by linarith)
    nlinarith

end ProductCycle

end Acemoglu.TradeAndGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Trade and endogenous technological change

Acemoglu, *Introduction to Modern Economic Growth*, §19.6 (MS pp. 789–792), (19.54)–(19.55),
Propositions 19.13–19.14 and Exercises 19.27–19.30 (MS pp. 805–806). The model is Chapter 13's
lab-equipment model (`AcemogluExpandingVariety`), used, not copied.

* (19.54) is (13.21) for `L = 1` and `L = 2` (`tradeInnovation_condition`), and is equivalent to
  positive autarky growth plus the world TVC (`tradeInnovation_condition_iff`,
  `proposition_19_14_tvc`).
* Trade doubles each machine producer's market (`tradeInnovation_world_demand`,
  `tradeInnovation_world_output`), so the integrated world is the lab-equipment economy with
  `L = 2`.
* Proposition 19.13 (`proposition_19_13`, from `proposition_13_2` at `L = 1`): `g^A = (ηβ−ρ)/θ`.
* Proposition 19.14 (`proposition_19_14`, at `L = 2`): `g^T = (2ηβ−ρ)/θ > g^A`.
* Exercise 19.29: with world spillovers trade has no growth effect (`exercise_19_29_1`,
  `exercise_19_29_1_growth`); with national spillovers before trade it raises growth
  (`exercise_19_29_2`).
* Exercise 19.30: semi-endogenous growth `n/φ` in both regimes (`exercise_19_30_growth`) and a
  doubling of `N^φ` on the balanced path (`exercise_19_30_level`).
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology
open Acemoglu.ExpandingVariety

section TradeInnovation

/-- Acemoglu, (19.54), MS p. 790: condition (19.54), `ηβ > ρ` and `2(1−θ)ηβ < ρ`, gives
Chapter 13's condition (13.21) both for one economy (`L = 1`) and for the integrated world
(`L = 2`): `ρ < ηβL` and `(1−θ)ηβL < ρ`. (No sign of `θ` is needed for the `L = 1` TVC.) -/
theorem tradeInnovation_condition {β η ρ θ : ℝ} (hβ : 0 < β) (hη : 0 < η) (hρ : 0 < ρ)
    (h : η * β > ρ ∧ 2 * (1 - θ) * η * β < ρ) :
    ρ < η * β * 1 ∧ (1 - θ) * (η * β * 1) < ρ ∧ ρ < η * β * 2 ∧ (1 - θ) * (η * β * 2) < ρ := by
  obtain ⟨h1, h2⟩ := h
  have hb : 0 < η * β := by positivity
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  rcases le_or_gt θ 1 with hθ1 | hθ1
  · nlinarith
  · nlinarith

/-- Acemoglu, (19.54), MS p. 790: (19.54) is exactly "positive autarky growth" `ρ < ηβ·1` and
"world TVC" `(1−θ)ηβ·2 < ρ`. -/
theorem tradeInnovation_condition_iff {β η ρ θ : ℝ} :
    (η * β > ρ ∧ 2 * (1 - θ) * η * β < ρ) ↔
      (ρ < η * β * 1 ∧ (1 - θ) * (η * β * 2) < ρ) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Acemoglu, §19.6, MS p. 791: **trade doubles the market of every machine producer**. Under
free trade a monopolist sells to the final-good sectors of both countries, with demands
`p^{−1/β}L₁` and `p^{−1/β}L₂` (13.6); total demand is `p^{−1/β}(L₁+L₂)`, and the monopoly price
`ψ/(1−β)` (Chapter 13's `exercise_13_2` at `L = L₁+L₂`) maximises total profit. -/
theorem tradeInnovation_world_demand {β L1 L2 ψ p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hL1 : 0 < L1) (hL2 : 0 < L2) (hψ : 0 < ψ) (hp : 0 < p) :
    p ^ (-(1 / β)) * L1 + p ^ (-(1 / β)) * L2 = p ^ (-(1 / β)) * (L1 + L2) ∧
    (p - ψ) * (p ^ (-(1 / β)) * L1 + p ^ (-(1 / β)) * L2) ≤
      (ψ / (1 - β) - ψ) * ((ψ / (1 - β)) ^ (-(1 / β)) * (L1 + L2)) := by
  have e : p ^ (-(1 / β)) * L1 + p ^ (-(1 / β)) * L2 = p ^ (-(1 / β)) * (L1 + L2) := by ring
  refine ⟨e, ?_⟩
  rw [e]
  exact exercise_13_2 hβ0 hβ1 (by positivity) hψ hp

/-- Acemoglu, §19.6, MS p. 791: with the same varieties in both countries' production after
trade, world output is `N(L₁+L₂)/(1−β)` (13.12) and the profit flow per variety at `p = 1` is
`β(L₁+L₂)` (13.11): the integrated world is the lab-equipment economy with `L = L₁+L₂ = 2`. -/
theorem tradeInnovation_world_output {β N L1 L2 : ℝ} :
    N * L1 / (1 - β) + N * L2 / (1 - β) = N * (L1 + L2) / (1 - β) ∧
      (1 - (1 - β)) * ((1 : ℝ) ^ (-(1 / β)) * (L1 + L2)) = β * (L1 + L2) := by
  constructor
  · ring
  · simp

/-- Acemoglu, Proposition 19.13 and Exercise 19.27, MS pp. 790–791, 805: **autarky**. Under
(19.54), each country (labour `1`) from any `N(0) > 0` has a unique equilibrium (Chapter 13's
`proposition_13_2` at `L = 1`), with `r ≡ ηβ`, and technology and consumption grow from `t = 0`
at `g^A = (ηβ − ρ)/θ > 0` (19.55). -/
theorem proposition_19_13 {β η ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0) (h : η * β > ρ ∧ 2 * (1 - θ) * η * β < ρ) :
    labEquip_gstar β η 1 ρ θ = (η * β - ρ) / θ ∧ 0 < labEquip_gstar β η 1 ρ θ ∧
    (∃ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η 1 ρ θ N0 N C Z r V) ∧
    ∀ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η 1 ρ θ N0 N C Z r V →
      ∀ t, 0 ≤ t → r t = η * β ∧
        N t = N0 * Real.exp (labEquip_gstar β η 1 ρ θ * t) ∧
        C t = C 0 * Real.exp (labEquip_gstar β η 1 ρ θ * t) := by
  obtain ⟨c1, c2, -, -⟩ := tradeInnovation_condition hβ0 hη hρ h
  obtain ⟨hex, huniq⟩ := proposition_13_2 hβ0 hβ1 hη one_pos hρ hθ hN0 c1 c2
  refine ⟨by unfold labEquip_gstar; ring_nf, (equation_13_21 hθ c1 c2).1, hex, ?_⟩
  intro N C Z r V hE t ht
  obtain ⟨-, hp⟩ := huniq N C Z r V hE
  obtain ⟨h1, -, h3, h4, -⟩ := hp t ht
  exact ⟨by rw [h1]; ring, h3, h4⟩

/-- Acemoglu, Proposition 19.14 and Exercise 19.28, MS p. 791, 805: **trade opening**. Under
(19.54), the integrated world (`L = 2`, see `tradeInnovation_world_output`) from any
`N(0) > 0` has a unique equilibrium, with `r ≡ 2ηβ`, growing at `g^T = (2ηβ − ρ)/θ > g^A`;
each country's consumption, obeying the Euler equation at the world interest rate, grows at
`g^T` too. -/
theorem proposition_19_14 {β η ρ θ N0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hN0 : 0 < N0) (h : η * β > ρ ∧ 2 * (1 - θ) * η * β < ρ) :
    labEquip_gstar β η 2 ρ θ = (2 * η * β - ρ) / θ ∧
    labEquip_gstar β η 1 ρ θ < labEquip_gstar β η 2 ρ θ ∧
    (∃ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η 2 ρ θ N0 N C Z r V) ∧
    (∀ N C Z r V : ℝ → ℝ, labEquipmentEquilibrium β η 2 ρ θ N0 N C Z r V →
      ∀ t, 0 ≤ t → r t = 2 * η * β ∧
        N t = N0 * Real.exp (labEquip_gstar β η 2 ρ θ * t) ∧
        C t = C 0 * Real.exp (labEquip_gstar β η 2 ρ θ * t)) ∧
    ∀ Cj : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt Cj (Cj t * ((2 * η * β - ρ) / θ)) t) →
      ∀ t, 0 ≤ t → Cj t = Cj 0 * Real.exp (labEquip_gstar β η 2 ρ θ * t) := by
  obtain ⟨-, -, c1, c2⟩ := tradeInnovation_condition hβ0 hη hρ h
  obtain ⟨hex, huniq⟩ := proposition_13_2 hβ0 hβ1 hη two_pos hρ hθ hN0 c1 c2
  have hg : labEquip_gstar β η 2 ρ θ = (2 * η * β - ρ) / θ := by unfold labEquip_gstar; ring_nf
  refine ⟨hg, ?_, hex, ?_, ?_⟩
  · unfold labEquip_gstar
    apply div_lt_div_of_pos_right _ hθ
    nlinarith [mul_pos hη hβ0]
  · intro N C Z r V hE t ht
    obtain ⟨-, hp⟩ := huniq N C Z r V hE
    obtain ⟨h1, -, h3, h4, -⟩ := hp t ht
    exact ⟨by rw [h1]; ring, h3, h4⟩
  · intro Cj hCj t ht
    have := equation_13_19 (ρ := ρ) (θ := θ) (rs := 2 * η * β) hCj ht
    rw [this, hg]

/-- Acemoglu, (19.54), MS p. 790: (19.54) holds iff autarky growth is positive and the
transversality condition holds on the world balanced path `N(0)e^{g^T t}` with `V = 1/η`,
`r = 2ηβ` (Chapter 13's `exercise_13_7` at `L = 2`). -/
theorem proposition_19_14_tvc {β η ρ θ N0 : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hN0 : 0 < N0) :
    ((η * β > ρ ∧ 2 * (1 - θ) * η * β < ρ) ↔
      (0 < labEquip_gstar β η 1 ρ θ ∧
        Tendsto (fun t => Real.exp (-(η * β * 2) * t) *
          (N0 * Real.exp (labEquip_gstar β η 2 ρ θ * t) * (1 / η))) atTop (𝓝 0))) := by
  rw [exercise_13_7 hθ hη hN0]
  have : 0 < labEquip_gstar β η 1 ρ θ ↔ ρ < η * β := by
    unfold labEquip_gstar
    rw [div_pos_iff_of_pos_right hθ]
    constructor <;> intro h <;> linarith
  rw [this]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The balanced growth path of the §13.2 knowledge-spillover model with labour `L` and
final-good employment `L_E` (`r = (1−β)ηL_E`, Euler `g = (r−ρ)/θ`, `g = η(L−L_E)`) has
`g = spilloverG β η θ ρ L`. -/
theorem tradeInnovation_spillover_bgp {β η θ ρ L LE r g : ℝ} (hβ1 : β < 1) (hη : 0 < η)
    (hθ : 0 < θ) (hr : r = (1 - β) * η * LE) (hg : g = (r - ρ) / θ) (hgL : g = η * (L - LE)) :
    g = spilloverG β η θ ρ L := by
  rw [(spillover_g_star hβ1 hη hθ).1, eq_div_iff (by linarith)]
  have hLE : LE = L - g / η := by field_simp; linarith
  rw [hLE] at hr
  rw [hr] at hg
  field_simp at hg
  nlinarith

/-- Free entry in the §13.2 model: with `V = βX/r` (profit `βX`, no growth in `V`), the
condition `ηNV = βM/(1−β)` (research output `ηN` per worker, wage `βM/(1−β)` from `M` varieties
used in production) holds iff `r = (1−β)ηXN/M`. -/
theorem tradeInnovation_entry_iff {β η N M X r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hM : 0 < M)
    (hr : 0 < r) :
    η * N * (β * X / r) = β * M / (1 - β) ↔ r = (1 - β) * η * X * N / M := by
  have h1β : 0 < 1 - β := by linarith
  rw [show η * N * (β * X / r) = (η * N * β * X) / r by ring, div_eq_div_iff hr.ne' h1β.ne',
    eq_div_iff hM.ne']
  have : η * N * β * X * (1 - β) = β * M * r ↔ β * (r * M) = β * ((1 - β) * η * X * N) := by
    constructor <;> intro h <;> linarith
  rw [this, mul_right_inj' hβ0.ne']

/-- Acemoglu, Exercise 19.29 (1), MS pp. 805–806: with world spillovers `Ṅ^j = ηN L^j_R`,
symmetric countries (`N^j = N/2`), final-good employment `L_E` per country, free entry gives
the same interest rate `r = (1−β)η(2L_E)` before trade (`V = βL_E/r`, wage from `N/2`
varieties) and after trade (`V = 2βL_E/r`, wage from `N` varieties). -/
theorem exercise_19_29_1 {β η N r LE : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hN : 0 < N)
    (hr : 0 < r) :
    (η * N * (β * LE / r) = β * (N / 2) / (1 - β) ↔ r = (1 - β) * η * (2 * LE)) ∧
    (η * N * (β * (2 * LE) / r) = β * N / (1 - β) ↔ r = (1 - β) * η * (2 * LE)) := by
  rw [tradeInnovation_entry_iff hβ0 hβ1 (by positivity) hr,
    tradeInnovation_entry_iff hβ0 hβ1 hN hr]
  constructor
  · rw [show (1 - β) * η * LE * N / (N / 2) = (1 - β) * η * (2 * LE) by field_simp]
  · rw [show (1 - β) * η * (2 * LE) * N / N = (1 - β) * η * (2 * LE) by field_simp]

/-- Acemoglu, Exercise 19.29 (1), MS p. 806: hence, in both regimes, the BGP with
`g = Ṅ/N = η(L¹_R + L²_R)` and the Euler equation is the §13.2 BGP with `L = 2`:
**trade opening has no effect on growth**. -/
theorem exercise_19_29_1_growth {β η θ ρ LE r g : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ)
    (hr : r = (1 - β) * η * (2 * LE)) (hg : g = (r - ρ) / θ)
    (hgL : g = η * ((1 - LE) + (1 - LE))) :
    g = spilloverG β η θ ρ 2 :=
  tradeInnovation_spillover_bgp hβ1 hη hθ hr hg (by rw [hgL]; ring)

/-- Acemoglu, Exercise 19.29 (2), MS p. 806: with own-country spillovers `Ṅ^j = ηN^jL^j_R`
before trade, the autarky BGP is the §13.2 BGP with `L = 1`; after trade, with world spillovers,
it is the `L = 2` BGP of `exercise_19_29_1_growth`, which grows faster (Chapter 13's
`spillover_scale_effect`). -/
theorem exercise_19_29_2 {β η θ ρ Nj V r LE g : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hθ : 0 < θ)
    (hβ : 0 < β) (hN : 0 < Nj) (hr : 0 < r) (hV : V = β * LE / r)
    (hfe : η * Nj * V = β * Nj / (1 - β)) (hg : g = (r - ρ) / θ) (hgL : g = η * (1 - LE))
    (hρ : ρ < (1 - β) * η * 1) :
    g = spilloverG β η θ ρ 1 ∧ spilloverG β η θ ρ 1 < spilloverG β η θ ρ 2 := by
  have h1β : 0 < 1 - β := by linarith
  have hr' : r = (1 - β) * η * LE := by
    subst hV
    rw [tradeInnovation_entry_iff hβ hβ1 hN hr] at hfe
    rw [hfe]; field_simp
  refine ⟨tradeInnovation_spillover_bgp hβ1 hη hθ hr' hg (by rw [hgL]), ?_⟩
  rw [(spillover_g_star hβ1 hη hθ).1, (spillover_g_star hβ1 hη hθ).1]
  exact (spillover_scale_effect hβ1 hη hθ hρ).1 one_lt_two

/-- Acemoglu, Exercise 19.30, MS p. 806: **no long-run growth effect**. With
`Ṅ = ηN^{−φ}Z` (`Z` world R&D spending), any balanced path with `N` growing at `g` and `Z` at
`g + n` (`N(0), Z(0) > 0`, `φ > 0`) has `g = n/φ`; market size does not enter, so the rate is
the same in autarky and after trade. -/
theorem exercise_19_30_growth {η φ n g N0 Z0 : ℝ} {N Z : ℝ → ℝ} (hη : 0 < η) (hφ : 0 < φ)
    (hN0 : 0 < N0) (hZ0 : 0 < Z0) (hN : ∀ t, N t = N0 * Real.exp (g * t))
    (hZ : ∀ t, Z t = Z0 * Real.exp ((g + n) * t))
    (hipf : ∀ t, HasDerivAt N (η * N t ^ (-φ) * Z t) t) :
    g = n / φ := by
  have hd : ∀ t, HasDerivAt N (g * N t) t := by
    intro t
    have := ((hasDerivAt_id' t).const_mul g).exp.const_mul N0
    have e : N = fun s => N0 * Real.exp (g * s) := funext hN
    rw [e]
    convert this using 1
    ring
  have hval : ∀ t, g * N t = η * N t ^ (-φ) * Z t := fun t => (hd t).unique (hipf t)
  have hpow : ∀ t, N t ^ (-φ) = N0 ^ (-φ) * Real.exp (-φ * g * t) := by
    intro t
    rw [hN t, Real.mul_rpow hN0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  have h0 := hval 0
  have h1 := hval 1
  rw [hpow, hZ, hN] at h0 h1
  simp only [mul_zero, Real.exp_zero, mul_one, mul_one] at h0
  have hA : 0 < η * N0 ^ (-φ) * Z0 := by positivity
  have hg0 : g * N0 ≠ 0 := by rw [h0]; exact hA.ne'
  have he : Real.exp g = Real.exp (-φ * g + (g + n)) := by
    have : g * N0 * Real.exp g = g * N0 * Real.exp (-φ * g + (g + n)) := by
      rw [Real.exp_add]
      calc g * N0 * Real.exp g = g * (N0 * Real.exp (g * 1)) := by ring_nf
        _ = η * (N0 ^ (-φ) * Real.exp (-φ * g * 1)) * (Z0 * Real.exp ((g + n) * 1)) := h1
        _ = g * N0 * (Real.exp (-φ * g) * Real.exp (g + n)) := by rw [h0]; ring_nf
    exact mul_left_cancel₀ hg0 this
  have := Real.exp_injective he
  field_simp
  linarith

/-- Acemoglu, Exercise 19.30, MS p. 806: **a level effect**. On a balanced path the free-entry
value `N^φ/η` equals the value `βL_m/(r−n)` of a profit flow growing at `n`, where `L_m` is the
labour of the market served; doubling the market (trade) doubles `N^φ` at a given date, so
technology must grow faster than `n/φ` for a while after opening. -/
theorem exercise_19_30_level {β η φ r n L NA NT : ℝ} (hη : 0 < η)
    (hA : NA ^ φ / η = β * L / (r - n))
    (hT : NT ^ φ / η = β * (2 * L) / (r - n)) :
    NT ^ φ = 2 * NA ^ φ := by
  have h1 : NA ^ φ = η * (β * L / (r - n)) := by field_simp at hA ⊢; linarith
  have h2 : NT ^ φ = η * (β * (2 * L) / (r - n)) := by field_simp at hT ⊢; linarith
  rw [h1, h2]
  ring

end TradeInnovation

end Acemoglu.TradeAndGrowth

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Learning by doing, trade and growth

Acemoglu, *Introduction to Modern Economic Growth*, §19.7 (MS pp. 792–796), (19.56)–(19.59),
Propositions 19.15–19.16 and Exercises 19.31–19.33 (MS p. 806).

* Closed economy: (19.58)–(19.59) (`equation_19_59`, relative price
  `learningByDoing_relative_price`). The learning dynamics `Ȧ = ηL¹(A)A` has the first integral
  `G((ε−1)log A) = G(v₀) + (ε−1)ηt`, `G(v) = v − e^{−v}`; this gives existence
  (`learningByDoing_closedPath_spec`) and uniqueness (`learningByDoing_closed_unique`).
* Proposition 19.15 (`proposition_19_15`): `L¹` rises monotonically to `1`, income grows at
  `η(L¹)² → η`. **Corrections**: `L¹_s(0) < 1/2` for the South
  (`proposition_19_15_initial_printed_false`); for `ε = 1` income grows at `η/4`, not `η/2`
  (`proposition_19_15_cobb_douglas`, `proposition_19_15_cobb_douglas_printed_false`).
* Free trade (`LBDTradeEqm`): unique full specialisation when `λA_s^ε ≤ A_n`
  (`learningByDoing_trade_static`), Southern learning when `λA_s^ε > A_n`
  (`learningByDoing_south_learns`). World price misprint:
  `learningByDoing_world_price_printed_false`.
* Proposition 19.16 (`proposition_19_16`, `proposition_19_16_exists`): `L¹ = (1, 0)` for all `t`,
  `Y_n/Y_s = A_n^{(ε−1)/ε}`; world growth `→ η` for `ε > 1`; **for `ε = 1` world growth is `η/2`**
  (`proposition_19_16_world_growth_printed_false`).
* Exercise 19.32 (3) (`ε < 1`: equal incomes), (4) (late opening need not give specialisation);
  Exercise 19.33 (1) (corrected size condition), Southern share.
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology

section LearningByDoing

/-- Acemoglu, (19.59), MS p. 794: the closed-economy employment share of sector 1,
`L¹ = A^{ε−1}/(1 + A^{ε−1})`. -/
noncomputable def learningByDoing_L1 (ε A : ℝ) : ℝ := A ^ (ε - 1) / (1 + A ^ (ε - 1))

/-- Acemoglu, §19.7, MS p. 794: with `γ = 1/2` the final good is the CES index of
`productCycle_ces` with weights `1/2`, and the ratio of marginal products of the two
intermediates is `(X¹/X²)^{−1/ε}` (from `equation_19_49`): this is the relative price
`p¹/p²` set by profit-maximising final-good producers. -/
theorem learningByDoing_relative_price {ε X1 X2 : ℝ} (hε : 1 < ε) (hX1 : 0 < X1) (hX2 : 0 < X2) :
    ∃ d1 d2 : ℝ, HasDerivAt (fun x => productCycle_ces ε (1 / 2) (1 / 2) x X2) (1 / 2 * d1) X1 ∧
      HasDerivAt (fun x => productCycle_ces ε (1 / 2) (1 / 2) X1 x) (1 / 2 * d2) X2 ∧
      d1 / d2 = (X1 / X2) ^ (-(1 / ε)) := by
  obtain ⟨d1, d2, h1, h2, h3, -⟩ := equation_19_49 (Nn := 1 / 2) (No := 1 / 2) (pn := 1)
    (po := 1) hε (by norm_num) (by norm_num) hX1 hX2 one_pos one_pos
  exact ⟨d1, d2, h1, h2, h3⟩

/-- Acemoglu, (19.58)–(19.59), MS pp. 793–794: with both sectors active, equal marginal value
products `p¹A = p²` and `p¹/p² = (AL¹/(1−L¹))^{−1/ε}` hold iff `L¹ = A^{ε−1}/(1+A^{ε−1})`. -/
theorem equation_19_59 {ε A L : ℝ} (hε : 0 < ε) (hA : 0 < A) (hL0 : 0 < L) (hL1 : L < 1) :
    A * (A * L / (1 - L)) ^ (-(1 / ε)) = 1 ↔ L = learningByDoing_L1 ε A := by
  have h1L : 0 < 1 - L := by linarith
  have hx : 0 < A * L / (1 - L) := by positivity
  have hu : 0 < A ^ (ε - 1) := by positivity
  have step1 : A * (A * L / (1 - L)) ^ (-(1 / ε)) = 1 ↔ A * L / (1 - L) = A ^ ε := by
    rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, div_eq_one_iff_eq (by positivity)]
    constructor
    · intro h
      calc A * L / (1 - L) = ((A * L / (1 - L)) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul hx.le, show 1 / ε * ε = 1 by field_simp, Real.rpow_one]
        _ = A ^ ε := by rw [← h]
    · intro h
      rw [h, ← Real.rpow_mul hA.le, show ε * (1 / ε) = 1 by field_simp, Real.rpow_one]
  rw [step1, learningByDoing_L1, div_eq_iff h1L.ne', eq_div_iff (by positivity)]
  have hAe : A ^ ε = A * A ^ (ε - 1) := by
    rw [← Real.rpow_one_add' hA.le (by linarith)]; ring_nf
  rw [hAe]
  constructor
  · intro h
    have : A * (L - A ^ (ε - 1) * (1 - L)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · intro h
    have : L = A ^ (ε - 1) * (1 - L) := by linarith
    rw [mul_assoc, ← this]

/-- The share (19.59) lies in `(0, 1)`. -/
theorem learningByDoing_L1_mem {ε A : ℝ} (hA : 0 < A) :
    0 < learningByDoing_L1 ε A ∧ learningByDoing_L1 ε A < 1 := by
  unfold learningByDoing_L1
  have hu : 0 < A ^ (ε - 1) := by positivity
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

/-- Acemoglu, Proposition 19.15, MS p. 794: with `A(0) = 1` (the North), `L¹(0) = 1/2`. -/
theorem learningByDoing_L1_one (ε : ℝ) : learningByDoing_L1 ε 1 = 1 / 2 := by
  unfold learningByDoing_L1; rw [Real.one_rpow]; norm_num

/-- Acemoglu, Proposition 19.15, MS p. 794 (corrected): with `A(0) = 1−δ < 1` (the South) and
`ε > 1`, `L¹(0) < 1/2`. -/
theorem learningByDoing_L1_lt_half {ε A : ℝ} (hε : 1 < ε) (hA0 : 0 < A) (hA1 : A < 1) :
    learningByDoing_L1 ε A < 1 / 2 := by
  unfold learningByDoing_L1
  have hu : A ^ (ε - 1) < 1 := Real.rpow_lt_one hA0.le hA1 (by linarith)
  have hu0 : 0 < A ^ (ε - 1) := by positivity
  rw [div_lt_iff₀ (by positivity)]; linarith

/-- Acemoglu, Proposition 19.15, MS p. 794: **"`L¹_j(0) = 1/2` for all `j`" is false**: for the
South, `A_s(0) = 1−δ`, and (19.59) gives `L¹_s(0) < 1/2` (here `ε = 2`, `δ = 1/2`: `1/3`). -/
theorem proposition_19_15_initial_printed_false :
    ¬ ∀ ε δ : ℝ, 1 < ε → 0 < δ → δ < 1 → learningByDoing_L1 ε (1 - δ) = 1 / 2 := by
  intro h
  have := h 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 := learningByDoing_L1_lt_half (ε := 2) (A := 1 - 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  linarith

/-- For `ε > 1` the share (19.59) is strictly increasing in `A > 0`. -/
theorem learningByDoing_L1_strictMono {ε : ℝ} (hε : 1 < ε) :
    StrictMonoOn (learningByDoing_L1 ε) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  unfold learningByDoing_L1
  have hu : a ^ (ε - 1) < b ^ (ε - 1) := Real.rpow_lt_rpow ha'.le hab (by linarith)
  have hua : 0 < a ^ (ε - 1) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For `ε > 1` the share (19.59) tends to `1` as `A → ∞`. -/
theorem learningByDoing_L1_tendsto {ε : ℝ} (hε : 1 < ε) :
    Tendsto (learningByDoing_L1 ε) atTop (𝓝 1) := by
  have hu : Tendsto (fun A : ℝ => A ^ (ε - 1)) atTop atTop := tendsto_rpow_atTop (by linarith)
  have h1 : Tendsto (fun A : ℝ => 1 / (1 + A ^ (ε - 1))) atTop (𝓝 0) :=
    (tendsto_const_nhds.add_atTop hu).inv_tendsto_atTop.congr (fun A => (one_div _).symm)
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with A hA
  unfold learningByDoing_L1
  have : 0 < 1 + A ^ (ε - 1) := by positivity
  field_simp
  ring

/-- The first integral of the closed-economy learning dynamics: with `v = (ε−1)log A`, (19.56)
and (19.59) give `v̇ = (ε−1)η/(1+e^{−v})`, i.e. `d/dt G(v) = (ε−1)η` for
`G(v) = v − e^{−v}`. -/
noncomputable def learningByDoing_G (v : ℝ) : ℝ := v - Real.exp (-v)

/-- `G` is strictly increasing. -/
theorem learningByDoing_G_strictMono : StrictMono learningByDoing_G := by
  intro a b hab
  unfold learningByDoing_G
  have : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.2 (by linarith)
  linarith

/-- `G` is continuous. -/
theorem learningByDoing_G_continuous : Continuous learningByDoing_G := by
  unfold learningByDoing_G; fun_prop

/-- `G(v) ≤ v`. -/
theorem learningByDoing_G_le (v : ℝ) : learningByDoing_G v ≤ v := by
  unfold learningByDoing_G; linarith [Real.exp_pos (-v)]

/-- `G : ℝ → ℝ` is onto. -/
theorem learningByDoing_G_surjective : Function.Surjective learningByDoing_G := by
  refine learningByDoing_G_continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with v hv
    unfold learningByDoing_G
    have : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    simp only [id]; linarith
  · exact tendsto_atBot_mono learningByDoing_G_le tendsto_id

/-- `G'(v) = 1 + e^{−v}`. -/
theorem learningByDoing_G_hasDerivAt (v : ℝ) :
    HasDerivAt learningByDoing_G (1 + Real.exp (-v)) v := by
  have h := (hasDerivAt_id' v).sub ((hasDerivAt_neg' v).exp)
  unfold learningByDoing_G
  convert h using 1
  ring

/-- `G` as an order isomorphism of `ℝ`. -/
noncomputable def learningByDoing_Giso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective learningByDoing_G learningByDoing_G_strictMono
    learningByDoing_G_surjective

/-- The order isomorphism applies `G`. -/
theorem learningByDoing_Giso_apply (v : ℝ) : learningByDoing_Giso v = learningByDoing_G v := rfl

/-- The inverse of `G` is differentiable with derivative `1/(1 + e^{−G⁻¹(y)})`. -/
theorem learningByDoing_Ginv_hasDerivAt (y : ℝ) :
    HasDerivAt learningByDoing_Giso.symm
      (1 + Real.exp (-learningByDoing_Giso.symm y))⁻¹ y := by
  refine HasDerivAt.of_local_left_inverse learningByDoing_Giso.symm.continuous.continuousAt
    (learningByDoing_G_hasDerivAt _) (by positivity) (Eventually.of_forall fun z => ?_)
  rw [← learningByDoing_Giso_apply, OrderIso.apply_symm_apply]

/-- At `A = e^{v/(ε−1)}`, the share (19.59) is `1/(1+e^{−v})`. -/
theorem learningByDoing_L1_exp {ε v : ℝ} (hε : 1 < ε) :
    learningByDoing_L1 ε (Real.exp (v / (ε - 1))) = 1 / (1 + Real.exp (-v)) := by
  unfold learningByDoing_L1
  rw [← Real.exp_mul, div_mul_cancel₀ _ (by linarith : ε - 1 ≠ 0), Real.exp_neg]
  have := Real.exp_pos v
  field_simp
  ring

/-- The closed-economy path of productivity from `A(0) = A₀`:
`A(t) = exp(G⁻¹(G((ε−1)log A₀) + (ε−1)ηt)/(ε−1))`. -/
noncomputable def learningByDoing_closedPath (ε η A0 : ℝ) (t : ℝ) : ℝ :=
  Real.exp (learningByDoing_Giso.symm
    (learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * t) / (ε - 1))

/-- Acemoglu, (19.56), (19.59), MS pp. 793–794: **the closed-economy path exists**: it starts
at `A₀`, stays positive, and solves `Ȧ = ηL¹(A)A` on all of `ℝ`. -/
theorem learningByDoing_closedPath_spec {ε η A0 : ℝ} (hε : 1 < ε) (hA0 : 0 < A0) :
    learningByDoing_closedPath ε η A0 0 = A0 ∧
    ∀ t, 0 < learningByDoing_closedPath ε η A0 t ∧
      HasDerivAt (learningByDoing_closedPath ε η A0)
        (η * learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t) *
          learningByDoing_closedPath ε η A0 t) t := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  refine ⟨?_, fun t => ⟨by unfold learningByDoing_closedPath; positivity, ?_⟩⟩
  · unfold learningByDoing_closedPath
    rw [mul_zero, add_zero, ← learningByDoing_Giso_apply, OrderIso.symm_apply_apply,
      mul_div_cancel_left₀ _ hε1, Real.exp_log hA0]
  · set y : ℝ → ℝ := fun s => learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * s
    have hy : HasDerivAt y ((ε - 1) * η) t := by
      have := ((hasDerivAt_id' t).const_mul ((ε - 1) * η)).const_add
        (learningByDoing_G ((ε - 1) * Real.log A0))
      simpa [y] using this
    have hv := (learningByDoing_Ginv_hasDerivAt (y t)).comp t hy
    have hA := (hv.div_const (ε - 1)).exp
    have e : learningByDoing_closedPath ε η A0 = fun s =>
        Real.exp ((learningByDoing_Giso.symm ∘ y) s / (ε - 1)) := rfl
    rw [e]
    convert hA using 1
    simp only [Function.comp]
    rw [learningByDoing_L1_exp hε]
    have := Real.exp_pos (-learningByDoing_Giso.symm (y t))
    field_simp

/-- Along any positive solution of `Ȧ = ηL¹(A)A` on `[0, ∞)`, `G((ε−1)log A)` grows linearly
at rate `(ε−1)η`. -/
theorem learningByDoing_closed_invariant {ε η A0 : ℝ} {A : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ t → 0 < A t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (η * learningByDoing_L1 ε (A t) * A t) t) (h0 : A 0 = A0) :
    ∀ t, 0 ≤ t → learningByDoing_G ((ε - 1) * Real.log (A t)) =
      learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * t := by
  have hw : ∀ s, 0 ≤ s → HasDerivAt (fun x => learningByDoing_G ((ε - 1) * Real.log (A x)))
      ((ε - 1) * η) s := by
    intro s hs
    have hAs := hpos s hs
    have h1 := (((hA s hs).log hAs.ne').const_mul (ε - 1))
    have h2 := (learningByDoing_G_hasDerivAt ((ε - 1) * Real.log (A s))).comp s h1
    have h3 : HasDerivAt (fun x => learningByDoing_G ((ε - 1) * Real.log (A x)))
        ((1 + Real.exp (-((ε - 1) * Real.log (A s)))) *
          ((ε - 1) * (η * learningByDoing_L1 ε (A s) * A s / A s))) s := h2
    convert h3 using 1
    have hu : Real.exp (-((ε - 1) * Real.log (A s))) = 1 / A s ^ (ε - 1) := by
      rw [Real.rpow_def_of_pos hAs, one_div, ← Real.exp_neg]
      ring_nf
    rw [hu]
    unfold learningByDoing_L1
    have : 0 < A s ^ (ε - 1) := by positivity
    field_simp
    ring
  intro t ht
  have := eq_of_has_deriv_right_eq (a := 0) (b := t)
    (f := fun x => learningByDoing_G ((ε - 1) * Real.log (A x)))
    (g := fun x => learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * x)
    (f' := fun _ => (ε - 1) * η)
    (fun x hx => (hw x hx.1).hasDerivWithinAt)
    (fun x _ => by
      have := ((hasDerivAt_id' x).const_mul ((ε - 1) * η)).const_add
        (learningByDoing_G ((ε - 1) * Real.log A0))
      simpa using this.hasDerivWithinAt)
    (fun x hx => (hw x hx.1).continuousAt.continuousWithinAt)
    (by fun_prop) (by simp [h0]) t ⟨ht, le_rfl⟩
  simpa using this

/-- **Uniqueness**: every positive solution of `Ȧ = ηL¹(A)A` on `[0, ∞)` from `A₀` is
`learningByDoing_closedPath`. -/
theorem learningByDoing_closed_unique {ε η A0 : ℝ} {A : ℝ → ℝ} (hε : 1 < ε)
    (hpos : ∀ t, 0 ≤ t → 0 < A t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (η * learningByDoing_L1 ε (A t) * A t) t) (h0 : A 0 = A0) :
    ∀ t, 0 ≤ t → A t = learningByDoing_closedPath ε η A0 t := by
  intro t ht
  have h := learningByDoing_closed_invariant hpos hA h0 t ht
  rw [← learningByDoing_Giso_apply] at h
  have h' := congrArg learningByDoing_Giso.symm h
  rw [OrderIso.symm_apply_apply] at h'
  unfold learningByDoing_closedPath
  rw [← h', mul_div_cancel_left₀ _ (by linarith : ε - 1 ≠ 0), Real.exp_log (hpos t ht)]

/-- Closed-economy output `Y(A) = 2^{−ε/(ε−1)}(1 + A^{ε−1})^{1/(ε−1)}` (`γ = 1/2`). -/
noncomputable def learningByDoing_closedOutput (ε A : ℝ) : ℝ :=
  (1 / 2) ^ (ε / (ε - 1)) * (1 + A ^ (ε - 1)) ^ (1 / (ε - 1))

/-- Acemoglu, §19.7, MS p. 794: at the allocation (19.59), the CES output
`[½(AL¹)^{(ε−1)/ε} + ½(1−L¹)^{(ε−1)/ε}]^{ε/(ε−1)}` equals `learningByDoing_closedOutput`. -/
theorem learningByDoing_closed_output {ε A : ℝ} (hε : 1 < ε) (hA : 0 < A) :
    productCycle_ces ε (1 / 2) (1 / 2) (A * learningByDoing_L1 ε A)
      (1 - learningByDoing_L1 ε A) = learningByDoing_closedOutput ε A := by
  have hε0 : 0 < ε := by linarith
  have hε1 : ε - 1 ≠ 0 := by linarith
  set u := A ^ (ε - 1) with hu
  have hu0 : 0 < u := by positivity
  set q := (ε - 1) / ε with hq
  have hL : learningByDoing_L1 ε A = u / (1 + u) := rfl
  have h1L : 1 - learningByDoing_L1 ε A = 1 / (1 + u) := by rw [hL]; field_simp; ring
  have hAq : A ^ q * u ^ q = u := by
    rw [hu, ← Real.rpow_mul hA.le, ← Real.rpow_add hA, hq]
    congr 1
    field_simp
    ring
  have hX1 : (A * (u / (1 + u))) ^ q = u / (1 + u) ^ q := by
    rw [Real.mul_rpow hA.le (by positivity), Real.div_rpow hu0.le (by positivity),
      mul_div_assoc', hAq]
  have hX2 : (1 / (1 + u)) ^ q = 1 / (1 + u) ^ q := by
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  have hsum : 1 / 2 * (u / (1 + u) ^ q) + 1 / 2 * (1 / (1 + u) ^ q) =
      1 / 2 * (1 + u) ^ (1 / ε) := by
    rw [show (1 : ℝ) / ε = 1 - q by rw [hq]; field_simp; ring, Real.rpow_sub (by positivity),
      Real.rpow_one]
    ring
  unfold productCycle_ces learningByDoing_closedOutput
  rw [← hq, hL, ← hL, h1L, hL, hX1, hX2, hsum,
    Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
  congr 2
  field_simp

/-- Along the closed path, `L¹(t) = 1/(1+e^{−v(t)})` with `v(t) = G⁻¹(G(v₀) + (ε−1)ηt)`. -/
theorem learningByDoing_closedPath_L1 {ε η A0 : ℝ} (hε : 1 < ε) (t : ℝ) :
    learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t) =
      1 / (1 + Real.exp (-learningByDoing_Giso.symm
        (learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * t))) :=
  learningByDoing_L1_exp hε

/-- Along `Ȧ = ηL¹(A)A`, output grows at `Ẏ/Y = η(L¹)²`. -/
theorem learningByDoing_closedOutput_hasDerivAt {ε η : ℝ} {A : ℝ → ℝ} {t : ℝ} (hε : 1 < ε)
    (hpos : 0 < A t) (hA : HasDerivAt A (η * learningByDoing_L1 ε (A t) * A t) t) :
    HasDerivAt (fun s => learningByDoing_closedOutput ε (A s))
      (η * learningByDoing_L1 ε (A t) ^ 2 * learningByDoing_closedOutput ε (A t)) t := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hu : 0 < A t ^ (ε - 1) := by positivity
  have h1 := ((hA.rpow_const (p := ε - 1) (Or.inl hpos.ne')).const_add 1).rpow_const
    (p := 1 / (ε - 1)) (Or.inl (by positivity))
  have h2 := h1.const_mul ((1 / 2 : ℝ) ^ (ε / (ε - 1)))
  unfold learningByDoing_closedOutput
  convert h2 using 1
  have e1 : A t ^ (ε - 1 - 1) = A t ^ (ε - 1) / A t := Real.rpow_sub_one hpos.ne' (ε - 1)
  have e2 : (1 + A t ^ (ε - 1)) ^ (1 / (ε - 1) - 1) =
      (1 + A t ^ (ε - 1)) ^ (1 / (ε - 1)) / (1 + A t ^ (ε - 1)) :=
    Real.rpow_sub_one (by positivity) _
  rw [e1, e2]
  unfold learningByDoing_L1
  field_simp

/-- Acemoglu, Proposition 19.15 (`ε > 1`) and Exercise 19.31, MS p. 794: **learning by doing
in autarky**. From any `A(0) = A₀ > 0`, the equilibrium productivity path exists and is unique;
the employment share `L¹(t)` of (19.59) is strictly increasing and converges to `1`; and income
`Y(t)` grows at `η L¹(t)² → η`. (`L¹(0) = 1/2` for the North: `learningByDoing_L1_one`; the South
starts below `1/2`: `learningByDoing_L1_lt_half`.) -/
theorem proposition_19_15 {ε η A0 : ℝ} (hε : 1 < ε) (hη : 0 < η) (hA0 : 0 < A0) :
    (learningByDoing_closedPath ε η A0 0 = A0 ∧
      ∀ t, 0 < learningByDoing_closedPath ε η A0 t ∧
        HasDerivAt (learningByDoing_closedPath ε η A0)
          (η * learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t) *
            learningByDoing_closedPath ε η A0 t) t) ∧
    (∀ A : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < A t) →
      (∀ t, 0 ≤ t → HasDerivAt A (η * learningByDoing_L1 ε (A t) * A t) t) → A 0 = A0 →
      ∀ t, 0 ≤ t → A t = learningByDoing_closedPath ε η A0 t) ∧
    StrictMono (fun t => learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t)) ∧
    Tendsto (fun t => learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t)) atTop
      (𝓝 1) ∧
    (∀ t, HasDerivAt (fun s => learningByDoing_closedOutput ε (learningByDoing_closedPath ε η A0 s))
      (η * learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t) ^ 2 *
        learningByDoing_closedOutput ε (learningByDoing_closedPath ε η A0 t)) t) ∧
    Tendsto (fun t => η * learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t) ^ 2) atTop
      (𝓝 η) := by
  have hspec := learningByDoing_closedPath_spec (η := η) hε hA0
  set y : ℝ → ℝ := fun t => learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * t
  have hy : StrictMono y := by
    intro a b hab
    have : 0 < (ε - 1) * η := mul_pos (by linarith) hη
    simp only [y]; nlinarith
  have hyt : Tendsto y atTop atTop := by
    refine tendsto_atTop_add_const_left _ _ ?_
    exact tendsto_id.const_mul_atTop (mul_pos (by linarith) hη)
  have hL : (fun t => learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t)) =
      fun t => 1 / (1 + Real.exp (-learningByDoing_Giso.symm (y t))) :=
    funext fun t => learningByDoing_closedPath_L1 hε t
  have hv : Tendsto (fun t => learningByDoing_Giso.symm (y t)) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) hyt
    have := learningByDoing_G_le (learningByDoing_Giso.symm (y t))
    rwa [← learningByDoing_Giso_apply, OrderIso.apply_symm_apply] at this
  have hlim : Tendsto (fun t => learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t))
      atTop (𝓝 1) := by
    rw [hL]
    have he : Tendsto (fun t => Real.exp (-learningByDoing_Giso.symm (y t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hv)
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add he).inv₀ (by norm_num)
    simpa using this
  refine ⟨hspec, fun A hpos hA h0 => learningByDoing_closed_unique hε hpos hA h0, ?_, hlim,
    fun t => learningByDoing_closedOutput_hasDerivAt hε (hspec.2 t).1 (hspec.2 t).2, ?_⟩
  · rw [hL]
    intro a b hab
    have hab' := learningByDoing_Giso.symm.strictMono (hy hab)
    have : Real.exp (-learningByDoing_Giso.symm (y b)) <
        Real.exp (-learningByDoing_Giso.symm (y a)) := Real.exp_lt_exp.2 (by linarith)
    have h1 := Real.exp_pos (-learningByDoing_Giso.symm (y b))
    simp only
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have := (hlim.pow 2).const_mul η
    simpa using this

/-- Acemoglu, Proposition 19.15 (`ε = 1`), MS p. 794: with Cobb–Douglas final good (`γ = 1/2`),
`p¹/p² = X²/X¹`, so `p¹A = p²` iff `L¹ = 1/2`. -/
theorem learningByDoing_cd_allocation {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    A * ((1 - L) / (A * L)) = 1 ↔ L = 1 / 2 := by
  rw [mul_div_assoc', div_eq_one_iff_eq (by positivity)]
  constructor <;> intro h
  · have : A * (1 - 2 * L) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · rw [h]; ring

/-- Cobb–Douglas output at `L¹ = 1/2`: `Y = (A/2)^{1/2}(1/2)^{1/2}`. -/
noncomputable def learningByDoing_cdOutput (A : ℝ) : ℝ := (A * (1 / 2)) ^ (1 / 2 : ℝ) *
  (1 - 1 / 2) ^ (1 / 2 : ℝ)

/-- Acemoglu, Proposition 19.15 (`ε = 1`), MS p. 794, **corrected**: `L¹ ≡ 1/2`, productivity
grows at `η/2` (`A(t) = A₀e^{ηt/2}`), and income `Y = (AL¹)^{1/2}(L²)^{1/2}` grows at `η/4`. -/
theorem proposition_19_15_cobb_douglas {η A0 : ℝ} {A : ℝ → ℝ} (hA0 : 0 < A0) (h0 : A 0 = A0)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (η * learningByDoing_L1 1 (A t) * A t) t) :
    (∀ B, learningByDoing_L1 1 B = 1 / 2) ∧
    (∀ t, 0 ≤ t → A t = A0 * Real.exp (η / 2 * t)) ∧
    ∀ t, 0 ≤ t → learningByDoing_cdOutput (A t) =
      learningByDoing_cdOutput (A 0) * Real.exp (η / 4 * t) := by
  have hL : ∀ B, learningByDoing_L1 1 B = 1 / 2 := fun B => by
    unfold learningByDoing_L1; rw [sub_self, Real.rpow_zero]; norm_num
  have hA' : ∀ t, 0 ≤ t → HasDerivAt A (η / 2 * A t) t := fun t ht => by
    have := hA t ht; rw [hL] at this; convert this using 1; ring
  have hpath : ∀ t, 0 ≤ t → A t = A0 * Real.exp (η / 2 * t) := fun t ht => by
    rw [productCycle_const_ode hA' ht, h0]
  refine ⟨hL, hpath, fun t ht => ?_⟩
  unfold learningByDoing_cdOutput
  rw [hpath t ht, hpath 0 le_rfl, mul_zero, Real.exp_zero, mul_one,
    show A0 * Real.exp (η / 2 * t) * (1 / 2) = A0 * (1 / 2) * Real.exp (η / 2 * t) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
  ring_nf

/-- Acemoglu, Proposition 19.15, MS p. 794: **"the long-run growth rate of each country is
`η/2`" (for `ε = 1`) is false for income**: income grows at `η/4` (counterexample `η = A₀ = 1`).
The rate `η/2` is that of productivity `A`. -/
theorem proposition_19_15_cobb_douglas_printed_false :
    ¬ ∀ η A0 : ℝ, 0 < η → 0 < A0 → ∀ A : ℝ → ℝ, A 0 = A0 →
      (∀ t, 0 ≤ t → HasDerivAt A (η * learningByDoing_L1 1 (A t) * A t) t) →
      ∀ t, 0 ≤ t → learningByDoing_cdOutput (A t) =
        learningByDoing_cdOutput (A 0) * Real.exp (η / 2 * t) := by
  intro h
  set A : ℝ → ℝ := fun t => Real.exp (1 / 2 * t)
  have hL : ∀ B, learningByDoing_L1 1 B = 1 / 2 := fun B => by
    unfold learningByDoing_L1; rw [sub_self, Real.rpow_zero]; norm_num
  have hA : ∀ t, 0 ≤ t → HasDerivAt A (1 * learningByDoing_L1 1 (A t) * A t) t := by
    intro t _
    rw [hL]
    have := ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).exp
    convert this using 1
    simp only [A]; ring
  have h0 : A 0 = 1 := by simp [A]
  have hp := h 1 1 one_pos one_pos A h0 hA 1 zero_le_one
  have ht := (proposition_19_15_cobb_douglas one_pos h0 hA).2.2 1 zero_le_one
  rw [ht] at hp
  have hY : 0 < learningByDoing_cdOutput (A 0) := by
    unfold learningByDoing_cdOutput; rw [h0]; positivity
  have he := mul_left_cancel₀ hY.ne' hp
  have := Real.exp_injective he
  norm_num at this

/-- The world relative price `p¹/p² = (X¹/X²)^{−1/ε}` (MS p. 794, with the misprint corrected:
`X²` is the world supply `X²_n + X²_s`). -/
noncomputable def learningByDoing_price (ε X1 X2 : ℝ) : ℝ := (X1 / X2) ^ (-(1 / ε))

/-- Acemoglu, §19.7, MS pp. 794–795: **a static free-trade equilibrium** with productivities
`A_n, A_s` and a South `λ` times as large as the North (`λ = 1` in the text; `λ > 1` in
Exercise 19.33): employment shares `L¹_n, L¹_s ∈ [0, 1]`, both world supplies positive, and every
worker in the sector paying more: a country with workers in sector 1 has `(p¹/p²)A_j ≥ 1`, one
with workers in sector 2 has `(p¹/p²)A_j ≤ 1`. -/
structure LBDTradeEqm (ε lam An As Ln Ls : ℝ) : Prop where
  ln_nonneg : 0 ≤ Ln
  ln_le : Ln ≤ 1
  ls_nonneg : 0 ≤ Ls
  ls_le : Ls ≤ 1
  x1_pos : 0 < An * Ln + lam * (As * Ls)
  x2_pos : 0 < (1 - Ln) + lam * (1 - Ls)
  north_one : 0 < Ln →
    1 ≤ learningByDoing_price ε (An * Ln + lam * (As * Ls)) ((1 - Ln) + lam * (1 - Ls)) * An
  north_two : Ln < 1 →
    learningByDoing_price ε (An * Ln + lam * (As * Ls)) ((1 - Ln) + lam * (1 - Ls)) * An ≤ 1
  south_one : 0 < Ls →
    1 ≤ learningByDoing_price ε (An * Ln + lam * (As * Ls)) ((1 - Ln) + lam * (1 - Ls)) * As
  south_two : Ls < 1 →
    learningByDoing_price ε (An * Ln + lam * (As * Ls)) ((1 - Ln) + lam * (1 - Ls)) * As ≤ 1

/-- `(X¹/X²)^{−1/ε}A ≥ 1 ↔ X¹/X² ≤ A^ε`, and `≤ 1 ↔ A^ε ≤ X¹/X²`. -/
theorem learningByDoing_price_iff {ε X1 X2 A : ℝ} (hε : 0 < ε) (hX1 : 0 < X1) (hX2 : 0 < X2)
    (hA : 0 < A) :
    (1 ≤ learningByDoing_price ε X1 X2 * A ↔ X1 / X2 ≤ A ^ ε) ∧
      (learningByDoing_price ε X1 X2 * A ≤ 1 ↔ A ^ ε ≤ X1 / X2) := by
  have hx : 0 < X1 / X2 := div_pos hX1 hX2
  have hr : 0 < (X1 / X2) ^ (1 / ε) := by positivity
  have e : learningByDoing_price ε X1 X2 * A = A / (X1 / X2) ^ (1 / ε) := by
    unfold learningByDoing_price; rw [Real.rpow_neg hx.le]; ring
  have hpow : ∀ B : ℝ, 0 ≤ B → ((X1 / X2) ^ (1 / ε) ≤ B ↔ X1 / X2 ≤ B ^ ε) := by
    intro B hB
    rw [← Real.rpow_le_rpow_iff hr.le hB hε, ← Real.rpow_mul hx.le,
      show 1 / ε * ε = 1 by field_simp, Real.rpow_one]
  have hpow' : ∀ B : ℝ, 0 ≤ B → (B ≤ (X1 / X2) ^ (1 / ε) ↔ B ^ ε ≤ X1 / X2) := by
    intro B hB
    rw [← Real.rpow_le_rpow_iff hB hr.le hε, ← Real.rpow_mul hx.le,
      show 1 / ε * ε = 1 by field_simp, Real.rpow_one]
  rw [e, le_div_iff₀ hr, div_le_iff₀ hr, one_mul]
  exact ⟨hpow A hA.le, hpow' A hA.le⟩

/-- If the South makes no good 1 (`L¹_s = 0`), `ε ≥ 1`, `λ ≥ 1` and `A_n ≥ 1`, the North is fully
specialised in sector 1. -/
theorem learningByDoing_north_specialises {ε lam An As Ln Ls : ℝ} (hε : 1 ≤ ε) (hlam : 1 ≤ lam)
    (hAn : 1 ≤ An) (hE : LBDTradeEqm ε lam An As Ln Ls) (hLs : Ls = 0) : Ln = 1 := by
  subst hLs
  have hε0 : 0 < ε := by linarith
  have hAn0 : 0 < An := by linarith
  have hx1 := hE.x1_pos
  simp only [mul_zero, add_zero] at hx1
  have hLn0 : 0 < Ln := pos_of_mul_pos_right hx1 hAn0.le
  by_contra hne
  have hlt : Ln < 1 := lt_of_le_of_ne hE.ln_le hne
  have h := hE.north_two hlt
  have hx2 := hE.x2_pos
  simp only [mul_zero, add_zero, sub_zero, mul_one] at h hx2
  rw [(learningByDoing_price_iff hε0 hx1 hx2 hAn0).2, le_div_iff₀ hx2] at h
  have hpow : An ≤ An ^ ε := Real.self_le_rpow_of_one_le hAn hε
  nlinarith

/-- Acemoglu, §19.7, MS pp. 794–795: **full specialisation**. With `ε ≥ 1`, `λ ≥ 1`,
`A_n ≥ 1`, `0 < A_s < A_n` and `λA_s^ε ≤ A_n`, `(L¹_n, L¹_s) = (1, 0)` is a free-trade
equilibrium, and the only one. -/
theorem learningByDoing_trade_static {ε lam An As : ℝ} (hε : 1 ≤ ε) (hlam : 1 ≤ lam)
    (hAn : 1 ≤ An) (hAs : 0 < As) (hAsn : As < An) (hcond : lam * As ^ ε ≤ An) :
    LBDTradeEqm ε lam An As 1 0 ∧
      ∀ Ln Ls, LBDTradeEqm ε lam An As Ln Ls → Ln = 1 ∧ Ls = 0 := by
  have hε0 : 0 < ε := by linarith
  have hAn0 : 0 < An := by linarith
  have hlam0 : 0 < lam := by linarith
  have hiff := fun A (hA : 0 < A) => learningByDoing_price_iff (X1 := An * 1 + lam * (As * 0))
    (X2 := (1 - 1) + lam * (1 - 0)) hε0 (by simpa using hAn0) (by simpa using hlam0) hA
  refine ⟨⟨zero_le_one, le_rfl, le_rfl, zero_le_one, by simpa using hAn0, by simpa using hlam0,
    fun _ => ?_, fun h => absurd h (lt_irrefl 1), fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩,
    fun Ln Ls hE => ?_⟩
  · rw [(hiff An hAn0).1]
    simp only [mul_one, mul_zero, add_zero, sub_self, zero_add, sub_zero]
    calc An / lam ≤ An := div_le_self hAn0.le hlam
      _ ≤ An ^ ε := Real.self_le_rpow_of_one_le hAn hε
  · rw [(hiff As hAs).2]
    simp only [mul_one, mul_zero, add_zero, sub_self, zero_add, sub_zero]
    rw [le_div_iff₀ hlam0]; linarith
  · have hLs : Ls = 0 := by
      by_contra hne
      have hLs0 : 0 < Ls := lt_of_le_of_ne hE.ls_nonneg (Ne.symm hne)
      have h1 := hE.south_one hLs0
      set p := learningByDoing_price ε (An * Ln + lam * (As * Ls)) ((1 - Ln) + lam * (1 - Ls))
      have hp : 0 < p := by
        simp only [p, learningByDoing_price]
        exact Real.rpow_pos_of_pos (div_pos hE.x1_pos hE.x2_pos) _
      have hLn : Ln = 1 := by
        by_contra hne'
        have := hE.north_two (lt_of_le_of_ne hE.ln_le hne')
        nlinarith
      have hx1 := hE.x1_pos
      have hx2 := hE.x2_pos
      rw [(learningByDoing_price_iff hε0 hx1 hx2 hAs).1, div_le_iff₀ hx2] at h1
      rw [hLn] at h1
      have hpow : 0 < As ^ ε := by positivity
      have e1 : As ^ ε * (1 - 1 + lam * (1 - Ls)) = lam * As ^ ε - lam * As ^ ε * Ls := by ring
      rw [e1] at h1
      nlinarith [mul_pos (mul_pos hlam0 hAs) hLs0, mul_pos (mul_pos hlam0 hpow) hLs0]
    exact ⟨learningByDoing_north_specialises hε hlam hAn hE hLs, hLs⟩

/-- If instead `λA_s^ε > A_n` (with `ε ≥ 1`, `λ ≥ 1`, `A_n ≥ 1`), every free-trade equilibrium
has Southern workers in sector 1 (`L¹_s > 0`). -/
theorem learningByDoing_south_learns {ε lam An As Ln Ls : ℝ} (hε : 1 ≤ ε) (hlam : 1 ≤ lam)
    (hAn : 1 ≤ An) (hAs : 0 < As) (hcond : An < lam * As ^ ε)
    (hE : LBDTradeEqm ε lam An As Ln Ls) : 0 < Ls := by
  have hε0 : 0 < ε := by linarith
  have hlam0 : 0 < lam := by linarith
  by_contra hne
  have hLs : Ls = 0 := le_antisymm (not_lt.1 hne) hE.ls_nonneg
  have hLn := learningByDoing_north_specialises hε hlam hAn hE hLs
  have h := hE.south_two (by rw [hLs]; exact zero_lt_one)
  have hx1 := hE.x1_pos
  have hx2 := hE.x2_pos
  rw [(learningByDoing_price_iff hε0 hx1 hx2 hAs).2, le_div_iff₀ hx2] at h
  rw [hLn, hLs] at h
  simp only [mul_one, mul_zero, add_zero, sub_self, zero_add, sub_zero] at h
  linarith

/-- A function with nonnegative derivative on `[0, ∞)` is monotone there. -/
theorem learningByDoing_mono_of_deriv {f g : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → HasDerivAt f (g t) t)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) : MonotoneOn f (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ici] at hx
    exact (hf x (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    rw [(hf x (le_of_lt hx)).deriv]
    exact hg x (le_of_lt hx)

/-- If `f(0) < 1` and `ḟ = 0` whenever `f < 1`, then `f < 1` on all of `[0, ∞)`
(first-exit argument). -/
theorem learningByDoing_stays_below {f : ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (g t) t) (h0 : f 0 < 1)
    (hg : ∀ t, 0 ≤ t → f t < 1 → g t = 0) : ∀ t, 0 ≤ t → f t < 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hft1⟩ := hcon
  have hcont : ContinuousOn f (Set.Icc 0 t1) :=
    fun x hx => (hf x hx.1).continuousAt.continuousWithinAt
  set S := Set.Icc 0 t1 ∩ f ⁻¹' Set.Ici 1 with hS
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t1, ⟨ht1, le_rfl⟩, hft1⟩
  have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  set T := sInf S with hT
  have hTS : T ∈ S := hSc.csInf_mem hSne hSb
  have hT0 : 0 ≤ T := hTS.1.1
  have hconst := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := T)
    (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt) (fun x hx => ?_) T ⟨hT0, le_rfl⟩
  · have := hTS.2
    simp only [Set.mem_preimage, Set.mem_Ici] at this
    linarith
  · have hxT := hx.2
    have hfx : f x < 1 := by
      by_contra hc
      push Not at hc
      have : T ≤ x := csInf_le hSb ⟨⟨hx.1, by linarith [hTS.1.2]⟩, hc⟩
      linarith
    have := (hf x hx.1).hasDerivWithinAt (s := Set.Ici x)
    rwa [hg x hx.1 hfx] at this

/-- Acemoglu, Proposition 19.16 and Exercise 19.32 (1), MS p. 795: **free trade from `t = 0`**.
In every equilibrium path (positive productivities, (19.56) in both regions, static free-trade
equilibrium at each date, `A_n(0) = 1`, `A_s(0) = 1−δ`, `ε ≥ 1`), `L¹_n ≡ 1`, `L¹_s ≡ 0`,
`A_n(t) = e^{ηt}` and `A_s ≡ 1−δ`. -/
theorem proposition_19_16 {ε η δ : ℝ} {An As Ln Ls : ℝ → ℝ} (hε : 1 ≤ ε) (hη : 0 < η)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hpos : ∀ t, 0 ≤ t → 0 < An t ∧ 0 < As t) (hAn0 : An 0 = 1)
    (hAs0 : As 0 = 1 - δ) (hdn : ∀ t, 0 ≤ t → HasDerivAt An (η * Ln t * An t) t)
    (hds : ∀ t, 0 ≤ t → HasDerivAt As (η * Ls t * As t) t)
    (hE : ∀ t, 0 ≤ t → LBDTradeEqm ε 1 (An t) (As t) (Ln t) (Ls t)) :
    ∀ t, 0 ≤ t → Ln t = 1 ∧ Ls t = 0 ∧ An t = Real.exp (η * t) ∧ As t = 1 - δ := by
  have hε0 : 0 < ε := by linarith
  have hmono := learningByDoing_mono_of_deriv hdn
    (fun t ht => mul_nonneg (mul_nonneg hη.le (hE t ht).ln_nonneg) (hpos t ht).1.le)
  have hAn1 : ∀ t, 0 ≤ t → 1 ≤ An t := fun t ht => by
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    rwa [hAn0] at this
  have hstatic : ∀ t, 0 ≤ t → As t < 1 → Ln t = 1 ∧ Ls t = 0 := by
    intro t ht hlt
    have hpow : As t ^ ε < 1 := Real.rpow_lt_one (hpos t ht).2.le hlt hε0
    exact (learningByDoing_trade_static hε le_rfl (hAn1 t ht) (hpos t ht).2
      (by linarith [hAn1 t ht]) (by linarith [hAn1 t ht])).2 _ _ (hE t ht)
  have hbelow := learningByDoing_stays_below hds (by rw [hAs0]; linarith)
    (fun t ht hlt => by rw [(hstatic t ht hlt).2]; ring)
  have hLL : ∀ t, 0 ≤ t → Ln t = 1 ∧ Ls t = 0 := fun t ht => hstatic t ht (hbelow t ht)
  intro t ht
  refine ⟨(hLL t ht).1, (hLL t ht).2, ?_, ?_⟩
  · have hdn' : ∀ s, 0 ≤ s → HasDerivAt An (η * An s) s := fun s hs => by
      have := hdn s hs; rw [(hLL s hs).1, mul_one] at this; exact this
    rw [productCycle_const_ode hdn' ht, hAn0, one_mul]
  · have hc := constant_of_has_deriv_right_zero (f := As) (a := 0) (b := t)
      (fun x hx => (hds x hx.1).continuousAt.continuousWithinAt) (fun x hx => by
        have := (hds x hx.1).hasDerivWithinAt (s := Set.Ici x)
        rwa [(hLL x hx.1).2, mul_zero, zero_mul] at this) t ⟨ht, le_rfl⟩
    rw [hc, hAs0]

/-- Acemoglu, Proposition 19.16, MS p. 795: the path `A_n = e^{ηt}`, `A_s ≡ 1−δ`,
`L¹ = (1, 0)` is an equilibrium path. -/
theorem proposition_19_16_exists {ε η δ : ℝ} (hε : 1 ≤ ε) (hη : 0 ≤ η) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∀ t, 0 ≤ t → LBDTradeEqm ε 1 (Real.exp (η * t)) (1 - δ) 1 0 ∧
      HasDerivAt (fun s => Real.exp (η * s)) (η * 1 * Real.exp (η * t)) t ∧
      HasDerivAt (fun _ => 1 - δ) (η * 0 * (1 - δ)) t := by
  intro t ht
  have hε0 : 0 < ε := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hAn : 1 ≤ Real.exp (η * t) := Real.one_le_exp (mul_nonneg hη ht)
    have hpow : (1 - δ) ^ ε < 1 := Real.rpow_lt_one (by linarith) (by linarith) hε0
    exact (learningByDoing_trade_static hε le_rfl hAn (by linarith) (by linarith)
      (by linarith)).1
  · have := ((hasDerivAt_id' t).const_mul η).exp
    convert this using 1; ring
  · simpa using hasDerivAt_const t (1 - δ)

/-- Acemoglu, MS p. 794, **misprint**: the denominator of the world price display is printed
`X²_s + X²_s`; it must be `X²_n + X²_s = 2 − L¹_n − L¹_s` as in the display's second line. The
printed form `2(1 − L¹_s)` differs, e.g. at `(L¹_n, L¹_s) = (1, 0)`. -/
theorem learningByDoing_world_price_printed_false :
    ¬ ∀ Ln Ls : ℝ, (1 - Ls) + (1 - Ls) = (1 - Ln) + (1 - Ls) := by
  intro h
  have := h 1 0
  norm_num at this

/-- Acemoglu, Proposition 19.16, MS p. 795: at full specialisation, relative income
`Y_n/Y_s = (p¹A_nL¹_n + p²L²_n)/(p¹A_sL¹_s + p²L²_s)` is `A_n^{(ε−1)/ε}`. -/
theorem proposition_19_16_income {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    (learningByDoing_price ε (A * 1 + 1 * (A * 0)) ((1 - 1) + 1 * (1 - 0)) * A * 1 + (1 - 1)) /
      (1 - 0) = A ^ ((ε - 1) / ε) := by
  unfold learningByDoing_price
  simp only [mul_one, mul_zero, add_zero, sub_self, zero_add, sub_zero, div_one]
  rw [← Real.rpow_add_one hA.ne']
  congr 1
  field_simp
  ring

/-- Acemoglu, Proposition 19.16, MS p. 795: for `ε > 1`, `Y_n/Y_s = e^{ηt(ε−1)/ε} → ∞`. -/
theorem proposition_19_16_divergence {ε η : ℝ} (hε : 1 < ε) (hη : 0 < η) :
    Tendsto (fun t => Real.exp (η * t) ^ ((ε - 1) / ε)) atTop atTop := by
  have hq : 0 < (ε - 1) / ε := div_pos (by linarith) (by linarith)
  exact (tendsto_rpow_atTop hq).comp
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hη))

/-- Acemoglu, Proposition 19.16, MS p. 795: for `ε = 1`, `Y_n/Y_s = A_n^0 = 1` for all `t`. -/
theorem proposition_19_16_cobb_douglas (A : ℝ) : A ^ ((1 - 1) / (1 : ℝ)) = 1 := by
  simp

/-- World output per North–South pair at full specialisation (`X¹ = e^{ηt}`, `X² = 1`):
`[½e^{(ε−1)ηt/ε} + ½]^{ε/(ε−1)}`. -/
theorem proposition_19_16_world_output (ε η t : ℝ) :
    productCycle_ces ε (1 / 2) (1 / 2) (Real.exp (η * t)) 1 =
      (1 / 2 * Real.exp ((ε - 1) / ε * η * t) + 1 / 2) ^ (ε / (ε - 1)) := by
  unfold productCycle_ces
  rw [← Real.exp_mul, Real.one_rpow]
  ring_nf

/-- Acemoglu, Proposition 19.16, MS p. 795 (`ε > 1`): world output grows at
`η e^{kt}/(e^{kt}+1)`, `k = (ε−1)η/ε`, which converges to `η`. -/
theorem proposition_19_16_world_growth {ε η : ℝ} (hε : 1 < ε) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (fun s => productCycle_ces ε (1 / 2) (1 / 2) (Real.exp (η * s)) 1)
      (η * (Real.exp ((ε - 1) / ε * η * t) / (Real.exp ((ε - 1) / ε * η * t) + 1)) *
        productCycle_ces ε (1 / 2) (1 / 2) (Real.exp (η * t)) 1) t ∧
    Tendsto (fun t => η * (Real.exp ((ε - 1) / ε * η * t) /
      (Real.exp ((ε - 1) / ε * η * t) + 1))) atTop (𝓝 η) := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hε0 : ε ≠ 0 := by linarith
  set k := (ε - 1) / ε * η with hk
  have e : (fun s => productCycle_ces ε (1 / 2) (1 / 2) (Real.exp (η * s)) 1) =
      fun s => (1 / 2 * Real.exp (k * s) + 1 / 2) ^ (ε / (ε - 1)) :=
    funext fun s => by rw [proposition_19_16_world_output, hk]
  constructor
  · rw [e]
    have hS : 0 < 1 / 2 * Real.exp (k * t) + 1 / 2 := by positivity
    have h1 := ((((hasDerivAt_id' t).const_mul k).exp.const_mul (1 / 2 : ℝ)).add_const
      (1 / 2 : ℝ)).rpow_const (p := ε / (ε - 1)) (Or.inl hS.ne')
    convert h1 using 1
    have e2 : (1 / 2 * Real.exp (k * t) + 1 / 2) ^ (ε / (ε - 1) - 1) =
        (1 / 2 * Real.exp (k * t) + 1 / 2) ^ (ε / (ε - 1)) / (1 / 2 * Real.exp (k * t) + 1 / 2) :=
      Real.rpow_sub_one hS.ne' _
    rw [e2, proposition_19_16_world_output, ← hk]
    have := Real.exp_pos (k * t)
    field_simp
    rw [hk]
    field_simp
  · have hk0 : 0 < k := by rw [hk]; exact mul_pos (div_pos (by linarith) (by linarith)) hη
    have hex : Tendsto (fun t => Real.exp (k * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk0)
    have h1 : Tendsto (fun t => 1 / (Real.exp (k * t) + 1)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ 1 hex).inv_tendsto_atTop.congr (fun _ => (one_div _).symm)
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul η
    rw [sub_zero, mul_one] at h2
    refine h2.congr fun t => ?_
    have := Real.exp_pos (k * t)
    field_simp
    ring

/-- World output per pair for `ε = 1` (Cobb–Douglas, `γ = 1/2`) at full specialisation. -/
noncomputable def learningByDoing_worldCD (η t : ℝ) : ℝ :=
  Real.exp (η * t) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ)

/-- Acemoglu, Proposition 19.16 (`ε = 1`), MS p. 795, corrected: world output is `e^{ηt/2}`
and grows at `η/2`. -/
theorem proposition_19_16_world_cd (η t : ℝ) :
    learningByDoing_worldCD η t = Real.exp (η / 2 * t) ∧
      HasDerivAt (learningByDoing_worldCD η) (η / 2 * learningByDoing_worldCD η t) t := by
  have e : learningByDoing_worldCD η = fun s => Real.exp (η / 2 * s) := by
    funext s
    unfold learningByDoing_worldCD
    rw [Real.one_rpow, mul_one, ← Real.exp_mul]
    ring_nf
  rw [e]
  refine ⟨rfl, ?_⟩
  have := ((hasDerivAt_id' t).const_mul (η / 2)).exp
  convert this using 1
  ring

/-- Acemoglu, Proposition 19.16, MS p. 795: **"the world economy converges to growth rate `η`"
is false for `ε = 1`**: the growth rate is `η/2` at every date (counterexample `η = 1`). -/
theorem proposition_19_16_world_growth_printed_false :
    ¬ ∀ η : ℝ, 0 < η → Tendsto (fun t => deriv (learningByDoing_worldCD η) t /
      learningByDoing_worldCD η t) atTop (𝓝 η) := by
  intro h
  have h1 := h 1 one_pos
  have e : (fun t => deriv (learningByDoing_worldCD 1) t / learningByDoing_worldCD 1 t) =
      fun _ => 1 / 2 := by
    funext t
    obtain ⟨h0, hd⟩ := proposition_19_16_world_cd 1 t
    rw [hd.deriv, h0]
    have := Real.exp_pos (1 / 2 * t)
    field_simp
  rw [e] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

/-- Acemoglu, Exercise 19.32 (3), MS p. 806: **`ε < 1`**. With `A_n ≥ 1` and `A_s ≤ A_n`, the
allocation `L¹_n = 2A_n^{ε−1}/(1+A_n^{ε−1})`, `L¹_s = 0` is a free-trade equilibrium in which the
North is indifferent between sectors (`(p¹/p²)A_n = 1`); full specialisation of the North is not
an equilibrium once `A_n > 1`. -/
theorem exercise_19_32_3 {ε An As : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hAn : 1 ≤ An)
    (hAs : 0 < As) (hAsn : As ≤ An) :
    LBDTradeEqm ε 1 An As (2 * An ^ (ε - 1) / (1 + An ^ (ε - 1))) 0 ∧
    learningByDoing_price ε (An * (2 * An ^ (ε - 1) / (1 + An ^ (ε - 1))) + 1 * (As * 0))
        ((1 - 2 * An ^ (ε - 1) / (1 + An ^ (ε - 1))) + 1 * (1 - 0)) * An = 1 ∧
    (1 < An → ¬ LBDTradeEqm ε 1 An As 1 0) := by
  have hAn0 : 0 < An := by linarith
  set u := An ^ (ε - 1) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hAn (by linarith)
  set L := 2 * u / (1 + u) with hL
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 := by rw [hL, div_le_one (by positivity)]; linarith
  have hX1 : 0 < An * L + 1 * (As * 0) := by simp only [mul_zero, add_zero]; positivity
  have hX2 : 0 < (1 - L) + 1 * (1 - 0) := by linarith
  have hratio : (An * L + 1 * (As * 0)) / ((1 - L) + 1 * (1 - 0)) = An ^ ε := by
    have hAe : An ^ ε = An * u := by
      rw [hu, ← Real.rpow_one_add' hAn0.le (by linarith)]; ring_nf
    rw [hAe, hL, div_eq_iff hX2.ne', hL]
    field_simp
    ring
  have hN := learningByDoing_price_iff hε0 hX1 hX2 hAn0
  have hS := learningByDoing_price_iff hε0 hX1 hX2 hAs
  have hpN : learningByDoing_price ε (An * L + 1 * (As * 0)) ((1 - L) + 1 * (1 - 0)) * An = 1 :=
    le_antisymm (hN.2.2 hratio.ge) (hN.1.2 hratio.le)
  refine ⟨⟨hL0.le, hL1, le_rfl, zero_le_one, hX1, hX2, fun _ => hpN.ge, fun _ => hpN.le,
    fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩, hpN, fun h1 hE => ?_⟩
  · rw [hS.2, hratio]
    exact Real.rpow_le_rpow hAs.le hAsn hε0.le
  · have h := hE.north_one one_pos
    have hX1' : 0 < An * 1 + 1 * (As * 0) := by simp only [mul_zero, add_zero, mul_one]; linarith
    have hX2' : 0 < (1 - 1) + 1 * (1 - (0 : ℝ)) := by norm_num
    rw [(learningByDoing_price_iff hε0 hX1' hX2' hAn0).1] at h
    simp only [mul_one, mul_zero, add_zero, sub_self, zero_add, sub_zero, div_one] at h
    have : An ^ ε < An ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h1 hε1
    rw [Real.rpow_one] at this
    linarith

/-- Acemoglu, Exercise 19.32 (3), MS p. 806: when `(p¹/p²)A_n = 1` and the South makes only
good 2, incomes per worker are equal (`1` in units of good 2): trade does not open an income gap
for `ε < 1`. -/
theorem exercise_19_32_3_incomes {p An As L : ℝ} (hp : p * An = 1) :
    p * An * L + (1 - L) = 1 ∧ p * As * 0 + (1 - 0) = 1 := by
  rw [hp]; constructor <;> ring

/-- Acemoglu, Exercise 19.32 (4), MS p. 806, and the claim on MS p. 795 that infant-industry
protection changes nothing: closed until `T`, then open. Along the closed paths from `1` and
`1−δ` (`ε > 1`), `A_s(T) < A_n(T)` and `A_n(T) ≥ 1`; if `A_s(T)^ε ≤ A_n(T)` the post-opening
allocation is Proposition 19.16's `(1, 0)`; **but for some `T > 0`, `A_s(T)^ε > A_n(T)` and
every free-trade equilibrium at `T` has `L¹_s > 0`**, so the outcome is not that of
Proposition 19.16 at the opening date. -/
theorem exercise_19_32_4 {ε η δ : ℝ} (hε : 1 < ε) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ T, 0 ≤ T → 1 ≤ learningByDoing_closedPath ε η 1 T ∧
      learningByDoing_closedPath ε η (1 - δ) T < learningByDoing_closedPath ε η 1 T) ∧
    (∀ T, 0 ≤ T → learningByDoing_closedPath ε η (1 - δ) T ^ ε ≤
        learningByDoing_closedPath ε η 1 T →
      ∀ Ln Ls, LBDTradeEqm ε 1 (learningByDoing_closedPath ε η 1 T)
        (learningByDoing_closedPath ε η (1 - δ) T) Ln Ls → Ln = 1 ∧ Ls = 0) ∧
    ∃ T, 0 < T ∧ learningByDoing_closedPath ε η 1 T <
        learningByDoing_closedPath ε η (1 - δ) T ^ ε ∧
      ∀ Ln Ls, LBDTradeEqm ε 1 (learningByDoing_closedPath ε η 1 T)
        (learningByDoing_closedPath ε η (1 - δ) T) Ln Ls → 0 < Ls := by
  have hε1 : 0 < ε - 1 := by linarith
  set c := (ε - 1) * Real.log (1 - δ) with hc
  have hc0 : c < 0 := mul_neg_of_pos_of_neg hε1 (Real.log_neg (by linarith) (by linarith))
  set vn : ℝ → ℝ := fun T => learningByDoing_Giso.symm
    (learningByDoing_G ((ε - 1) * Real.log 1) + (ε - 1) * η * T) with hvn
  set vs : ℝ → ℝ := fun T => learningByDoing_Giso.symm
    (learningByDoing_G c + (ε - 1) * η * T) with hvs
  have hGvn : ∀ T, learningByDoing_G (vn T) = learningByDoing_G 0 + (ε - 1) * η * T := by
    intro T
    simp only [hvn, Real.log_one, mul_zero]
    rw [← learningByDoing_Giso_apply, OrderIso.apply_symm_apply]
  have hGvs : ∀ T, learningByDoing_G (vs T) = learningByDoing_G c + (ε - 1) * η * T := by
    intro T
    simp only [hvs]
    rw [← learningByDoing_Giso_apply, OrderIso.apply_symm_apply]
  have hPn : ∀ T, learningByDoing_closedPath ε η 1 T = Real.exp (vn T / (ε - 1)) := fun T => rfl
  have hPs : ∀ T, learningByDoing_closedPath ε η (1 - δ) T = Real.exp (vs T / (ε - 1)) :=
    fun T => rfl
  have hvn0 : ∀ T, 0 ≤ T → 0 ≤ vn T := by
    intro T hT
    have : learningByDoing_G 0 ≤ learningByDoing_G (vn T) := by
      rw [hGvn]; nlinarith [mul_pos hε1 hη]
    exact learningByDoing_G_strictMono.le_iff_le.1 this
  have hvsn : ∀ T, vs T < vn T := by
    intro T
    apply learningByDoing_G_strictMono.lt_iff_lt.1
    rw [hGvn, hGvs]
    linarith [learningByDoing_G_strictMono hc0]
  have hAn1 : ∀ T, 0 ≤ T → 1 ≤ learningByDoing_closedPath ε η 1 T := fun T hT => by
    rw [hPn]; exact Real.one_le_exp (div_nonneg (hvn0 T hT) hε1.le)
  have hlt : ∀ T, learningByDoing_closedPath ε η (1 - δ) T < learningByDoing_closedPath ε η 1 T :=
    fun T => by
      rw [hPn, hPs]
      exact Real.exp_lt_exp.2 (div_lt_div_of_pos_right (hvsn T) hε1)
  refine ⟨fun T hT => ⟨hAn1 T hT, hlt T⟩, fun T hT hcond Ln Ls hE =>
    (learningByDoing_trade_static hε.le le_rfl (hAn1 T hT) (by rw [hPs]; positivity) (hlt T)
      (by rw [one_mul]; exact hcond)).2 Ln Ls hE, ?_⟩
  set D := learningByDoing_G 0 - learningByDoing_G c with hD
  set T := |D + 1 - (ε - 1) * learningByDoing_G c| / ((ε - 1) ^ 2 * η) + 1 with hT
  have hT0 : 0 < T := by positivity
  have hkey : vn T < ε * vs T := by
    have h1 : vn T - vs T < D + 1 := by
      have e : vn T - vs T = D + Real.exp (-vn T) - Real.exp (-vs T) := by
        have h1 := hGvn T
        have h2 := hGvs T
        unfold learningByDoing_G at h1 h2
        rw [hD]
        unfold learningByDoing_G
        linarith
      have : Real.exp (-vn T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hvn0 T hT0.le])
      linarith [Real.exp_pos (-vs T)]
    have h2 : learningByDoing_G c + (ε - 1) * η * T ≤ vs T := by
      rw [← hGvs]; exact learningByDoing_G_le _
    have h3 : D + 1 ≤ (ε - 1) * (learningByDoing_G c + (ε - 1) * η * T) := by
      have habs := le_abs_self (D + 1 - (ε - 1) * learningByDoing_G c)
      have hpos : 0 < (ε - 1) ^ 2 * η := by positivity
      have : (ε - 1) ^ 2 * η * T =
          |D + 1 - (ε - 1) * learningByDoing_G c| + (ε - 1) ^ 2 * η := by
        rw [hT]; field_simp
      nlinarith
    nlinarith
  have hcond : learningByDoing_closedPath ε η 1 T <
      1 * learningByDoing_closedPath ε η (1 - δ) T ^ ε := by
    rw [one_mul, hPn, hPs, ← Real.exp_mul]
    apply Real.exp_lt_exp.2
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hε1]
    linarith
  refine ⟨T, hT0, by simpa using hcond, fun Ln Ls hE => ?_⟩
  exact learningByDoing_south_learns hε.le le_rfl (hAn1 T hT0.le) (by rw [hPs]; positivity)
    hcond hE

/-- Acemoglu, Exercise 19.33 (1), MS p. 806, **corrected**: with a South `λ ≥ 1` times as large
and `t = 0` productivities `1`, `1−δ`: if `λ(1−δ)^ε > 1`, every free-trade equilibrium has some
Southern workers in sector 1 (so there is learning in the South); if `λ(1−δ)^ε ≤ 1`, full
specialisation `(1, 0)` is the unique equilibrium. -/
theorem exercise_19_33_1 {ε lam δ : ℝ} (hε : 1 ≤ ε) (hlam : 1 ≤ lam) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    (1 < lam * (1 - δ) ^ ε → ∀ Ln Ls, LBDTradeEqm ε lam 1 (1 - δ) Ln Ls → 0 < Ls) ∧
    (lam * (1 - δ) ^ ε ≤ 1 → LBDTradeEqm ε lam 1 (1 - δ) 1 0 ∧
      ∀ Ln Ls, LBDTradeEqm ε lam 1 (1 - δ) Ln Ls → Ln = 1 ∧ Ls = 0) := by
  constructor
  · intro h Ln Ls hE
    exact learningByDoing_south_learns hε hlam le_rfl (by linarith) h hE
  · intro h
    exact learningByDoing_trade_static hε hlam le_rfl (by linarith) (by linarith) h

/-- Acemoglu, Exercise 19.33 (1), MS p. 806: **"if the South is bigger, not all Southern workers
work in sector 2" is false without a size condition**: at `ε = 2`, `λ = 2`, `δ = 1/2`,
`λ(1−δ)^ε = 1/2 ≤ 1`, and full specialisation is an equilibrium. -/
theorem exercise_19_33_1_printed_false :
    ¬ ∀ ε lam δ : ℝ, 1 < ε → 1 < lam → 0 < δ → δ < 1 →
      ∀ Ln Ls, LBDTradeEqm ε lam 1 (1 - δ) Ln Ls → 0 < Ls := by
  intro h
  have hc : (2 : ℝ) * (1 - 1 / 2) ^ (2 : ℝ) ≤ 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hE := ((exercise_19_33_1 (ε := 2) (lam := 2) (δ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 hc).1
  have := h 2 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0 hE
  exact lt_irrefl 0 this

/-- Acemoglu, Exercise 19.33, MS p. 806: with the North fully in sector 1 and the South interior,
Southern indifference holds iff `L¹_s = (λA_s^ε − A_n)/(λ(A_s^ε + A_s))`. -/
theorem exercise_19_33_share {ε lam An As Ls : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hAn : 0 < An) (hAs : 0 < As) (hLs0 : 0 ≤ Ls) (hLs1 : Ls < 1) :
    learningByDoing_price ε (An * 1 + lam * (As * Ls)) ((1 - 1) + lam * (1 - Ls)) * As = 1 ↔
      Ls = (lam * As ^ ε - An) / (lam * (As ^ ε + As)) := by
  have hX1 : 0 < An * 1 + lam * (As * Ls) := by positivity
  have hX2 : 0 < (1 - 1) + lam * (1 - Ls) := by
    have : 0 < 1 - Ls := by linarith
    simp only [sub_self, zero_add]; positivity
  have hiff := learningByDoing_price_iff hε hX1 hX2 hAs
  have hp : 0 < As ^ ε := by positivity
  have key : learningByDoing_price ε (An * 1 + lam * (As * Ls)) ((1 - 1) + lam * (1 - Ls)) * As
      = 1 ↔ (An * 1 + lam * (As * Ls)) / ((1 - 1) + lam * (1 - Ls)) = As ^ ε :=
    ⟨fun h => le_antisymm (hiff.1.1 h.ge) (hiff.2.1 h.le),
      fun h => le_antisymm (hiff.2.2 h.ge) (hiff.1.2 h.le)⟩
  rw [key, div_eq_iff hX2.ne', eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

end LearningByDoing

end Acemoglu.TradeAndGrowth

set_option linter.style.longLine false
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_scale_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_level_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.equation_19_4
#print axioms Acemoglu.TradeAndGrowth.equation_19_2
#print axioms Acemoglu.TradeAndGrowth.equation_19_6
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_tangent
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_firm_iff
#print axioms Acemoglu.TradeAndGrowth.proposition_19_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_1
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_const_of_deriv_zero
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_eq_of_const_tendsto
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.mk
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.rcont
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.kpos
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.firm
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.capital
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.assets
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.cpos
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.ccont
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.euler
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.npg
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.tvc
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.clear
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Equilibrium.init
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_Stationary
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_nfa_zero
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_concave
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_discount_const
#print axioms Acemoglu.TradeAndGrowth.proposition_19_2
#print axioms Acemoglu.TradeAndGrowth.proposition_19_2_exists
#print axioms Acemoglu.TradeAndGrowth.proposition_19_2_printed_false
#print axioms Acemoglu.TradeAndGrowth.proposition_19_2_printed_false_instance
#print axioms Acemoglu.TradeAndGrowth.proposition_19_2_needs_solvency
#print axioms Acemoglu.TradeAndGrowth.exercise_19_2
#print axioms Acemoglu.TradeAndGrowth.proposition_19_4
#print axioms Acemoglu.TradeAndGrowth.proposition_19_4_needs_zero_assets
#print axioms Acemoglu.TradeAndGrowth.exercise_19_7
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_forced_upper
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_forced_limit
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_average
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_average_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_marginal_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_household
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_common
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_world
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_euler_ratio
#print axioms Acemoglu.TradeAndGrowth.proposition_19_3
#print axioms Acemoglu.TradeAndGrowth.proposition_19_3_instance
#print axioms Acemoglu.TradeAndGrowth.proposition_19_3_instance_cobbDouglas
#print axioms Acemoglu.TradeAndGrowth.exercise_19_3_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_3_2
#print axioms Acemoglu.TradeAndGrowth.exercise_19_3_4
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_initial_capital
#print axioms Acemoglu.TradeAndGrowth.corollary_19_1
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_stationary_rate
#print axioms Acemoglu.TradeAndGrowth.exercise_19_2_heterogeneous_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_2_heterogeneous_2
#print axioms Acemoglu.TradeAndGrowth.exercise_19_2_heterogeneous_3
#print axioms Acemoglu.TradeAndGrowth.exercise_19_2_heterogeneous_3_printed_false
#print axioms Acemoglu.TradeAndGrowth.exercise_19_4_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_4_2
#print axioms Acemoglu.TradeAndGrowth.exercise_19_6
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_humanWealth
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_discount_decay
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_integrableOn_Ioi
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_integral_Ioi_pos
#print axioms Acemoglu.TradeAndGrowth.proposition_19_3_exists
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_wage_pos
#print axioms Acemoglu.TradeAndGrowth.capitalFlows_humanWealth_nonneg
#print axioms Acemoglu.TradeAndGrowth.proposition_19_3_exists_of_pos
#print axioms Acemoglu.TradeAndGrowth.proposition_19_3_existsUnique
#print axioms Acemoglu.TradeAndGrowth.proposition_19_3_needs_solvency
#print axioms Acemoglu.TradeAndGrowth.proposition_19_3_exists_iff
#print axioms Acemoglu.TradeAndGrowth.proposition_19_3_exists_cobbDouglas
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_conditional_fpe
#print axioms Acemoglu.TradeAndGrowth.equation_19_15
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_wage_pos
#print axioms Acemoglu.TradeAndGrowth.proposition_19_5_ratio
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.mk
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.pcont
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.kpos
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.xKpos
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.xLpos
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.focK
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.focL
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.trade
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.capital
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.cpos
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.ccont
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.euler
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.tvc
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.clearL
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Equilibrium.clearK
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_Stationary
#print axioms Acemoglu.TradeAndGrowth.proposition_19_5
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_budget
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_household
#print axioms Acemoglu.TradeAndGrowth.proposition_19_6
#print axioms Acemoglu.TradeAndGrowth.proposition_19_6_printed_false
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_stationary_price
#print axioms Acemoglu.TradeAndGrowth.proposition_19_7
#print axioms Acemoglu.TradeAndGrowth.proposition_19_7_exists
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_perA
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_rpow_scale
#print axioms Acemoglu.TradeAndGrowth.heckscherOhlin_world
#print axioms Acemoglu.TradeAndGrowth.proposition_19_8
#print axioms Acemoglu.TradeAndGrowth.proposition_19_9
#print axioms Acemoglu.TradeAndGrowth.proposition_19_9_medium_run
#print axioms Acemoglu.TradeAndGrowth.proposition_19_9_printed_false
#print axioms Acemoglu.TradeAndGrowth.exercise_19_8
#print axioms Acemoglu.TradeAndGrowth.exercise_19_9
#print axioms Acemoglu.TradeAndGrowth.exercise_19_10_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_10_2
#print axioms Acemoglu.TradeAndGrowth.armington_ratio_ode
#print axioms Acemoglu.TradeAndGrowth.armington_wealth_ratio_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.equation_19_30
#print axioms Acemoglu.TradeAndGrowth.exercise_19_12_budget
#print axioms Acemoglu.TradeAndGrowth.exercise_19_12_costate
#print axioms Acemoglu.TradeAndGrowth.exercise_19_12_euler_of_costate
#print axioms Acemoglu.TradeAndGrowth.exercise_19_12_tvc
#print axioms Acemoglu.TradeAndGrowth.exercise_19_12
#print axioms Acemoglu.TradeAndGrowth.equation_19_30_optimal
#print axioms Acemoglu.TradeAndGrowth.armington_total_wealth_ratio_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.equation_19_42
#print axioms Acemoglu.TradeAndGrowth.exercise_19_16
#print axioms Acemoglu.TradeAndGrowth.armington_human_wealth
#print axioms Acemoglu.TradeAndGrowth.equation_19_44
#print axioms Acemoglu.TradeAndGrowth.armington_return_investment_units
#print axioms Acemoglu.TradeAndGrowth.armington_general_capital_growth
#print axioms Acemoglu.TradeAndGrowth.armingtonChi
#print axioms Acemoglu.TradeAndGrowth.armingtonChi_pos
#print axioms Acemoglu.TradeAndGrowth.armington_div_rpow
#print axioms Acemoglu.TradeAndGrowth.exercise_19_11
#print axioms Acemoglu.TradeAndGrowth.exercise_19_11_investment
#print axioms Acemoglu.TradeAndGrowth.equation_19_32
#print axioms Acemoglu.TradeAndGrowth.armington_ces_two_country
#print axioms Acemoglu.TradeAndGrowth.exercise_19_11_ces
#print axioms Acemoglu.TradeAndGrowth.equation_19_31
#print axioms Acemoglu.TradeAndGrowth.exercise_19_13_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_13_2
#print axioms Acemoglu.TradeAndGrowth.armington_cobbDouglas3_cost
#print axioms Acemoglu.TradeAndGrowth.equation_19_41
#print axioms Acemoglu.TradeAndGrowth.armington_consumption_technology_printed
#print axioms Acemoglu.TradeAndGrowth.armington_consumption_technology_printed_false
#print axioms Acemoglu.TradeAndGrowth.armington_relative_investment_price
#print axioms Acemoglu.TradeAndGrowth.ArmingtonWorld
#print axioms Acemoglu.TradeAndGrowth.ArmingtonWorld.mk
#print axioms Acemoglu.TradeAndGrowth.ArmingtonWorld.K_pos
#print axioms Acemoglu.TradeAndGrowth.ArmingtonWorld.r_pos
#print axioms Acemoglu.TradeAndGrowth.ArmingtonWorld.law
#print axioms Acemoglu.TradeAndGrowth.ArmingtonWorld.trade
#print axioms Acemoglu.TradeAndGrowth.armingtonAKGrowth
#print axioms Acemoglu.TradeAndGrowth.armingtonF
#print axioms Acemoglu.TradeAndGrowth.armingtonSteadyRate
#print axioms Acemoglu.TradeAndGrowth.armington_exp_solution
#print axioms Acemoglu.TradeAndGrowth.armington_world_income_pos
#print axioms Acemoglu.TradeAndGrowth.armington_world_normalisation
#print axioms Acemoglu.TradeAndGrowth.armington_steady_state_characterisation
#print axioms Acemoglu.TradeAndGrowth.armington_steady_state_path
#print axioms Acemoglu.TradeAndGrowth.armingtonF_strictAntiOn
#print axioms Acemoglu.TradeAndGrowth.armingtonF_continuousOn
#print axioms Acemoglu.TradeAndGrowth.armingtonF_root_exists
#print axioms Acemoglu.TradeAndGrowth.equation_19_37
#print axioms Acemoglu.TradeAndGrowth.equation_19_38
#print axioms Acemoglu.TradeAndGrowth.armington_steady_rate_growth
#print axioms Acemoglu.TradeAndGrowth.armington_steady_rate_share
#print axioms Acemoglu.TradeAndGrowth.equation_19_36
#print axioms Acemoglu.TradeAndGrowth.equation_19_39
#print axioms Acemoglu.TradeAndGrowth.armington_ak_steady_state_path
#print axioms Acemoglu.TradeAndGrowth.armington_ak_steady_state_characterisation
#print axioms Acemoglu.TradeAndGrowth.proposition_19_10
#print axioms Acemoglu.TradeAndGrowth.exercise_19_15_1
#print axioms Acemoglu.TradeAndGrowth.equation_19_40
#print axioms Acemoglu.TradeAndGrowth.exercise_19_15_3
#print axioms Acemoglu.TradeAndGrowth.armingtonGeneralIncome
#print axioms Acemoglu.TradeAndGrowth.armington_general_wage
#print axioms Acemoglu.TradeAndGrowth.equation_19_46
#print axioms Acemoglu.TradeAndGrowth.equation_19_46_printed
#print axioms Acemoglu.TradeAndGrowth.equation_19_46_printed_false
#print axioms Acemoglu.TradeAndGrowth.proposition_19_11
#print axioms Acemoglu.TradeAndGrowth.exercise_19_17
#print axioms Acemoglu.TradeAndGrowth.proposition_19_12
#print axioms Acemoglu.TradeAndGrowth.exercise_19_18
#print axioms Acemoglu.TradeAndGrowth.armington_deriv_zero_of_eventually_const
#print axioms Acemoglu.TradeAndGrowth.armington_trade_rpow
#print axioms Acemoglu.TradeAndGrowth.armington_log_derivative_identities
#print axioms Acemoglu.TradeAndGrowth.armington_world_growth_weighted
#print axioms Acemoglu.TradeAndGrowth.armington_lyapunov_term
#print axioms Acemoglu.TradeAndGrowth.exercise_19_14_lyapunov
#print axioms Acemoglu.TradeAndGrowth.armington_lyapunov_lower_bound
#print axioms Acemoglu.TradeAndGrowth.armington_growth_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.armington_rpow_tau_lower
#print axioms Acemoglu.TradeAndGrowth.armington_gap_decay
#print axioms Acemoglu.TradeAndGrowth.armington_gap_tendsto
#print axioms Acemoglu.TradeAndGrowth.armington_two_gap_algebra
#print axioms Acemoglu.TradeAndGrowth.armington_two_bracket
#print axioms Acemoglu.TradeAndGrowth.armingtonGlobalStability
#print axioms Acemoglu.TradeAndGrowth.armington_global_stability_two
#print axioms Acemoglu.TradeAndGrowth.proposition_19_10_stability_two
#print axioms Acemoglu.TradeAndGrowth.exercise_19_14_two
#print axioms Acemoglu.TradeAndGrowth.armington_general_income_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.armington_general_log_derivative_identities
#print axioms Acemoglu.TradeAndGrowth.armington_general_two_gap_algebra
#print axioms Acemoglu.TradeAndGrowth.armingtonGeneralGlobalStability
#print axioms Acemoglu.TradeAndGrowth.armington_general_global_stability_two
#print axioms Acemoglu.TradeAndGrowth.exercise_19_18_stability_two
#print axioms Acemoglu.TradeAndGrowth.armington_consensus_max_rate
#print axioms Acemoglu.TradeAndGrowth.armington_max_barrier
#print axioms Acemoglu.TradeAndGrowth.armington_growth_bracket
#print axioms Acemoglu.TradeAndGrowth.armington_share_lower
#print axioms Acemoglu.TradeAndGrowth.armington_rate_tendsto_of_growth
#print axioms Acemoglu.TradeAndGrowth.armington_consensus_convergence
#print axioms Acemoglu.TradeAndGrowth.armington_global_stability
#print axioms Acemoglu.TradeAndGrowth.proposition_19_10_stability
#print axioms Acemoglu.TradeAndGrowth.exercise_19_14
#print axioms Acemoglu.TradeAndGrowth.armington_global_stability_zero_false
#print axioms Acemoglu.TradeAndGrowth.armington_general_global_stability
#print axioms Acemoglu.TradeAndGrowth.proposition_19_12_stability
#print axioms Acemoglu.TradeAndGrowth.exercise_19_18_stability
#print axioms Acemoglu.TradeAndGrowth.armington_exponent_lt
#print axioms Acemoglu.TradeAndGrowth.exercise_19_19_4
#print axioms Acemoglu.TradeAndGrowth.exercise_19_19_4_lower
#print axioms Acemoglu.TradeAndGrowth.armington_two_rpow_inv
#print axioms Acemoglu.TradeAndGrowth.exercise_19_19_1
#print axioms Acemoglu.TradeAndGrowth.armington_consumption_from_capital
#print axioms Acemoglu.TradeAndGrowth.armington_symmetric_world_path
#print axioms Acemoglu.TradeAndGrowth.exercise_19_19_2_printed_false
#print axioms Acemoglu.TradeAndGrowth.exercise_19_20_law
#print axioms Acemoglu.TradeAndGrowth.exercise_19_20
#print axioms Acemoglu.TradeAndGrowth.exercise_19_20_printed
#print axioms Acemoglu.TradeAndGrowth.exercise_19_20_printed_false
#print axioms Acemoglu.TradeAndGrowth.armingtonF_strictMonoOn
#print axioms Acemoglu.TradeAndGrowth.exercise_19_21
#print axioms Acemoglu.TradeAndGrowth.exercise_19_22_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_23_2_profit
#print axioms Acemoglu.TradeAndGrowth.exercise_19_23_2_labour
#print axioms Acemoglu.TradeAndGrowth.exercise_19_23_3
#print axioms Acemoglu.TradeAndGrowth.productCycle_rpow_neg_eq_iff
#print axioms Acemoglu.TradeAndGrowth.productCycle_ces
#print axioms Acemoglu.TradeAndGrowth.equation_19_49
#print axioms Acemoglu.TradeAndGrowth.productCycle_omega
#print axioms Acemoglu.TradeAndGrowth.productCycle_phi
#print axioms Acemoglu.TradeAndGrowth.ProductCycleEqm
#print axioms Acemoglu.TradeAndGrowth.ProductCycleEqm.mk
#print axioms Acemoglu.TradeAndGrowth.ProductCycleEqm.ws_pos
#print axioms Acemoglu.TradeAndGrowth.ProductCycleEqm.wage_order
#print axioms Acemoglu.TradeAndGrowth.ProductCycleEqm.share_pos
#print axioms Acemoglu.TradeAndGrowth.ProductCycleEqm.share_le
#print axioms Acemoglu.TradeAndGrowth.ProductCycleEqm.equalize
#print axioms Acemoglu.TradeAndGrowth.ProductCycleEqm.demand
#print axioms Acemoglu.TradeAndGrowth.productCycle_omega_lt_one_iff
#print axioms Acemoglu.TradeAndGrowth.productCycle_phi_spec
#print axioms Acemoglu.TradeAndGrowth.productCycle_phi_lt_one_iff
#print axioms Acemoglu.TradeAndGrowth.productCycle_static
#print axioms Acemoglu.TradeAndGrowth.equation_19_51
#print axioms Acemoglu.TradeAndGrowth.productCycle_exists
#print axioms Acemoglu.TradeAndGrowth.productCycle_figure_19_1
#print axioms Acemoglu.TradeAndGrowth.productCycle_const_ode
#print axioms Acemoglu.TradeAndGrowth.productCycle_share_path
#print axioms Acemoglu.TradeAndGrowth.equation_19_52
#print axioms Acemoglu.TradeAndGrowth.productCycle_imitation_ode_printed_false
#print axioms Acemoglu.TradeAndGrowth.equation_19_53
#print axioms Acemoglu.TradeAndGrowth.productCycle_monopoly_price
#print axioms Acemoglu.TradeAndGrowth.exercise_19_23_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_24_gap
#print axioms Acemoglu.TradeAndGrowth.productCycle_gap_mono_eta
#print axioms Acemoglu.TradeAndGrowth.productCycle_priceIndex
#print axioms Acemoglu.TradeAndGrowth.productCycle_priceIndex_eq
#print axioms Acemoglu.TradeAndGrowth.productCycle_real_wages
#print axioms Acemoglu.TradeAndGrowth.exercise_19_24_north_income
#print axioms Acemoglu.TradeAndGrowth.exercise_19_24_north_deriv
#print axioms Acemoglu.TradeAndGrowth.exercise_19_24_north_worse_off
#print axioms Acemoglu.TradeAndGrowth.exercise_19_25_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_25_3
#print axioms Acemoglu.TradeAndGrowth.exercise_19_26_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_26_2
#print axioms Acemoglu.TradeAndGrowth.exercise_19_26_3
#print axioms Acemoglu.TradeAndGrowth.tradeInnovation_condition
#print axioms Acemoglu.TradeAndGrowth.tradeInnovation_condition_iff
#print axioms Acemoglu.TradeAndGrowth.tradeInnovation_world_demand
#print axioms Acemoglu.TradeAndGrowth.tradeInnovation_world_output
#print axioms Acemoglu.TradeAndGrowth.proposition_19_13
#print axioms Acemoglu.TradeAndGrowth.proposition_19_14
#print axioms Acemoglu.TradeAndGrowth.proposition_19_14_tvc
#print axioms Acemoglu.TradeAndGrowth.tradeInnovation_spillover_bgp
#print axioms Acemoglu.TradeAndGrowth.tradeInnovation_entry_iff
#print axioms Acemoglu.TradeAndGrowth.exercise_19_29_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_29_1_growth
#print axioms Acemoglu.TradeAndGrowth.exercise_19_29_2
#print axioms Acemoglu.TradeAndGrowth.exercise_19_30_growth
#print axioms Acemoglu.TradeAndGrowth.exercise_19_30_level
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_L1
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_relative_price
#print axioms Acemoglu.TradeAndGrowth.equation_19_59
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_L1_mem
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_L1_one
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_L1_lt_half
#print axioms Acemoglu.TradeAndGrowth.proposition_19_15_initial_printed_false
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_L1_strictMono
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_L1_tendsto
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_G
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_G_strictMono
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_G_continuous
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_G_le
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_G_surjective
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_G_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_Giso
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_Giso_apply
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_Ginv_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_L1_exp
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_closedPath
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_closedPath_spec
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_closed_invariant
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_closed_unique
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_closedOutput
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_closed_output
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_closedPath_L1
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_closedOutput_hasDerivAt
#print axioms Acemoglu.TradeAndGrowth.proposition_19_15
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_cd_allocation
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_cdOutput
#print axioms Acemoglu.TradeAndGrowth.proposition_19_15_cobb_douglas
#print axioms Acemoglu.TradeAndGrowth.proposition_19_15_cobb_douglas_printed_false
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_price
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.mk
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.ln_nonneg
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.ln_le
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.ls_nonneg
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.ls_le
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.x1_pos
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.x2_pos
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.north_one
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.north_two
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.south_one
#print axioms Acemoglu.TradeAndGrowth.LBDTradeEqm.south_two
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_price_iff
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_north_specialises
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_trade_static
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_south_learns
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_mono_of_deriv
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_stays_below
#print axioms Acemoglu.TradeAndGrowth.proposition_19_16
#print axioms Acemoglu.TradeAndGrowth.proposition_19_16_exists
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_world_price_printed_false
#print axioms Acemoglu.TradeAndGrowth.proposition_19_16_income
#print axioms Acemoglu.TradeAndGrowth.proposition_19_16_divergence
#print axioms Acemoglu.TradeAndGrowth.proposition_19_16_cobb_douglas
#print axioms Acemoglu.TradeAndGrowth.proposition_19_16_world_output
#print axioms Acemoglu.TradeAndGrowth.proposition_19_16_world_growth
#print axioms Acemoglu.TradeAndGrowth.learningByDoing_worldCD
#print axioms Acemoglu.TradeAndGrowth.proposition_19_16_world_cd
#print axioms Acemoglu.TradeAndGrowth.proposition_19_16_world_growth_printed_false
#print axioms Acemoglu.TradeAndGrowth.exercise_19_32_3
#print axioms Acemoglu.TradeAndGrowth.exercise_19_32_3_incomes
#print axioms Acemoglu.TradeAndGrowth.exercise_19_32_4
#print axioms Acemoglu.TradeAndGrowth.exercise_19_33_1
#print axioms Acemoglu.TradeAndGrowth.exercise_19_33_1_printed_false
#print axioms Acemoglu.TradeAndGrowth.exercise_19_33_share
