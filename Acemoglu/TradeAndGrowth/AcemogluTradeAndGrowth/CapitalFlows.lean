/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluNeoclassicalGrowth.Detrending
import AcemogluEndogenousGrowth.AKModel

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
