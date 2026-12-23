/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTradeAndGrowth.CapitalFlows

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
