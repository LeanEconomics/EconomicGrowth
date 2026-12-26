/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.Shell
import AcemogluOverlappingGenerations.Canonical

/-!
# Exercises 9.2–9.4 and 9.7 (Acemoglu §§9.1–9.3)

Acemoglu, *Introduction to Modern Economic Growth*, Exercises 9.2–9.4 and 9.7, MS pp. 377–378.

* **Exercise 9.2** (Shell economy with `u(c_j) + βu(c_{j+1})`): (1) the equilibrium notion
  (`IsShellEquilibriumU` with `shellBetaUtility`); (2) every equilibrium allocation is no trade
  (`exercise_9_2_noTrade`) and no trade is an equilibrium iff no household gains by selling `c`
  of its good's worth on the budget line (`exercise_9_2_prices`). With `u(c) = c` this holds iff
  `p_{j+1} ≥ βp_j` (`exercise_9_2_linear`), e.g. `p_j = β^j`, whose sum is finite
  (`exercise_9_2_linear_example`); with `u = √` (infinite marginal utility at 0) there is no
  competitive equilibrium at all (`exercise_9_2_sqrt_no_equilibrium`).
* **Exercise 9.3** (`δ < 1`): `R = 1 − δ + f′(k)` (`exercise_9_3_rate`); the law of motion is
  (9.8) with that `R` (`exercise_9_3`, Miao's `OPIsDiamondEqmDep`); with log utility it is the
  same law for every `δ` (`exercise_9_3_log`); with CRRA utility and `f = k^α` the steady state is
  still unique for every `δ ≤ 1` (`exercise_9_3_crra_unique`, from LeanEconomics'
  `diamondRatio_strictAntiOn`).
* **Exercise 9.4**: saving increases with the wage (`exercise_9_4_wage`); it increases with `R`
  when `c ↦ cu′(c)` is strictly increasing (relative risk aversion below one)
  (`exercise_9_4_rate`), e.g. CRRA with `θ < 1` (`exercise_9_4_crra`).
* **Exercise 9.7**: with log utility and a general neoclassical technology, multiple steady
  states are possible: `f(k) = 24k/(1 + k) + √k/2` is strictly increasing and strictly concave
  with `f(0) = 0` and both Inada conditions (`exercise_9_7_technology`), and with `β = 1/2`,
  `n = 0` the canonical economy has three steady states (`exercise_9_7`).

Not formalised: Exercise 9.2 (3)–(4) (characterising all Pareto optima and their
decentralisation; open-ended).
-/

namespace Acemoglu.OverlappingGenerations

open Set Filter Topology Miao.OverlappingGenerations

/-! ### Exercise 9.2 -/

/-- Acemoglu, Exercise 9.2, MS p. 377: household `i` has utility `u(c_i) + βu(c_{i+1})`. -/
noncomputable def shellBetaUtility (u : ℝ → ℝ) (β : ℝ) (i : ℕ) (y : ℕ → ℝ) : ℝ :=
  u (y i) + β * u (y (i + 1))

/-- Acemoglu, Exercise 9.2 (2): with `u` strictly increasing on `[0, ∞)` and `β ≥ 0`, every
competitive equilibrium (`IsShellEquilibriumU (shellBetaUtility u β)`) has no trade. -/
theorem exercise_9_2_noTrade {u : ℝ → ℝ} {β : ℝ} {p : ℕ → ℝ} {x : ℕ → ℕ → ℝ}
    (hu : StrictMonoOn u (Ici 0))
    (h : IsShellEquilibriumU (shellBetaUtility u β) shellEndow p x) : x = shellEndow :=
  shell_equilibrium_noTrade (fun i y z hy hz h1 h2 => by
    unfold shellBetaUtility
    rw [h2]
    have := hu (mem_Ici.2 (hy i)) (mem_Ici.2 (hz i)) h1
    linarith) h

/-- A bundle of `a` units of good `i` and `b` of good `i + 1`. -/
noncomputable def shellPair (i : ℕ) (a b : ℝ) (k : ℕ) : ℝ :=
  if k = i then a else if k = i + 1 then b else 0

theorem shellPair_self (i : ℕ) (a b : ℝ) : shellPair i a b i = a := by
  unfold shellPair; rw [ite_eq_left rfl]

theorem shellPair_succ (i : ℕ) (a b : ℝ) : shellPair i a b (i + 1) = b := by
  unfold shellPair; rw [ite_eq_right (by omega), ite_eq_left rfl]

theorem shellPair_inBudget {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) {m a b : ℝ} {i : ℕ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : p i * a + p (i + 1) * b ≤ m) : shellInBudget p m (shellPair i a b) := by
  have hnn : ∀ k, 0 ≤ shellPair i a b k := fun k => by
    unfold shellPair; split_ifs <;> linarith
  refine ⟨hnn, fun S => ?_⟩
  have h1 : ∑ k ∈ S, p k * shellPair i a b k ≤ ∑ k ∈ S ∪ {i, i + 1}, p k * shellPair i a b k :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun k _ _ => mul_nonneg (hp k).le (hnn k))
  have h2 : ∑ k ∈ S ∪ {i, i + 1}, p k * shellPair i a b k =
      ∑ k ∈ ({i, i + 1} : Finset ℕ), p k * shellPair i a b k := by
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    unfold shellPair
    rw [ite_eq_right hk.1, ite_eq_right hk.2, mul_zero]
  rw [h2, Finset.sum_pair (by omega), shellPair_self, shellPair_succ] at h1
  linarith

/-- Acemoglu, Exercise 9.2 (2): for `u` non-decreasing on `[0, ∞)`, no trade at prices
`p` is a competitive equilibrium iff for every household `i` and every sale `c ≥ 0` on its
budget line (`p_{i+1}c ≤ p_i`), `u(1 − (p_{i+1}/p_i)c) + βu(c) ≤ u(1) + βu(0)`. -/
theorem exercise_9_2_prices {u : ℝ → ℝ} {β : ℝ} {p : ℕ → ℝ} (hu : MonotoneOn u (Ici 0))
    (hp : ∀ j, 0 < p j) (hp0 : p 0 = 1) :
    IsShellEquilibriumU (shellBetaUtility u β) shellEndow p shellEndow ↔
      ∀ i c, 0 ≤ c → p (i + 1) * c ≤ p i →
        u (1 - p (i + 1) / p i * c) + β * u c ≤ u 1 + β * u 0 := by
  have hval : ∀ i, shellBetaUtility u β i (shellEndow i) = u 1 + β * u 0 := by
    intro i; unfold shellBetaUtility shellEndow
    rw [ite_eq_left rfl, ite_eq_right (by omega)]
  constructor
  · intro h i c hc hpc
    have hpi := hp i
    have ha : 0 ≤ 1 - p (i + 1) / p i * c := by
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hpi]; exact hpc
    have hsum : p i * (1 - p (i + 1) / p i * c) + p (i + 1) * c = p i := by
      field_simp; ring
    have hb := shellPair_inBudget (i := i) (m := p i) hp ha hc hsum.le
    have := (h.2.2.1 i).2 _ (by rw [shell_income_endow]; exact hb)
    rw [hval] at this
    unfold shellBetaUtility at this
    rwa [shellPair_self, shellPair_succ] at this
  · intro h
    refine ⟨hp, hp0, fun i => ?_, fun j => ⟨1, shell_endow_hasSum j, shell_endow_hasSum j⟩⟩
    rw [shell_income_endow]
    refine ⟨shell_endow_inBudget hp i, fun y hy => ?_⟩
    rw [hval]
    have hb := shell_budget_pair hy i
    have hy0 := hy.1 i
    have hy1 := hy.1 (i + 1)
    have hpi := hp i
    have hc : p (i + 1) * y (i + 1) ≤ p i := by nlinarith
    have hle : y i ≤ 1 - p (i + 1) / p i * y (i + 1) := by
      rw [div_mul_eq_mul_div]
      have : p (i + 1) * y (i + 1) / p i ≤ 1 - y i := by
        rw [div_le_iff₀ hpi]; nlinarith
      linarith
    have hmono := hu (mem_Ici.2 hy0) (mem_Ici.2 (le_trans hy0 hle)) hle
    have := h i (y (i + 1)) hy1 hc
    unfold shellBetaUtility
    linarith

/-- Acemoglu, Exercise 9.2 (2) with linear utility `u(c) = c`: no trade is an equilibrium iff
`βp_i ≤ p_{i+1}` for all `i`. -/
theorem exercise_9_2_linear {β : ℝ} {p : ℕ → ℝ} (hp : ∀ j, 0 < p j)
    (hp0 : p 0 = 1) :
    IsShellEquilibriumU (shellBetaUtility id β) shellEndow p shellEndow ↔
      ∀ i, β * p i ≤ p (i + 1) := by
  rw [exercise_9_2_prices (monotone_id.monotoneOn (Ici 0)) hp hp0]
  simp only [id]
  constructor
  · intro h i
    have hpi := hp i
    have hpi1 := hp (i + 1)
    have := h i (p i / p (i + 1)) (div_pos hpi hpi1).le (by rw [mul_div_cancel₀ _ hpi1.ne'])
    have e : p (i + 1) / p i * (p i / p (i + 1)) = 1 := by field_simp
    rw [e] at this
    have : β * (p i / p (i + 1)) ≤ 1 := by linarith
    rwa [mul_div_assoc', div_le_one hpi1] at this
  · intro h i c hc _
    have hpi := hp i
    have : β * c ≤ p (i + 1) / p i * c := by
      apply mul_le_mul_of_nonneg_right _ hc
      rw [le_div_iff₀ hpi]; exact h i
    linarith

/-- Acemoglu, Exercise 9.2: with `u(c) = c` and `0 ≤ β < 1`, `p_j = β^j` (here `β > 0`)
supports no trade, and `Σ p_j < ∞`, unlike Shell's economy. -/
theorem exercise_9_2_linear_example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsShellEquilibriumU (shellBetaUtility id β) shellEndow (fun j => β ^ j) shellEndow ∧
      Summable (fun j : ℕ => β ^ j) := by
  refine ⟨(exercise_9_2_linear (fun j => pow_pos hβ0 j) (pow_zero β)).2
    (fun i => by rw [pow_succ]; ring_nf; exact le_rfl), summable_geometric_of_lt_one hβ0.le hβ1⟩

/-- Acemoglu, Exercise 9.2 (2) with `u = √` (infinite marginal utility at zero) and
`0 < β < 1`: no competitive equilibrium exists. Every equilibrium would have no trade
(`exercise_9_2_noTrade`), but household 0 gains by selling `c = t²` of good 0's worth,
`t = β/(q + β)`, `q = p₁/p₀`. -/
theorem exercise_9_2_sqrt_no_equilibrium {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ ∃ p x, IsShellEquilibriumU (shellBetaUtility Real.sqrt β) shellEndow p x := by
  rintro ⟨p, x, h⟩
  have hx := exercise_9_2_noTrade (fun a ha b _ hab => Real.sqrt_lt_sqrt ha hab) h
  subst hx
  have hp := h.1
  have hp0 := h.2.1
  have hc := (exercise_9_2_prices (fun a _ b _ hab => Real.sqrt_le_sqrt hab) hp hp0).1 h
  set q := p 1 / p 0 with hq
  have hq0 : 0 < q := div_pos (hp 1) (hp 0)
  set t := β / (q + β) with ht
  have ht0 : 0 < t := div_pos hβ0 (by linarith)
  have hqt : q * t < β := by
    rw [ht, mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hqt2 : q * t ^ 2 ≤ 1 := by
    have : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
    nlinarith
  have hsale : p 1 * t ^ 2 ≤ p 0 := by
    have : q * t ^ 2 * p 0 ≤ p 0 := by nlinarith [hp 0]
    rw [hq] at this
    have e : p 1 / p 0 * t ^ 2 * p 0 = p 1 * t ^ 2 := by field_simp
    linarith
  have := hc 0 (t ^ 2) (by positivity) hsale
  rw [← hq, Real.sqrt_one, Real.sqrt_zero, mul_zero, add_zero,
    Real.sqrt_sq ht0.le] at this
  have hx0 : 0 ≤ 1 - q * t ^ 2 := by linarith
  have hsq : 1 - q * t ^ 2 ≤ Real.sqrt (1 - q * t ^ 2) := by
    rw [Real.le_sqrt hx0 hx0]
    nlinarith [mul_nonneg hx0 (by positivity : (0 : ℝ) ≤ q * t ^ 2)]
  nlinarith

/-! ### Exercise 9.3 -/

/-- Acemoglu, Exercise 9.3, MS p. 377: with depreciation `δ` the rental rate is `f′(k)` and the
gross return to saving is `R = 1 − δ + f′(k)` (Miao's `ex_16_6_rate`). -/
theorem exercise_9_3_rate {f fp : ℝ → ℝ} {K L ρ δ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hf : HasDerivAt f (fp (K / L)) (K / L))
    (hmax : ∀ K' > 0, L * f (K' / L) - ρ * K' ≤ L * f (K / L) - ρ * K) :
    ρ = fp (K / L) ∧ 1 - δ + ρ = 1 - δ + fp (K / L) := by
  have h := ex_16_6_rate (δ := δ) hK hL hf hmax
  exact ⟨h.1, by rw [h.1]⟩

/-- The law of motion (9.8) with depreciation `δ`:
`k(t + 1) = s(w(k(t)), 1 − δ + f′(k(t + 1)))/(1 + n)`. -/
def IsDiamondPathDep (s : ℝ → ℝ → ℝ) (f fp : ℝ → ℝ) (n δ : ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ t, 0 < k t ∧ k (t + 1) = s (f (k t) - k t * fp (k t)) (1 - δ + fp (k (t + 1))) / (1 + n)

/-- Acemoglu, Exercise 9.3: with `δ < 1` the dynamics are those of the text with
`R = 1 − δ + f′`: the law is Miao's `OPIsDiamondEqmDep` and at `δ = 1` it is (9.8). -/
theorem exercise_9_3 {s : ℝ → ℝ → ℝ} {f fp : ℝ → ℝ} {n δ : ℝ} {k : ℕ → ℝ} :
    (IsDiamondPathDep s f fp n δ k ↔ OPIsDiamondEqmDep s f fp (1 + n) δ k) ∧
      (IsDiamondPathDep s f fp n 1 k ↔ IsDiamondPath s f fp n k) := by
  constructor
  · refine forall_congr' fun t => and_congr_right fun _ => ?_
    rw [show 1 - δ + fp (k (t + 1)) = 1 + fp (k (t + 1)) - δ by ring]
    rfl
  · refine forall_congr' fun t => and_congr_right fun _ => ?_
    rw [show 1 - 1 + fp (k (t + 1)) = fp (k (t + 1)) by ring]

/-- Acemoglu, Exercise 9.3: with log utility and `f = k^α` the law
`k(t + 1) = β(1 − α)k(t)^α/((1 + n)(1 + β))` holds for every depreciation rate (Miao's
`ex_16_6_log`): the dynamics are literally those of §9.3. -/
theorem exercise_9_3_log {β α n δ : ℝ} {k : ℕ → ℝ} :
    IsDiamondPathDep (fun w _ => β * w / (1 + β)) (opCD 1 α) (opCDfp 1 α) n δ k ↔
      ∀ t, 0 < k t ∧ k (t + 1) = β * (1 - α) / ((1 + n) * (1 + β)) * k t ^ α := by
  have he : (fun w (_ : ℝ) => β * w / (1 + β)) = fun w R => opLogSaving β w 0 R := by
    funext w R; unfold opLogSaving; ring
  rw [he, exercise_9_3.1, ex_16_6_log]
  refine forall_congr' fun t => and_congr_right fun _ => ?_
  rw [mul_comm (1 + n)]

/-- Acemoglu, Exercise 9.3: with CRRA utility, `f = k^α` and any `δ ≤ 1` there is at most one
positive steady state `k = s((1 − α)k^α, 1 − δ + αk^{α−1})/(1 + n)`: `k ↦ s(·)/k` is strictly
decreasing (LeanEconomics' `diamondRatio_strictAntiOn`). -/
theorem exercise_9_3_crra_unique {β θ α n δ k₁ k₂ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ : δ ≤ 1) (hn : 0 < 1 + n) (h₁ : 0 < k₁) (h₂ : 0 < k₂)
    (e₁ : k₁ = diamondSaving β θ ((1 - α) * k₁ ^ α) (1 - δ + α * k₁ ^ (α - 1)) / (1 + n))
    (e₂ : k₂ = diamondSaving β θ ((1 - α) * k₂ ^ α) (1 - δ + α * k₂ ^ (α - 1)) / (1 + n)) :
    k₁ = k₂ := by
  have hanti := LeanEconomics.diamondRatio_strictAntiOn (γ := θ) (β := β) (A := 1) hθ hβ hα0 hα1
    one_pos hδ
  have hmap : ∀ k : ℝ, 0 < k → k = diamondSaving β θ ((1 - α) * k ^ α) (1 - δ + α * k ^ (α - 1)) /
      (1 + n) → LeanEconomics.diamondMap θ β α 1 δ k / k = 1 + n := by
    intro k hk e
    have : LeanEconomics.diamondMap θ β α 1 δ k =
        diamondSaving β θ ((1 - α) * k ^ α) (1 - δ + α * k ^ (α - 1)) := by
      rw [diamondSaving_eq_saveShare]
      unfold LeanEconomics.diamondMap LeanEconomics.grossReturn LeanEconomics.wage
      ring_nf
    rw [this, div_eq_iff hk.ne']
    rw [eq_div_iff hn.ne'] at e
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti (mem_Ioi.2 h₁) (mem_Ioi.2 h₂) h
    simp only at this
    rw [hmap k₁ h₁ e₁, hmap k₂ h₂ e₂] at this
    exact lt_irrefl _ this
  · have := hanti (mem_Ioi.2 h₂) (mem_Ioi.2 h₁) h
    simp only at this
    rw [hmap k₁ h₁ e₁, hmap k₂ h₂ e₂] at this
    exact lt_irrefl _ this

/-! ### Exercise 9.4 -/

/-- Acemoglu, Exercise 9.4, MS p. 377: saving `s(w, R)` is strictly increasing in `w`
(`equation_9_6`). -/
theorem exercise_9_4_wage {up : ℝ → ℝ} {β w w' R s s' : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hanti : StrictAntiOn up (Ioi 0)) (hww : w < w') (hs0 : 0 < s) (hsw : s < w)
    (hs0' : 0 < s') (hsw' : s' < w') (he : up (w - s) = β * R * up (R * s))
    (he' : up (w' - s') = β * R * up (R * s')) : s < s' :=
  (equation_9_6 hβ hR hanti hww hs0 hsw hs0' hsw' he he').1

/-- Acemoglu, Exercise 9.4: if `u′ > 0` is strictly decreasing and `c ↦ cu′(c)` is strictly
increasing (relative risk aversion below one), saving `s(w, R)` is strictly increasing in `R`. -/
theorem exercise_9_4_rate {up : ℝ → ℝ} {β w R R' s s' : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hRR : R < R') (hanti : StrictAntiOn up (Ioi 0)) (hpos : ∀ c, 0 < c → 0 < up c)
    (hg : StrictMonoOn (fun c => c * up c) (Ioi 0)) (hs0 : 0 < s) (hsw : s < w)
    (hs0' : 0 < s') (hsw' : s' < w) (he : up (w - s) = β * R * up (R * s))
    (he' : up (w - s') = β * R' * up (R' * s')) : s < s' := by
  by_contra hle
  push Not at hle
  have hR' : 0 < R' := by linarith
  have h1 : up (w - s') ≤ up (w - s) :=
    hanti.antitoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)
  have h2 : R' * up (R' * s') ≤ R * up (R * s) := by
    have : β * (R' * up (R' * s')) ≤ β * (R * up (R * s)) := by nlinarith
    exact le_of_mul_le_mul_left this hβ
  have hupRs := hpos (R * s) (mul_pos hR hs0)
  have h3 : R' * s' ≤ R * s := by
    by_contra h
    push Not at h
    have := hg (mem_Ioi.2 (mul_pos hR hs0)) (mem_Ioi.2 (mul_pos hR' hs0')) h
    simp only at this
    have h4 : R' * s' * up (R' * s') ≤ s' * (R * up (R * s)) := by nlinarith
    have h5 : s' * (R * up (R * s)) ≤ s * (R * up (R * s)) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    nlinarith
  have h6 : up (R * s) ≤ up (R' * s') :=
    hanti.antitoneOn (mem_Ioi.2 (mul_pos hR' hs0')) (mem_Ioi.2 (mul_pos hR hs0)) h3
  nlinarith

/-- Acemoglu, Exercise 9.4: the condition of `exercise_9_4_rate` holds for CRRA utility with
`θ < 1` (`cu′(c) = c^{1−θ}`), where saving indeed rises with `R` (`equation_9_12_mono`). -/
theorem exercise_9_4_crra {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictAntiOn (fun c : ℝ => c ^ (-θ)) (Ioi 0) ∧ (∀ c : ℝ, 0 < c → 0 < c ^ (-θ)) ∧
      StrictMonoOn (fun c : ℝ => c * c ^ (-θ)) (Ioi 0) := by
  refine ⟨fun a ha b _ hab => Real.rpow_lt_rpow_of_neg ha hab (by linarith),
    fun c hc => Real.rpow_pos_of_pos hc _, fun a ha b hb hab => ?_⟩
  have e : ∀ c : ℝ, 0 < c → c * c ^ (-θ) = c ^ (1 - θ) := fun c hc => by
    rw [Real.rpow_sub hc, Real.rpow_one, Real.rpow_neg hc.le, div_eq_mul_inv]
  simp only
  rw [e a ha, e b hb]
  exact Real.rpow_lt_rpow (le_of_lt ha) hab (by linarith)

/-! ### Exercise 9.7 -/

/-- The technology of Exercise 9.7: `f(k) = 24k/(1 + k) + √k/2` (a CES part with elasticity
1/2 plus a Cobb–Douglas part that gives the Inada conditions). -/
noncomputable def diamondEx97f (k : ℝ) : ℝ := 24 * k / (1 + k) + Real.sqrt k / 2

/-- Its derivative `f′(k) = 24/(1 + k)² + 1/(4√k)`. -/
noncomputable def diamondEx97fp (k : ℝ) : ℝ := 24 / (1 + k) ^ 2 + 1 / (4 * Real.sqrt k)

theorem diamond_ex97f_hasDerivAt {k : ℝ} (hk : 0 < k) :
    HasDerivAt diamondEx97f (diamondEx97fp k) k := by
  have h1 : HasDerivAt (fun x => 24 * x / (1 + x)) (24 / (1 + k) ^ 2) k := by
    have hn : HasDerivAt (fun x : ℝ => 24 * x) 24 k := by
      simpa using (hasDerivAt_id k).const_mul (24 : ℝ)
    have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 k := by
      simpa using (hasDerivAt_id k).const_add (1 : ℝ)
    have := hn.div hd (by linarith)
    convert this using 1
    have : (1 + k) ≠ 0 := by linarith
    field_simp; ring
  have h2 := (Real.hasDerivAt_sqrt hk.ne').div_const 2
  unfold diamondEx97f diamondEx97fp
  convert h1.add h2 using 1
  have := Real.sqrt_pos.2 hk
  field_simp; ring

/-- The wage `w(k) = f(k) − kf′(k) = 24k²/(1 + k)² + √k/4`. -/
theorem diamond_ex97_wage {k : ℝ} (hk : 0 < k) :
    diamondEx97f k - k * diamondEx97fp k = 24 * k ^ 2 / (1 + k) ^ 2 + Real.sqrt k / 4 := by
  have hs := Real.sqrt_pos.2 hk
  have hss := Real.mul_self_sqrt hk.le
  unfold diamondEx97f diamondEx97fp
  have : (1 + k) ≠ 0 := by linarith
  field_simp
  nlinarith [hss]

/-- Acemoglu, Exercise 9.7: `f(k) = 24k/(1 + k) + √k/2` is a neoclassical technology in
intensive form (Assumptions 1–2): `f(0) = 0`, differentiable with `f′ > 0`, strictly increasing
and strictly concave on `[0, ∞)`, positive wage, `f′(0+) = ∞` and `f′(∞) = 0`. -/
theorem exercise_9_7_technology :
    diamondEx97f 0 = 0 ∧
      (∀ k, 0 < k → HasDerivAt diamondEx97f (diamondEx97fp k) k ∧ 0 < diamondEx97fp k) ∧
      StrictMonoOn diamondEx97f (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) diamondEx97f ∧
      (∀ k, 0 < k → 0 < diamondEx97f k - k * diamondEx97fp k) ∧
      Tendsto diamondEx97fp (𝓝[>] 0) atTop ∧ Tendsto diamondEx97fp atTop (𝓝 0) := by
  have hfp_pos : ∀ k, 0 < k → 0 < diamondEx97fp k := fun k hk => by
    have := Real.sqrt_pos.2 hk
    unfold diamondEx97fp; positivity
  have hcont : ContinuousOn diamondEx97f (Ici 0) := by
    unfold diamondEx97f
    refine ContinuousOn.add ?_ (Real.continuous_sqrt.continuousOn.div_const 2)
    exact (continuousOn_const.mul continuousOn_id).div (continuousOn_const.add continuousOn_id)
      (fun x hx => by simp only [mem_Ici] at hx; linarith)
  have hfp_anti : StrictAntiOn diamondEx97fp (Ioi 0) := by
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    have hsa := Real.sqrt_pos.2 ha
    have hsab := Real.sqrt_lt_sqrt ha.le hab
    have h1 : 24 / (1 + b) ^ 2 < 24 / (1 + a) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have h2 : 1 / (4 * Real.sqrt b) < 1 / (4 * Real.sqrt a) :=
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    unfold diamondEx97fp; linarith
  refine ⟨by unfold diamondEx97f; simp,
    fun k hk => ⟨diamond_ex97f_hasDerivAt hk, hfp_pos k hk⟩, ?_, ?_,
    fun k hk => ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    have h1 : 24 * a / (1 + a) < 24 * b / (1 + b) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h2 := Real.sqrt_lt_sqrt ha hab
    unfold diamondEx97f; linarith
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont ?_
    rw [interior_Ici]
    intro a ha b hb hab
    rw [(diamond_ex97f_hasDerivAt ha).deriv, (diamond_ex97f_hasDerivAt hb).deriv]
    exact hfp_anti ha hb hab
  · rw [diamond_ex97_wage hk]
    have := Real.sqrt_pos.2 hk
    positivity
  · have hs : Tendsto (fun k => 4 * Real.sqrt k) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun k => 4 * Real.sqrt k) (𝓝 0) (𝓝 (4 * Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).const_mul 4
        rw [Real.sqrt_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with k hk
        exact mul_pos (by norm_num) (Real.sqrt_pos.2 hk)
    have hinv : Tendsto (fun k => 1 / (4 * Real.sqrt k)) (𝓝[>] 0) atTop := by
      simp only [one_div]; exact tendsto_inv_nhdsGT_zero.comp hs
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [self_mem_nhdsWithin] with k hk
    have : 0 ≤ 24 / (1 + k) ^ 2 := by
      simp only [mem_Ioi] at hk; positivity
    unfold diamondEx97fp; linarith
  · have h1 : Tendsto (fun k : ℝ => 24 / (1 + k) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ 1 tendsto_id))
    have h2 : Tendsto (fun k : ℝ => 1 / (4 * Real.sqrt k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num))
    have := h1.add h2
    rw [add_zero] at this
    exact this

/-- Acemoglu, Exercise 9.7, MS p. 378: with log utility (`β = 1/2`), `n = 0` and the
neoclassical technology `diamondEx97f` (Assumptions 1–2: `exercise_9_7_technology`), the canonical
economy has (at least) three distinct steady states `k₁ < k₂ < k₃` of (9.8), in
`(1/10000, 1/16)`, `(1/16, 1)` and `(1, 9)`: multiple steady states are possible. -/
theorem exercise_9_7 :
    ∃ k₁ k₂ k₃ : ℝ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      IsDiamondPath (fun w _ => (1 / 2) * w / (1 + 1 / 2)) diamondEx97f diamondEx97fp 0
        (fun _ => k₁) ∧
      IsDiamondPath (fun w _ => (1 / 2) * w / (1 + 1 / 2)) diamondEx97f diamondEx97fp 0
        (fun _ => k₂) ∧
      IsDiamondPath (fun w _ => (1 / 2) * w / (1 + 1 / 2)) diamondEx97f diamondEx97fp 0
        (fun _ => k₃) := by
  set φ : ℝ → ℝ := fun k => 8 * k ^ 2 / (1 + k) ^ 2 + Real.sqrt k / 12 - k with hφ
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn φ (Icc a b) := by
    intro a b ha
    simp only [hφ]
    refine ((ContinuousOn.div (continuousOn_const.mul (continuousOn_id.pow 2))
      ((continuousOn_const.add continuousOn_id).pow 2) (fun x hx => ?_)).add
      (Real.continuous_sqrt.continuousOn.div_const 12)).sub continuousOn_id
    simp only [mem_Icc] at hx
    have : 0 < 1 + x := by linarith
    exact pow_ne_zero 2 (ne_of_gt this)
  have hsteady : ∀ k, 0 < k → φ k = 0 →
      IsDiamondPath (fun w _ => (1 / 2) * w / (1 + 1 / 2)) diamondEx97f diamondEx97fp 0
        (fun _ => k) := by
    intro k hk h0
    rw [equation_9_9]
    refine ⟨hk, ?_⟩
    rw [diamond_ex97_wage hk]
    simp only [hφ] at h0
    have : (1 + k) ≠ 0 := by linarith
    field_simp
    field_simp at h0
    linarith
  have s1 : Real.sqrt (1 / 10000) = 1 / 100 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have s2 : Real.sqrt (1 / 16) = 1 / 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have s3 : Real.sqrt 9 = 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have v1 : 0 < φ (1 / 10000) := by simp only [hφ, s1]; norm_num
  have v2 : φ (1 / 16) < 0 := by simp only [hφ, s2]; norm_num
  have v3 : 0 < φ 1 := by simp only [hφ, Real.sqrt_one]; norm_num
  have v4 : φ 9 < 0 := by simp only [hφ, s3]; norm_num
  obtain ⟨k₁, hk₁, e₁⟩ := intermediate_value_Ioo' (by norm_num : (1 / 10000 : ℝ) ≤ 1 / 16)
    (hcont _ _ (by norm_num)) ⟨v2, v1⟩
  obtain ⟨k₂, hk₂, e₂⟩ := intermediate_value_Ioo (by norm_num : (1 / 16 : ℝ) ≤ 1)
    (hcont _ _ (by norm_num)) ⟨v2, v3⟩
  obtain ⟨k₃, hk₃, e₃⟩ := intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 9)
    (hcont _ _ (by norm_num)) ⟨v4, v3⟩
  refine ⟨k₁, k₂, k₃, by linarith [hk₁.1], by linarith [hk₁.2, hk₂.1],
    by linarith [hk₂.2, hk₃.1], hsteady _ (by linarith [hk₁.1]) e₁,
    hsteady _ (by linarith [hk₂.1]) e₂, hsteady _ (by linarith [hk₃.1]) e₃⟩

end Acemoglu.OverlappingGenerations
