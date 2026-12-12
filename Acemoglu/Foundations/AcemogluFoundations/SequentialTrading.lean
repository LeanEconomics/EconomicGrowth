/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # Arrow–Debreu and sequential trading (Acemoglu, §5.8)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 5, §5.8, MS pp. 203–207, and
Exercises 5.9–5.10.

A deterministic exchange economy with households `h : Hh` (finitely many), `N` perishable goods
`i : Fin N` per date, and dates `t : τ` with an initial date `t₀` (the book: `t = 0, …, T`,
possibly `T = ∞`; take `τ = Fin (T + 1)` or `τ = ℕ`). Preferences are arbitrary functions
`U h` of the consumption stream (the book's `Σ_t β_hᵗ u_h(x_t)` is a special case).

* Arrow–Debreu budget `Σ_t p_t · x_t ≤ Σ_t p_t · ω_t` (`adBudgetSet`) and equilibrium
  (`adEquilibrium`, with `p_{t₀, g₀} = 1`, the numeraire `g₀`, the book's good 1).
* **(5.18) is wrong as printed** (MS p. 206). It charges nothing at `t₀` for bond purchases and
  pays `q_t b_t` instead of `b_t` at `t`, so a household can buy unboundedly many bonds for free
  and no budget-constrained optimum exists. In a one-household economy with an Arrow–Debreu
  equilibrium, no sequential equilibrium with the printed budgets exists:
  `theorem_5_8_printed_false` (via `seqTrade_printed_no_max`).
* The corrected sequential budget (`seqBudgetSet`): at `t₀`, `p₀ · x₀ + Σ_t q_t b_t ≤ p₀ · ω₀`;
  at `t ≠ t₀`, `p_t · x_t ≤ p_t · ω_t + b_t` (with `b_{t₀} = 0`), and the sequential equilibrium
  (`seqEquilibrium`, with `p_{t, g₀} = 1` at every date and zero net supply of bonds).
* The two budget sets describe the same consumption plans when `p^{AD}_{t,i} = q_t p_{t,i}`
  (`seqTrade_ad_to_seq`, `seqTrade_seq_to_ad`).
* **Theorem 5.8** (= **Exercise 5.9**), both directions: `theorem_5_8_ad_to_seq` (with
  `p_{t,g₀} > 0`, which the book divides by) and `theorem_5_8_seq_to_ad`.
* **Exercise 5.10**: bonds `q_{t,t′}` traded at every date `t` for delivery at `t′ > t`
  (finite horizon `T`). (1) The budget at date `t` (`exercise_5_10_1`). (2) With the no-arbitrage
  prices `q_{t,t′} = q_{t′}/q_t`, the consumption plans affordable with the extended set of bonds
  are exactly the Arrow–Debreu affordable ones (`exercise_5_10_2`), so Theorem 5.8 holds verbatim
  in this environment.
-/

namespace Acemoglu.Foundations

open Finset

section SequentialTrading

variable {τ Hh : Type*} {N : ℕ}

/-- The value `p_t · x_t = Σ_i p_{t,i} x_{t,i}` of the date-`t` bundle. -/
def seqDateValue (p x : τ → Fin N → ℝ) (t : τ) : ℝ := ∑ i, p t i * x t i

/-- Nonnegative consumption. -/
def seqNonneg (x : τ → Fin N → ℝ) : Prop := ∀ t i, 0 ≤ x t i

/-- Acemoglu, §5.8, MS p. 205: the Arrow–Debreu budget set
`{x ≥ 0 : Σ_t p_t · x_t ≤ Σ_t p_t · ω_t}` (the value of `x` must be finite). -/
def adBudgetSet (p ω : τ → Fin N → ℝ) : Set (τ → Fin N → ℝ) :=
  {x | seqNonneg x ∧ Summable (seqDateValue p x) ∧
    ∑' t, seqDateValue p x t ≤ ∑' t, seqDateValue p ω t}

/-- Acemoglu, §5.8, MS p. 205: an Arrow–Debreu equilibrium `(p*, x*)`: nonnegative prices with
`p*_{t₀, g₀} = 1`, every household maximises utility on its budget set, and every market
clears. -/
def adEquilibrium [Fintype Hh] (U : Hh → (τ → Fin N → ℝ) → ℝ) (ω : Hh → τ → Fin N → ℝ)
    (t₀ : τ) (g₀ : Fin N) (p : τ → Fin N → ℝ) (x : Hh → τ → Fin N → ℝ) : Prop :=
  (∀ t i, 0 ≤ p t i) ∧ p t₀ g₀ = 1 ∧
    (∀ h, x h ∈ adBudgetSet p (ω h) ∧ ∀ x' ∈ adBudgetSet p (ω h), U h x' ≤ U h (x h)) ∧
    ∀ t i, ∑ h, x h t i = ∑ h, ω h t i

/-- Acemoglu, (5.18), MS p. 206, **corrected**: the sequential budget set for date prices `p`
(in units of the date's numeraire) and bond prices `q`: `b_{t₀} = 0`,
`p_{t₀} · x_{t₀} + Σ_t q_t b_t ≤ p_{t₀} · ω_{t₀}` and `p_t · x_t ≤ p_t · ω_t + b_t` for
`t ≠ t₀`. -/
def seqBudgetSet [DecidableEq τ] (t₀ : τ) (p : τ → Fin N → ℝ) (q : τ → ℝ)
    (ω : τ → Fin N → ℝ) : Set ((τ → Fin N → ℝ) × (τ → ℝ)) :=
  {xb | seqNonneg xb.1 ∧ xb.2 t₀ = 0 ∧ Summable (fun t => q t * xb.2 t) ∧
    seqDateValue p xb.1 t₀ + ∑' t, q t * xb.2 t ≤ seqDateValue p ω t₀ ∧
    ∀ t, t ≠ t₀ → seqDateValue p xb.1 t ≤ seqDateValue p ω t + xb.2 t}

/-- Acemoglu, §5.8, MS p. 206: a sequential trading equilibrium `(p**, q**, x**, b**)`, with the
corrected budgets: nonnegative prices, the numeraire `p**_{t, g₀} = 1` at every date,
`q** ≥ 0` with `q**_{t₀} = 1`, utility maximisation on the sequential budget sets, goods market
clearing and zero net supply of bonds. -/
def seqEquilibrium [Fintype Hh] [DecidableEq τ] (U : Hh → (τ → Fin N → ℝ) → ℝ)
    (ω : Hh → τ → Fin N → ℝ) (t₀ : τ) (g₀ : Fin N) (p : τ → Fin N → ℝ) (q : τ → ℝ)
    (x : Hh → τ → Fin N → ℝ) (b : Hh → τ → ℝ) : Prop :=
  (∀ t i, 0 ≤ p t i) ∧ (∀ t, p t g₀ = 1) ∧ (∀ t, 0 ≤ q t) ∧ q t₀ = 1 ∧
    (∀ h, (x h, b h) ∈ seqBudgetSet t₀ p q (ω h) ∧
      ∀ xb ∈ seqBudgetSet t₀ p q (ω h), U h xb.1 ≤ U h (x h)) ∧
    (∀ t i, ∑ h, x h t i = ∑ h, ω h t i) ∧ ∀ t, ∑ h, b h t = 0

/-- The bond holdings that finance `x` date by date: `b_t = p_t · (x_t − ω_t)` for `t ≠ t₀`. -/
def seqBonds [DecidableEq τ] (t₀ : τ) (p x ω : τ → Fin N → ℝ) (t : τ) : ℝ :=
  if t = t₀ then 0 else seqDateValue p x t - seqDateValue p ω t

/-- If `P_{t,i} = q_t p_{t,i}` with `q_{t₀} = 1`, an Arrow–Debreu affordable plan `x` is
sequentially affordable with the bonds `seqBonds`. -/
theorem seqTrade_ad_to_seq [DecidableEq τ] {t₀ : τ} {p P : τ → Fin N → ℝ} {q : τ → ℝ}
    (hP : ∀ t i, P t i = q t * p t i) (hq₀ : q t₀ = 1) {ω : τ → Fin N → ℝ}
    (hω : Summable (seqDateValue P ω)) {x : τ → Fin N → ℝ} (hx : x ∈ adBudgetSet P ω) :
    (x, seqBonds t₀ p x ω) ∈ seqBudgetSet t₀ p q ω := by
  obtain ⟨hx0, hxs, hxle⟩ := hx
  have hval : ∀ y t, seqDateValue P y t = q t * seqDateValue p y t := fun y t => by
    simp only [seqDateValue, hP, Finset.mul_sum, mul_assoc]
  have hterm : ∀ t, q t * seqBonds t₀ p x ω t =
      seqDateValue P x t - seqDateValue P ω t -
        (if t = t₀ then seqDateValue P x t - seqDateValue P ω t else 0) := fun t => by
    unfold seqBonds
    split_ifs
    · simp
    · rw [hval, hval]; ring
  have hs : Summable fun t => seqDateValue P x t - seqDateValue P ω t := hxs.sub hω
  have hs' : Summable fun t => q t * seqBonds t₀ p x ω t := by
    simp only [hterm]
    exact hs.sub (summable_of_ne_finset_zero (s := {t₀}) fun t ht => by
      simp [Finset.mem_singleton.not.mp ht])
  refine ⟨hx0, by simp [seqBonds], hs', ?_, fun t ht => ?_⟩
  · have e : ∑' t, q t * seqBonds t₀ p x ω t =
        (∑' t, seqDateValue P x t - ∑' t, seqDateValue P ω t) -
          (seqDateValue P x t₀ - seqDateValue P ω t₀) := by
      simp only [hterm]
      rw [hs.tsum_sub (summable_of_ne_finset_zero (s := {t₀}) fun t ht => by
        simp [Finset.mem_singleton.not.mp ht]), hxs.tsum_sub hω, tsum_ite_eq]
    have h1 := hval x t₀
    have h2 := hval ω t₀
    rw [hq₀, one_mul] at h1 h2
    rw [e, ← h1, ← h2]
    linarith
  · simp [seqBonds, ht]

/-- If `P_{t,i} = q_t p_{t,i}` with `q ≥ 0`, `q_{t₀} = 1` and `p ≥ 0`, a sequentially affordable
plan is Arrow–Debreu affordable: multiply the date-`t` budget by `q_t` and add. -/
theorem seqTrade_seq_to_ad [DecidableEq τ] {t₀ : τ} {p P : τ → Fin N → ℝ} {q : τ → ℝ}
    (hP : ∀ t i, P t i = q t * p t i) (hq : ∀ t, 0 ≤ q t) (hq₀ : q t₀ = 1)
    (hp : ∀ t i, 0 ≤ p t i) {ω : τ → Fin N → ℝ} (hω : Summable (seqDateValue P ω))
    {xb : (τ → Fin N → ℝ) × (τ → ℝ)} (hxb : xb ∈ seqBudgetSet t₀ p q ω) :
    xb.1 ∈ adBudgetSet P ω := by
  obtain ⟨hx0, hb0, hbs, h₀, hdate⟩ := hxb
  have hval : ∀ y t, seqDateValue P y t = q t * seqDateValue p y t := fun y t => by
    simp only [seqDateValue, hP, Finset.mul_sum, mul_assoc]
  set c : τ → ℝ := fun t => seqDateValue P ω t + q t * xb.2 t -
    (if t = t₀ then ∑' s, q s * xb.2 s else 0) with hc
  have hcs : Summable c := (hω.add hbs).sub (summable_of_ne_finset_zero (s := {t₀}) fun t ht => by
    simp [Finset.mem_singleton.not.mp ht])
  have hcsum : ∑' t, c t = ∑' t, seqDateValue P ω t := by
    rw [hc, (hω.add hbs).tsum_sub (summable_of_ne_finset_zero (s := {t₀}) fun t ht => by
      simp [Finset.mem_singleton.not.mp ht]), hω.tsum_add hbs, tsum_ite_eq]
    ring
  have hle : ∀ t, seqDateValue P xb.1 t ≤ c t := by
    intro t
    simp only [hc]
    by_cases ht : t = t₀
    · subst ht
      rw [ite_eq_left rfl, hb0, mul_zero, add_zero, hval, hval, hq₀, one_mul, one_mul]
      linarith
    · rw [ite_eq_right ht, sub_zero, hval, hval, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hdate t ht) (hq t)
  have hnn : ∀ t, 0 ≤ seqDateValue P xb.1 t := fun t =>
    Finset.sum_nonneg fun i _ => mul_nonneg (by rw [hP]; exact mul_nonneg (hq t) (hp t i))
      (hx0 t i)
  have hxs : Summable (seqDateValue P xb.1) := hcs.of_nonneg_of_le hnn hle
  exact ⟨hx0, hxs, (hxs.tsum_le_tsum hle hcs).trans hcsum.le⟩

/-- The bonds `seqBonds` of all households sum to zero when the goods markets clear. -/
theorem seqTrade_bonds_clear [Fintype Hh] [DecidableEq τ] {t₀ : τ} {p : τ → Fin N → ℝ}
    {x ω : Hh → τ → Fin N → ℝ} (hclear : ∀ t i, ∑ h, x h t i = ∑ h, ω h t i) (t : τ) :
    ∑ h, seqBonds t₀ p (x h) (ω h) t = 0 := by
  unfold seqBonds seqDateValue
  split_ifs
  · simp
  · rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (f := fun h i => p t i * ω h t i)]
    simp only [← Finset.mul_sum, hclear, sub_self]

/-- **Theorem 5.8** (Sequential Trading, Acemoglu, MS p. 206; **Exercise 5.9**), Arrow–Debreu
to sequential, with the corrected budgets (5.18). If `(p*, x*)` is an Arrow–Debreu equilibrium
with `p*_{t, g₀} > 0` at every date and endowments of finite value, then
`(p*_{t,i}/p*_{t,g₀}, p*_{t,g₀}, x*, b)` is a sequential equilibrium, `b` the bonds financing
`x*`. -/
theorem theorem_5_8_ad_to_seq [Fintype Hh] [DecidableEq τ] {U : Hh → (τ → Fin N → ℝ) → ℝ}
    {ω : Hh → τ → Fin N → ℝ} {t₀ : τ} {g₀ : Fin N} {p : τ → Fin N → ℝ}
    {x : Hh → τ → Fin N → ℝ} (hAD : adEquilibrium U ω t₀ g₀ p x) (hpos : ∀ t, 0 < p t g₀)
    (hω : ∀ h, Summable (seqDateValue p (ω h))) :
    seqEquilibrium U ω t₀ g₀ (fun t i => p t i / p t g₀) (fun t => p t g₀) x
      (fun h => seqBonds t₀ (fun t i => p t i / p t g₀) (x h) (ω h)) := by
  obtain ⟨hp, hp₀, hopt, hclear⟩ := hAD
  have hP : ∀ t i, p t i = p t g₀ * (p t i / p t g₀) := fun t i => by
    field_simp [(hpos t).ne']
  refine ⟨fun t i => div_nonneg (hp t i) (hpos t).le, fun t => div_self (hpos t).ne',
    fun t => (hpos t).le, hp₀, fun h => ⟨seqTrade_ad_to_seq hP hp₀ (hω h) (hopt h).1,
      fun xb hxb => (hopt h).2 _ (seqTrade_seq_to_ad hP (fun t => (hpos t).le) hp₀
        (fun t i => div_nonneg (hp t i) (hpos t).le) (hω h) hxb)⟩, hclear,
    seqTrade_bonds_clear hclear⟩

/-- **Theorem 5.8** (Sequential Trading, Acemoglu, MS p. 206; **Exercise 5.9**), sequential to
Arrow–Debreu, with the corrected budgets (5.18). If `(p**, q**, x**, b**)` is a sequential
equilibrium and endowments have finite value at `p*_{t,i} = q**_t p**_{t,i}`, then `(p*, x**)`
is an Arrow–Debreu equilibrium, with `p*_{t, g₀} = q**_t`. -/
theorem theorem_5_8_seq_to_ad [Fintype Hh] [DecidableEq τ] {U : Hh → (τ → Fin N → ℝ) → ℝ}
    {ω : Hh → τ → Fin N → ℝ} {t₀ : τ} {g₀ : Fin N} {p : τ → Fin N → ℝ} {q : τ → ℝ}
    {x : Hh → τ → Fin N → ℝ} {b : Hh → τ → ℝ} (hS : seqEquilibrium U ω t₀ g₀ p q x b)
    (hω : ∀ h, Summable (seqDateValue (fun t i => q t * p t i) (ω h))) :
    adEquilibrium U ω t₀ g₀ (fun t i => q t * p t i) x ∧ ∀ t, q t * p t g₀ = q t := by
  obtain ⟨hp, hpg, hq, hq₀, hopt, hclear, -⟩ := hS
  have hP : ∀ t i, (fun t i => q t * p t i) t i = q t * p t i := fun _ _ => rfl
  refine ⟨⟨fun t i => mul_nonneg (hq t) (hp t i), by simp [hq₀, hpg], fun h => ⟨?_, ?_⟩,
    hclear⟩, fun t => by rw [hpg, mul_one]⟩
  · exact seqTrade_seq_to_ad (xb := (x h, b h)) hP hq hq₀ hp (hω h) (hopt h).1
  · intro x' hx'
    exact (hopt h).2 _ (seqTrade_ad_to_seq hP hq₀ (hω h) hx')

/-! ### (5.18) as printed -/

/-- Acemoglu, (5.18), MS p. 206, **as printed**: `p_t · x_t ≤ p_t · ω_t + q_t b_t` at every date,
with `b_{t₀} = 0` (no bond is traded for the initial date) and no payment for bonds at `t₀`. -/
def printedSeqBudgetSet [DecidableEq τ] (t₀ : τ) (p : τ → Fin N → ℝ) (q : τ → ℝ)
    (ω : τ → Fin N → ℝ) : Set ((τ → Fin N → ℝ) × (τ → ℝ)) :=
  {xb | seqNonneg xb.1 ∧ xb.2 t₀ = 0 ∧
    ∀ t, seqDateValue p xb.1 t ≤ seqDateValue p ω t + q t * xb.2 t}

/-- With the printed budgets (5.18), a bond with a positive price at a date `t₁ ≠ t₀` at which the
numeraire has price `1` lets the household buy one more unit of the numeraire at `t₁` for free;
if that raises utility, no plan in the printed budget set is optimal. -/
theorem seqTrade_printed_no_max [DecidableEq τ] {t₀ t₁ : τ} (ht : t₁ ≠ t₀) {g₀ : Fin N}
    {p : τ → Fin N → ℝ} (hp1 : p t₁ g₀ = 1) {q : τ → ℝ} (hq : 0 < q t₁)
    {ω : τ → Fin N → ℝ} {V : (τ → Fin N → ℝ) → ℝ}
    (hV : ∀ x, V x < V (x + Pi.single t₁ (Pi.single g₀ 1))) :
    ¬ ∃ xb ∈ printedSeqBudgetSet t₀ p q ω,
      ∀ xb' ∈ printedSeqBudgetSet t₀ p q ω, V xb'.1 ≤ V xb.1 := by
  rintro ⟨⟨x, b⟩, ⟨hx0, hb0, hbud⟩, hmax⟩
  set e : τ → Fin N → ℝ := Pi.single t₁ (Pi.single g₀ 1) with he
  have hmem : (x + e, b + Pi.single t₁ (1 / q t₁)) ∈ printedSeqBudgetSet t₀ p q ω := by
    refine ⟨fun t i => ?_, ?_, fun t => ?_⟩
    · simp only [Pi.add_apply, he]
      have := hx0 t i
      by_cases h1 : t = t₁
      · subst h1
        simp only [Pi.single_eq_same, Pi.single_apply]
        split_ifs <;> linarith
      · simp [Pi.single_eq_of_ne h1, this]
    · change b t₀ + (Pi.single t₁ (1 / q t₁) : τ → ℝ) t₀ = 0
      rw [Pi.single_eq_of_ne ht.symm, add_zero]
      exact hb0
    · have h := hbud t
      by_cases h1 : t = t₁
      · subst h1
        have hv : seqDateValue p (x + e) t = seqDateValue p x t + 1 := by
          simp only [seqDateValue, he, Pi.add_apply, Pi.single_eq_same, mul_add,
            Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true, hp1]
        rw [hv]
        dsimp only
        rw [Pi.add_apply, Pi.single_eq_same, mul_add, mul_one_div_cancel hq.ne']
        linarith
      · have hv : seqDateValue p (x + e) t = seqDateValue p x t := by
          simp [seqDateValue, he, Pi.single_eq_of_ne h1]
        rw [hv]
        dsimp only
        rw [Pi.add_apply, Pi.single_eq_of_ne h1, add_zero]
        exact h
  have := hmax _ hmem
  have := hV x
  linarith

/-- The one-household, one-good, two-date economy of the counterexample: `ω = (1, 1)`,
`U(x) = x₀ + x₁`. -/
def seqTradeCexU (x : Fin 2 → Fin 1 → ℝ) : ℝ := x 0 0 + x 1 0

/-- The constant bundle (and price system) `1` of the counterexample. -/
def seqTradeCexOne : Fin 2 → Fin 1 → ℝ := fun _ _ => 1

/-- **Theorem 5.8 is false with (5.18) as printed** (Acemoglu, MS p. 206). In the economy with one
household, one good, dates `0, 1`, `ω = (1, 1)` and `U(x) = x₀ + x₁`, `(p*, x*) = ((1, 1), ω)`
is an Arrow–Debreu equilibrium, but with the printed budgets there is no sequential equilibrium
with the prices the theorem names (`p** = 1`, `q**₁ = p*_{1,1} = 1`): the household could buy
bonds for free. -/
theorem theorem_5_8_printed_false :
    adEquilibrium (fun _ : Unit => seqTradeCexU) (fun _ => seqTradeCexOne) 0 0 seqTradeCexOne
        (fun _ => seqTradeCexOne) ∧
      ¬ ∃ b : Unit → Fin 2 → ℝ, ∀ h, (seqTradeCexOne, b h) ∈
        printedSeqBudgetSet 0 seqTradeCexOne (fun _ => 1) seqTradeCexOne ∧
        ∀ xb ∈ printedSeqBudgetSet 0 seqTradeCexOne (fun _ => 1) seqTradeCexOne,
          seqTradeCexU xb.1 ≤ seqTradeCexU seqTradeCexOne := by
  have hval : ∀ x : Fin 2 → Fin 1 → ℝ, ∑' t, seqDateValue seqTradeCexOne x t = x 0 0 + x 1 0 :=
    fun x => by simp [tsum_fintype, seqDateValue, Fin.sum_univ_two, seqTradeCexOne]
  refine ⟨⟨fun _ _ => zero_le_one, rfl, fun _ => ⟨⟨fun _ _ => zero_le_one, Summable.of_finite,
    le_rfl⟩, fun x' hx' => ?_⟩, fun _ _ => rfl⟩, ?_⟩
  · have := hx'.2.2
    rw [hval, hval] at this
    change seqTradeCexU x' ≤ seqTradeCexU seqTradeCexOne
    simpa [seqTradeCexU, seqTradeCexOne] using this
  · rintro ⟨b, hb⟩
    refine seqTrade_printed_no_max (t₀ := 0) (t₁ := 1) (by decide) (g₀ := 0) rfl one_pos
      (V := seqTradeCexU) (fun x => ?_) ⟨_, (hb ()).1, (hb ()).2⟩
    simp [seqTradeCexU]

/-! ### Exercise 5.10: bonds traded at every date -/

/-- **Exercise 5.10 (1)**: with bonds `b_{t,t′}` bought at date `t` at price `q_{t,t′}` (in units
of the date-`t` numeraire) for delivery of one unit of the numeraire at `t′ > t`, and horizon
`T`, the date-`t` budget is `p_t · x_t + Σ_{t < t′ ≤ T} q_{t,t′} b_{t,t′} ≤
p_t · ω_t + Σ_{s < t} b_{s,t}`. -/
def exercise_5_10_1 (T : ℕ) (p : ℕ → Fin N → ℝ) (Q : ℕ → ℕ → ℝ) (ω : ℕ → Fin N → ℝ)
    (x : ℕ → Fin N → ℝ) (b : ℕ → ℕ → ℝ) (t : ℕ) : Prop :=
  seqDateValue p x t + ∑ t' ∈ Ioc t T, Q t t' * b t t' ≤
    seqDateValue p ω t + ∑ s ∈ range t, b s t

/-- The bond payments telescope: `Σ_t q_t Σ_{t′ > t} (q_{t′}/q_t) b_{t,t′} =
Σ_t q_t Σ_{s < t} b_{s,t}` (both are `Σ_{s < t ≤ T} q_t b_{s,t}`). -/
theorem seqTrade_bond_telescope (T : ℕ) (q : ℕ → ℝ) (hq : ∀ t, q t ≠ 0) (b : ℕ → ℕ → ℝ) :
    ∑ t ∈ range (T + 1), q t * ∑ t' ∈ Ioc t T, q t' / q t * b t t' =
      ∑ t ∈ range (T + 1), q t * ∑ s ∈ range t, b s t := by
  simp only [Finset.mul_sum]
  have h1 : ∀ t t', q t * (q t' / q t * b t t') = q t' * b t t' := fun t t' => by
    field_simp [hq t]
  simp only [h1]
  exact Finset.sum_comm' fun t t' => by
    simp only [mem_range, mem_Ioc]
    omega

/-- **Exercise 5.10 (2)**: with finite horizon `T`, prices `p ≥ 0`, positive `q_t` (`q₀ = 1`,
the Arrow–Debreu price of the numeraire at `t`), and the no-arbitrage bond prices
`q_{t,t′} = q_{t′}/q_t`, a consumption plan `x ≥ 0` can be financed with the extended set of bonds
(`exercise_5_10_1` at every date `t ≤ T`) iff it satisfies the Arrow–Debreu budget at prices
`q_t p_{t,i}`. So the extended bond market adds nothing, and Theorem 5.8 holds in this
environment. -/
theorem exercise_5_10_2 (T : ℕ) {p : ℕ → Fin N → ℝ} {q : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hq₀ : q 0 = 1) (ω x : ℕ → Fin N → ℝ) :
    (∃ b : ℕ → ℕ → ℝ, ∀ t ∈ range (T + 1),
      exercise_5_10_1 T p (fun t t' => q t' / q t) ω x b t) ↔
    ∑ t ∈ range (T + 1), q t * seqDateValue p x t ≤
      ∑ t ∈ range (T + 1), q t * seqDateValue p ω t := by
  constructor
  · rintro ⟨b, hb⟩
    have hsum := Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hb t ht) (hq t).le
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    rw [seqTrade_bond_telescope T q (fun t => (hq t).ne')] at hsum
    linarith
  · intro had
    -- buy at date 0 the bonds that finance each later date's net purchases
    refine ⟨fun s t => if s = 0 then seqDateValue p x t - seqDateValue p ω t else 0,
      fun t ht => ?_⟩
    unfold exercise_5_10_1
    dsimp only
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp only [range_zero, Finset.sum_empty, add_zero, ↓reduceIte, hq₀, div_one]
      have hsplit := Finset.sum_range_succ' (fun t => q t * seqDateValue p x t) T
      have hsplit' := Finset.sum_range_succ' (fun t => q t * seqDateValue p ω t) T
      have hI : ∀ g : ℕ → ℝ, ∀ n, ∑ t' ∈ Ioc 0 n, g t' = ∑ t ∈ range n, g (t + 1) := by
        intro g n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, Finset.sum_range_succ]
      rw [hI]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hq₀, one_mul] at hsplit hsplit'
      linarith
    · have ht0 : t ≠ 0 := htpos.ne'
      simp only [ht0, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_ite_eq' (range t) 0, ite_eq_left (mem_range.2 htpos)]
      linarith

end SequentialTrading

end Acemoglu.Foundations
