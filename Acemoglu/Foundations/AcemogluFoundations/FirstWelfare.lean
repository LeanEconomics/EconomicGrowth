/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # The economy of §5.6 and the First Welfare Theorems (Acemoglu, §5.6)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 5, §5.6, MS pp. 193–199.

An economy `E = (H, F, u, ω, Y, X, θ)` (`WelfareEconomy`) has households `i : H`, firms `f : F`
(finitely many), and commodities `j : G` (the book: `G = ℕ`). Bundles are functions `G → ℝ`,
consumption sets lie in the nonnegative orthant, production sets are cones, and the shares
`θᵢ_f ≥ 0` sum to one over households (`WelfareEconomy.WellFormed`). The value of a bundle at
prices `p` is the series `p · x = Σ_j p_j x_j` (`welfareValue`).

* Feasibility `Σᵢ xᵢⱼ ≤ Σᵢ ωᵢⱼ + Σ_f y_fⱼ` (`welfareFeasible`; with countably many households
  the column sums must converge). Definition 5.1 (competitive equilibrium): `definition_5_1`.
  Definition 5.2 (Pareto optimality): `definition_5_2`. Definition 5.3 (local nonsatiation at a
  bundle: `u` strictly increasing in some commodity at that bundle): `definition_5_3`.
* In an equilibrium of a cone economy profits are zero (`welfare_profit_zero`).
* **Theorem 5.5 is false as printed** (`theorem_5_5_printed_false`): local nonsatiation only
  at the equilibrium bundles does not give Pareto optimality (two goods, two households). The
  same economy padded with countably many households holding nothing refutes Theorem 5.6 as
  printed, although `Σ_j p_j = 2 < ∞` (`theorem_5_6_printed_false`).
* The corrected First Welfare Theorem, for any set of households, with local nonsatiation at
  every bundle weakly preferred to the equilibrium bundle, a finite value of the aggregate
  endowment and finite values of production plans: `welfare_first_welfare`. Its two book
  forms: **Theorem 5.5** (finitely many households, `theorem_5_5`) and **Theorem 5.6**
  (`Σ_j p_j < ∞`, with a bounded aggregate endowment and bounded production plans,
  `theorem_5_6`). Non-vacuity: `theorem_5_5_instance`.
-/

namespace Acemoglu.Foundations

open Filter Topology

section FirstWelfare

variable {H F G : Type*}

/-- Acemoglu, §5.6, MS p. 195: the value `p · x = Σ_j p_j x_j` of a bundle (a series; the book's
footnote 2 notes that it need not converge in general). -/
noncomputable def welfareValue (p x : G → ℝ) : ℝ := ∑' j, p j * x j

/-- Acemoglu, §5.6, MS pp. 194–195: the economy `E = (H, F, u, ω, Y, X, θ)`: consumption sets
`Xᵢ`, utility functions `uᵢ`, endowments `ωᵢ`, production sets `Y_f` and profit shares `θᵢ_f`. -/
structure WelfareEconomy (H F G : Type*) where
  /-- consumption sets -/
  X : H → Set (G → ℝ)
  /-- utility functions -/
  u : H → (G → ℝ) → ℝ
  /-- endowments -/
  ω : H → G → ℝ
  /-- production sets -/
  Y : F → Set (G → ℝ)
  /-- profit shares -/
  θ : H → F → ℝ

/-- Acemoglu, §5.6, MS pp. 194–195: the standing assumptions on `E`: consumption sets in the
nonnegative orthant `ℝ^∞₊`, nonnegative endowments, production sets that are cones, and
shares `θᵢ_f ≥ 0` with `Σᵢ θᵢ_f = 1`. -/
def WelfareEconomy.WellFormed (E : WelfareEconomy H F G) : Prop :=
  (∀ i, ∀ x ∈ E.X i, ∀ j, 0 ≤ x j) ∧ (∀ i j, 0 ≤ E.ω i j) ∧
    (∀ f, ∀ y ∈ E.Y f, ∀ c : ℝ, 0 ≤ c → c • y ∈ E.Y f) ∧ (∀ i f, 0 ≤ E.θ i f) ∧
    ∀ f, ∑' i, E.θ i f = 1

/-- Acemoglu, §5.6, MS p. 195: an allocation `(x, y)` is feasible if `xᵢ ∈ Xᵢ`, `y_f ∈ Y_f` and
`Σᵢ xᵢⱼ ≤ Σᵢ ωᵢⱼ + Σ_f y_fⱼ` for every commodity `j` (the household sums are series, required
to converge). -/
def welfareFeasible [Fintype F] (E : WelfareEconomy H F G) (x : H → G → ℝ) (y : F → G → ℝ) :
    Prop :=
  (∀ i, x i ∈ E.X i) ∧ (∀ f, y f ∈ E.Y f) ∧
    ∀ j, Summable (fun i => x i j) ∧ ∑' i, x i j ≤ ∑' i, E.ω i j + ∑ f, y f j

/-- Acemoglu, Definition 5.1, MS pp. 195–196: `(x*, y*, p*)` is a competitive equilibrium: `p*`
is a price system (`p*_j ≥ 0`), (1) the allocation is feasible, (2) every firm maximises profit
`p* · y`, (3) every household maximises utility on its budget set
`{x ∈ Xᵢ : p* · x ≤ p* · (ωᵢ + Σ_f θᵢ_f y_f*)}`. -/
def definition_5_1 [Fintype F] (E : WelfareEconomy H F G) (x : H → G → ℝ) (y : F → G → ℝ)
    (p : G → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ welfareFeasible E x y ∧
    (∀ f, ∀ w ∈ E.Y f, welfareValue p w ≤ welfareValue p (y f)) ∧
    ∀ i, ∀ z ∈ E.X i, welfareValue p z ≤ welfareValue p (E.ω i + ∑ f, E.θ i f • y f) →
      E.u i z ≤ E.u i (x i)

/-- Acemoglu, Definition 5.2, MS p. 196: a feasible allocation is Pareto optimal if no feasible
allocation gives every household at least its utility and some household more. -/
def definition_5_2 [Fintype F] (E : WelfareEconomy H F G) (x : H → G → ℝ) (y : F → G → ℝ) :
    Prop :=
  welfareFeasible E x y ∧ ¬ ∃ x' y', welfareFeasible E x' y' ∧
    (∀ i, E.u i (x i) ≤ E.u i (x' i)) ∧ ∃ i, E.u i (x i) < E.u i (x' i)

/-- Acemoglu, Definition 5.3, MS p. 196: the household is locally nonsatiated at `z` if its
utility is strictly increasing in at least one commodity `j` at `z`: for all small `ε > 0`,
`z + ε eⱼ ∈ X` and `u(z + ε eⱼ) > u(z)`. (The book's second requirement `u(z) < ∞` is automatic
for a real-valued `u`.) -/
def definition_5_3 [DecidableEq G] (X : Set (G → ℝ)) (u : (G → ℝ) → ℝ) (z : G → ℝ) : Prop :=
  ∃ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    z + ε • (Pi.single j (1 : ℝ) : G → ℝ) ∈ X ∧ u z < u (z + ε • (Pi.single j (1 : ℝ) : G → ℝ))

/-- The value is homogeneous: `p · (c x) = c (p · x)`. -/
theorem welfareValue_smul (p x : G → ℝ) (c : ℝ) :
    welfareValue p (c • x) = c * welfareValue p x := by
  unfold welfareValue
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The value is additive on bundles of finite value. -/
theorem welfareValue_add {p x z : G → ℝ} (hx : Summable fun j => p j * x j)
    (hz : Summable fun j => p j * z j) :
    welfareValue p (x + z) = welfareValue p x + welfareValue p z := by
  unfold welfareValue
  rw [← hx.tsum_add hz]
  exact tsum_congr fun j => by simp only [Pi.add_apply]; ring

/-- `p · (x + ε eⱼ) = p · x + ε pⱼ` for a bundle of finite value. -/
theorem welfareValue_add_single [DecidableEq G] {p x : G → ℝ} (hx : Summable fun j => p j * x j)
    (j : G) (ε : ℝ) :
    welfareValue p (x + ε • (Pi.single j (1 : ℝ) : G → ℝ)) = welfareValue p x + ε * p j := by
  have hs : Summable fun k => p k * (ε • (Pi.single j (1 : ℝ) : G → ℝ)) k := by
    refine summable_of_ne_finset_zero (s := {j}) fun k hk => ?_
    simp [Finset.mem_singleton.not.mp hk]
  rw [welfareValue_add hx hs]
  congr 1
  unfold welfareValue
  rw [tsum_eq_single j fun k hk => by simp [hk]]
  simp [mul_comm]

/-- In a competitive equilibrium of an economy whose production sets are cones, every firm makes
zero profit. -/
theorem welfare_profit_zero [Fintype F] {E : WelfareEconomy H F G} {x : H → G → ℝ}
    {y : F → G → ℝ} {p : G → ℝ} (hE : E.WellFormed) (hCE : definition_5_1 E x y p) (f : F) :
    welfareValue p (y f) = 0 := by
  have hy := hCE.2.1.2.1 f
  have h0 := hCE.2.2.1 f _ (hE.2.2.1 f _ hy 0 le_rfl)
  have h2 := hCE.2.2.1 f _ (hE.2.2.1 f _ hy 2 zero_le_two)
  rw [welfareValue_smul] at h0 h2
  linarith

/-- Interchanging the sums of a nonnegative double series whose iterated sum (first over `i`)
converges. -/
theorem welfare_tsum_swap {f : H → G → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (hcol : ∀ j, Summable fun i => f i j) (hs : Summable fun j => ∑' i, f i j) :
    (∀ i, Summable (f i)) ∧ Summable (fun i => ∑' j, f i j) ∧
      ∑' i, ∑' j, f i j = ∑' j, ∑' i, f i j := by
  have hg : Summable fun q : G × H => f q.2 q.1 :=
    (summable_prod_of_nonneg fun q => hf q.2 q.1).2 ⟨hcol, hs⟩
  have hg' : Summable (Function.uncurry f) := hg.prod_symm
  exact ⟨fun i => hg'.prod_factor i, hg'.prod, (hg'.tsum_comm' (fun i => hg'.prod_factor i)
    hcol).symm⟩

/-- **The First Welfare Theorem, corrected** (Acemoglu, Theorems 5.5 and 5.6, MS pp. 197–198,
for any set of households): if `(x*, y*, p*)` is a competitive equilibrium of a well-formed
economy, every household is locally nonsatiated at every bundle it weakly prefers to `xᵢ*`, the
aggregate endowment has a finite value `Σ_j p_j Σᵢ ωᵢⱼ < ∞`, and every production plan has a
finite value, then `(x*, y*)` is Pareto optimal. -/
theorem welfare_first_welfare [Fintype F] [DecidableEq G] {E : WelfareEconomy H F G}
    {x : H → G → ℝ} {y : F → G → ℝ} {p : G → ℝ} (hE : E.WellFormed)
    (hCE : definition_5_1 E x y p)
    (hLNS : ∀ i, ∀ z ∈ E.X i, E.u i (x i) ≤ E.u i z → definition_5_3 (E.X i) (E.u i) z)
    (hωs : ∀ j, Summable fun i => E.ω i j)
    (hωv : Summable fun j => p j * ∑' i, E.ω i j)
    (hYv : ∀ f, ∀ w ∈ E.Y f, Summable fun j => p j * w j) :
    definition_5_2 E x y := by
  obtain ⟨hp, hF, hprof, hopt⟩ := hCE
  refine ⟨hF, ?_⟩
  rintro ⟨x', y', hF', hge, i₀, hlt⟩
  have hzero := welfare_profit_zero hE ⟨hp, hF, hprof, hopt⟩
  have hx'0 : ∀ i j, 0 ≤ x' i j := fun i j => hE.1 i _ (hF'.1 i) j
  -- the double series of the values of `x'`
  have hbound : ∀ j, ∑' i, p j * x' i j ≤ p j * ∑' i, E.ω i j + ∑ f, p j * y' f j := by
    intro j
    rw [tsum_mul_left, ← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hF'.2.2 j).2 (hp j)
  have hRHS : Summable fun j => p j * ∑' i, E.ω i j + ∑ f, p j * y' f j :=
    hωv.add (summable_sum fun f _ => hYv f _ (hF'.2.1 f))
  obtain ⟨hxs, hxsum, hxswap⟩ := welfare_tsum_swap (f := fun i j => p j * x' i j)
    (fun i j => mul_nonneg (hp j) (hx'0 i j)) (fun j => (hF'.2.2 j).1.mul_left (p j))
    (hRHS.of_nonneg_of_le (fun j => tsum_nonneg fun i => mul_nonneg (hp j) (hx'0 i j)) hbound)
  obtain ⟨hωi, hωsum, hωswap⟩ := welfare_tsum_swap (f := fun i j => p j * E.ω i j)
    (fun i j => mul_nonneg (hp j) (hE.2.1 i j)) (fun j => (hωs j).mul_left (p j))
    (by simpa only [tsum_mul_left] using hωv)
  -- the value of each household's income is the value of its endowment
  have hinc : ∀ i, welfareValue p (E.ω i + ∑ f, E.θ i f • y f) = welfareValue p (E.ω i) := by
    intro i
    have hyf : ∀ f, Summable fun j => p j * (E.θ i f • y f) j := fun f =>
      hYv f _ (hE.2.2.1 f _ (hF.2.1 f) _ (hE.2.2.2.1 i f))
    have hsum : Summable fun j => p j * (∑ f, E.θ i f • y f) j := by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact summable_sum fun f _ => hyf f
    rw [welfareValue_add (hωi i) hsum]
    have : welfareValue p (∑ f, E.θ i f • y f) = 0 := by
      unfold welfareValue
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun f _ => hyf f]
      refine Finset.sum_eq_zero fun f _ => ?_
      have := welfareValue_smul p (y f) (E.θ i f)
      rw [hzero f, mul_zero] at this
      exact this
    rw [this, add_zero]
  -- every household spends at least its income on `x'`
  have hcost_ge : ∀ i, welfareValue p (E.ω i) ≤ welfareValue p (x' i) := by
    intro i
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj⟩ := hLNS i _ (hF'.1 i) (hge i)
    have hcont : Tendsto (fun ε : ℝ => welfareValue p (x' i) + ε * p j) (𝓝[>] 0)
        (𝓝 (welfareValue p (x' i))) := by
      have hc : Continuous fun ε : ℝ => welfareValue p (x' i) + ε * p j := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨hmem, hu⟩, hcheap⟩ := (hj.and (hcont.eventually (gt_mem_nhds hcon))).exists
    rw [← welfareValue_add_single (hxs i)] at hcheap
    have := hopt i _ hmem (by rw [hinc]; exact hcheap.le)
    linarith [hge i]
  have hcost_gt : welfareValue p (E.ω i₀) < welfareValue p (x' i₀) := by
    by_contra hcon
    push Not at hcon
    have := hopt i₀ _ (hF'.1 i₀) (by rw [hinc]; exact hcon)
    linarith
  have hlt_sum : ∑' i, welfareValue p (E.ω i) < ∑' i, welfareValue p (x' i) :=
    Summable.tsum_lt_tsum hcost_ge hcost_gt hωsum hxsum
  -- but feasibility and profit maximisation bound the value of `x'`
  have hle : ∑' i, welfareValue p (x' i) ≤ ∑' i, welfareValue p (E.ω i) := by
    unfold welfareValue
    rw [hxswap, hωswap]
    calc ∑' j, ∑' i, p j * x' i j
        ≤ ∑' j, (p j * ∑' i, E.ω i j + ∑ f, p j * y' f j) :=
          Summable.tsum_le_tsum hbound (hRHS.of_nonneg_of_le
            (fun j => tsum_nonneg fun i => mul_nonneg (hp j) (hx'0 i j)) hbound) hRHS
      _ = ∑' j, p j * ∑' i, E.ω i j + ∑ f, welfareValue p (y' f) := by
          rw [hωv.tsum_add (summable_sum fun f _ => hYv f _ (hF'.2.1 f)),
            Summable.tsum_finsetSum fun f _ => hYv f _ (hF'.2.1 f)]
          rfl
      _ ≤ ∑' j, p j * ∑' i, E.ω i j + ∑ f, welfareValue p (y f) := by
          gcongr with f
          exact hprof f _ (hF'.2.1 f)
      _ = ∑' j, ∑' i, p j * E.ω i j := by
          simp only [hzero, Finset.sum_const_zero, add_zero, tsum_mul_left]
  linarith

/-- **Theorem 5.5** (First Welfare Theorem I, Acemoglu, MS p. 197), corrected: finitely many
households, each locally nonsatiated at every bundle it weakly prefers to its equilibrium
bundle (the book: only at `x*`), a finite value of the aggregate endowment, and production plans
of finite value. Then a competitive equilibrium allocation is Pareto optimal. -/
theorem theorem_5_5 [Fintype H] [Fintype F] [DecidableEq G] {E : WelfareEconomy H F G}
    {x : H → G → ℝ} {y : F → G → ℝ} {p : G → ℝ} (hE : E.WellFormed)
    (hCE : definition_5_1 E x y p)
    (hLNS : ∀ i, ∀ z ∈ E.X i, E.u i (x i) ≤ E.u i z → definition_5_3 (E.X i) (E.u i) z)
    (hωv : Summable fun j => p j * ∑ i, E.ω i j)
    (hYv : ∀ f, ∀ w ∈ E.Y f, Summable fun j => p j * w j) :
    definition_5_2 E x y :=
  welfare_first_welfare hE hCE hLNS (fun _ => Summable.of_finite)
    (by simpa only [tsum_fintype] using hωv) hYv

/-- **Theorem 5.6** (First Welfare Theorem II, Acemoglu, MS p. 198), corrected: any (e.g.
countably infinite) set of households, `Σ_j p*_j < ∞`, local nonsatiation at every weakly
preferred bundle, a **bounded aggregate endowment** `Σᵢ ωᵢⱼ ≤ M` (the book: "endowments are
finite", which does not bound the sums over infinitely many households) and bounded production
plans. Then a competitive equilibrium allocation is Pareto optimal. -/
theorem theorem_5_6 [Fintype F] [DecidableEq G] {E : WelfareEconomy H F G}
    {x : H → G → ℝ} {y : F → G → ℝ} {p : G → ℝ} (hE : E.WellFormed)
    (hCE : definition_5_1 E x y p)
    (hLNS : ∀ i, ∀ z ∈ E.X i, E.u i (x i) ≤ E.u i z → definition_5_3 (E.X i) (E.u i) z)
    (hpsum : Summable p) (hωs : ∀ j, Summable fun i => E.ω i j)
    (hωM : ∃ M, ∀ j, ∑' i, E.ω i j ≤ M)
    (hYb : ∀ f, ∀ w ∈ E.Y f, ∃ M, ∀ j, |w j| ≤ M) :
    definition_5_2 E x y := by
  have hp := hCE.1
  obtain ⟨M, hM⟩ := hωM
  refine welfare_first_welfare hE hCE hLNS hωs ?_ fun f w hw => ?_
  · refine (hpsum.mul_right M).of_nonneg_of_le
      (fun j => mul_nonneg (hp j) (tsum_nonneg fun i => hE.2.1 i j)) fun j => ?_
    exact mul_le_mul_of_nonneg_left (hM j) (hp j)
  · obtain ⟨M', hM'⟩ := hYb f w hw
    refine (hpsum.mul_right M').of_norm_bounded fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp j)]
    exact mul_le_mul_of_nonneg_left (hM' j) (hp j)

/-! ### Theorem 5.5 as printed is false -/

/-- The utilities of the counterexample: household 0 has `u₀(x) = max(x₀, 5 min(x₁, 1))`,
household 1 has `u₁(x) = x₀ + x₁`. -/
noncomputable def welfareCexU (i : Fin 2) (x : ℕ → ℝ) : ℝ :=
  if i = 0 then max (x 0) (5 * min (x 1) 1) else x 0 + x 1

/-- The endowments of the counterexample: `ω₀ = (5, 0, 0, …)`, `ω₁ = (1, 1, 0, …)`. -/
def welfareCexω (i : Fin 2) (j : ℕ) : ℝ :=
  if i = 0 then (if j = 0 then 5 else 0) else (if j = 0 ∨ j = 1 then 1 else 0)

/-- The exchange economy of the counterexample to Theorem 5.5 (no firms, `Xᵢ = ℝ^∞₊`). -/
noncomputable def welfareCexEconomy : WelfareEconomy (Fin 2) Empty ℕ where
  X := fun _ => {x | ∀ j, 0 ≤ x j}
  u := welfareCexU
  ω := welfareCexω
  Y := fun f => f.elim
  θ := fun _ f => f.elim

/-- The prices of the counterexample: `p = (1, 1, 0, 0, …)`. -/
def welfareCexPrice (j : ℕ) : ℝ := if j < 2 then 1 else 0

/-- At the counterexample's prices, `p · x = x₀ + x₁`. -/
theorem welfareCex_value (x : ℕ → ℝ) : welfareValue welfareCexPrice x = x 0 + x 1 := by
  unfold welfareValue
  rw [tsum_eq_sum (s := Finset.range 2) fun j hj => by
    simp [welfareCexPrice, Finset.mem_range.not.mp hj]]
  simp [Finset.sum_range_succ, welfareCexPrice]

theorem welfareCex_ω_nonneg (i : Fin 2) (j : ℕ) : 0 ≤ welfareCexω i j := by
  unfold welfareCexω
  split_ifs <;> norm_num

theorem welfareCex_wellFormed : welfareCexEconomy.WellFormed :=
  ⟨fun _ _ hx j => hx j, welfareCex_ω_nonneg, fun f => f.elim, fun _ f => f.elim,
    fun f => f.elim⟩

/-- `(ω, p)` is a competitive equilibrium of the counterexample economy. -/
theorem welfareCex_equilibrium :
    definition_5_1 welfareCexEconomy welfareCexω (fun f => f.elim) welfareCexPrice := by
  refine ⟨fun j => by unfold welfareCexPrice; split_ifs <;> norm_num,
    ⟨welfareCex_ω_nonneg, fun f => f.elim, fun j => ⟨Summable.of_finite, by
      simp [welfareCexEconomy]⟩⟩,
    fun f => f.elim, fun i z hz hbud => ?_⟩
  simp only [welfareCexEconomy, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    welfareCex_value] at hbud
  have h0 := hz 0
  have h1 := hz 1
  fin_cases i <;> simp [welfareCexEconomy, welfareCexU, welfareCexω] at hbud ⊢ <;>
    linarith [min_le_right (z 1) 1]

/-- Both households are locally nonsatiated at `ω` (in good 0). -/
theorem welfareCex_lns (i : Fin 2) :
    definition_5_3 (welfareCexEconomy.X i) (welfareCexEconomy.u i) (welfareCexω i) := by
  refine ⟨0, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ⟨fun j => ?_, ?_⟩⟩
  · have := welfareCex_ω_nonneg i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> nlinarith
  · fin_cases i <;> simp [welfareCexEconomy, welfareCexU, welfareCexω, hε]

/-- The counterexample allocation is not Pareto optimal. -/
theorem welfareCex_not_pareto :
    ¬ definition_5_2 welfareCexEconomy welfareCexω (fun f => f.elim) := by
  rintro ⟨-, h⟩
  refine h ⟨fun i j => if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then 6 else 0),
    fun f => f.elim, ⟨fun i j => ?_, fun f => f.elim, fun j => ⟨Summable.of_finite, ?_⟩⟩,
    fun i => ?_, 1, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp only [tsum_fintype, Fin.sum_univ_two, welfareCexEconomy, welfareCexω,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j <;> norm_num
    · have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      simp [h0, h1]
  · fin_cases i
    · simp [welfareCexEconomy, welfareCexU, welfareCexω]
    · simp [welfareCexEconomy, welfareCexU, welfareCexω]; norm_num
  · simp [welfareCexEconomy, welfareCexU, welfareCexω]
    norm_num

/-- **Theorem 5.5 is false as printed** (Acemoglu, MS p. 197: local nonsatiation only at `x*`).
In `welfareCexEconomy` at prices `(1, 1, 0, …)` with `x* = ω`, both households are locally
nonsatiated at `x*` (good 0), `(x*, p)` is a competitive equilibrium, but
`x̂ = ((0, 1, 0, …), (6, 0, 0, …))` is feasible, leaves household 0 at utility 5 and raises
household 1 from 2 to 6. (Household 0 is satiated at `x̂₀ = (0, 1, 0, …)`, where the book's proof
perturbs.) -/
theorem theorem_5_5_printed_false :
    ¬ ∀ (H F : Type) [Fintype H] [Fintype F] (E : WelfareEconomy H F ℕ) (x : H → ℕ → ℝ)
      (y : F → ℕ → ℝ) (p : ℕ → ℝ), E.WellFormed → definition_5_1 E x y p →
        (∀ i, definition_5_3 (E.X i) (E.u i) (x i)) → definition_5_2 E x y := fun h =>
  welfareCex_not_pareto (h (Fin 2) Empty welfareCexEconomy welfareCexω (fun f => f.elim)
    welfareCexPrice welfareCex_wellFormed welfareCex_equilibrium welfareCex_lns)

/-! ### Theorem 5.6 as printed is false -/

/-- A series over `ℕ` whose terms vanish from index 2 on sums to its first two terms. -/
theorem welfare_tsum_two {f : ℕ → ℝ} (hf : ∀ i, 2 ≤ i → f i = 0) : ∑' i, f i = f 0 + f 1 := by
  rw [tsum_eq_sum (s := Finset.range 2) fun i hi =>
    hf i (by have := Finset.mem_range.not.mp hi; omega)]
  simp [Finset.sum_range_succ]

/-- The counterexample to Theorem 5.5 with countably many households: households `0` and `1` as
in `welfareCexEconomy`, every other household with `u(x) = x₀ + x₁` and nothing. -/
noncomputable def welfareCexNEconomy : WelfareEconomy ℕ Empty ℕ where
  X := fun _ => {x | ∀ j, 0 ≤ x j}
  u := fun i x => if i = 0 then max (x 0) (5 * min (x 1) 1) else x 0 + x 1
  ω := fun i j => if i = 0 then (if j = 0 then 5 else 0) else
    if i = 1 then (if j = 0 ∨ j = 1 then 1 else 0) else 0
  Y := fun f => f.elim
  θ := fun _ f => f.elim

theorem welfareCexN_ω_nonneg (i j : ℕ) : 0 ≤ welfareCexNEconomy.ω i j := by
  simp only [welfareCexNEconomy]
  split_ifs <;> norm_num

theorem welfareCexN_ω_zero (i j : ℕ) (hi : 2 ≤ i) : welfareCexNEconomy.ω i j = 0 := by
  simp [welfareCexNEconomy, show i ≠ 0 by omega, show i ≠ 1 by omega]

theorem welfareCexN_u (i : ℕ) (hi : 1 ≤ i) (x : ℕ → ℝ) : welfareCexNEconomy.u i x = x 0 + x 1 := by
  simp [welfareCexNEconomy, show i ≠ 0 by omega]

theorem welfareCexN_equilibrium :
    definition_5_1 welfareCexNEconomy welfareCexNEconomy.ω (fun f => f.elim) welfareCexPrice := by
  have hsumω : ∀ j, Summable fun i => welfareCexNEconomy.ω i j := fun j =>
    summable_of_ne_finset_zero (s := Finset.range 2) fun i hi =>
      welfareCexN_ω_zero i j (by have := Finset.mem_range.not.mp hi; omega)
  refine ⟨fun j => by unfold welfareCexPrice; split_ifs <;> norm_num,
    ⟨welfareCexN_ω_nonneg, fun f => f.elim, fun j => ⟨hsumω j, by simp⟩⟩,
    fun f => f.elim, fun i z hz hbud => ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, welfareCex_value] at hbud
  have h0 := hz 0
  have h1 := hz 1
  rcases Nat.lt_or_ge i 1 with hi | hi
  · have hi0 : i = 0 := by omega
    subst hi0
    simp [welfareCexNEconomy] at hbud ⊢
    linarith [min_le_right (z 1) 1]
  · rw [welfareCexN_u i hi, welfareCexN_u i hi]
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · have hi1 : i = 1 := by omega
      subst hi1
      simp [welfareCexNEconomy] at hbud ⊢
      linarith
    · rw [welfareCexN_ω_zero i 0 hi2, welfareCexN_ω_zero i 1 hi2] at hbud ⊢
      linarith

theorem welfareCexN_lns (i : ℕ) :
    definition_5_3 (welfareCexNEconomy.X i) (welfareCexNEconomy.u i) (welfareCexNEconomy.ω i) := by
  refine ⟨0, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ⟨fun j => ?_, ?_⟩⟩
  · have := welfareCexN_ω_nonneg i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> nlinarith
  · rcases Nat.lt_or_ge i 1 with hi | hi
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [welfareCexNEconomy, hε]
    · rw [welfareCexN_u i hi, welfareCexN_u i hi]
      simp [hε]

/-- **Theorem 5.6 is false as printed** (Acemoglu, MS p. 198: countably many households, local
nonsatiation only at `x*`, `Σ_j p*_j < ∞`). The economy `welfareCexNEconomy` at prices
`(1, 1, 0, …)` (so `Σ_j p_j = 2`) with `x* = ω` is a competitive equilibrium, every household is
locally nonsatiated at `x*`, but `x*` is not Pareto optimal (households 0 and 1 trade as in
`theorem_5_5_printed_false`). -/
theorem theorem_5_6_printed_false :
    ¬ ∀ (H F : Type) [Countable H] [Infinite H] [Fintype F] (E : WelfareEconomy H F ℕ)
      (x : H → ℕ → ℝ) (y : F → ℕ → ℝ) (p : ℕ → ℝ), E.WellFormed → definition_5_1 E x y p →
        (∀ i, definition_5_3 (E.X i) (E.u i) (x i)) → Summable p → definition_5_2 E x y := by
  intro h
  have hWF : welfareCexNEconomy.WellFormed :=
    ⟨fun _ _ hx j => hx j, welfareCexN_ω_nonneg, fun f => f.elim, fun _ f => f.elim,
      fun f => f.elim⟩
  have hp : Summable welfareCexPrice := summable_of_ne_finset_zero (s := Finset.range 2)
    fun j hj => by simp [welfareCexPrice, Finset.mem_range.not.mp hj]
  obtain ⟨-, hno⟩ := h ℕ Empty welfareCexNEconomy welfareCexNEconomy.ω (fun f => f.elim)
    welfareCexPrice hWF welfareCexN_equilibrium welfareCexN_lns hp
  set xh : ℕ → ℕ → ℝ := fun i j => if i = 0 then (if j = 1 then 1 else 0) else
    if i = 1 then (if j = 0 then 6 else 0) else 0 with hxh
  have hxh0 : ∀ i j, 2 ≤ i → xh i j = 0 := fun i j hi => by
    simp [hxh, show i ≠ 0 by omega, show i ≠ 1 by omega]
  refine hno ⟨xh, fun f => f.elim,
    ⟨fun i j => by simp only [hxh]; split_ifs <;> norm_num, fun f => f.elim,
      fun j => ⟨summable_of_ne_finset_zero (s := Finset.range 2) fun i hi =>
        hxh0 i j (by have := Finset.mem_range.not.mp hi; omega), ?_⟩⟩, fun i => ?_, 1, ?_⟩
  · rw [welfare_tsum_two fun i hi => hxh0 i j hi,
      welfare_tsum_two fun i hi => welfareCexN_ω_zero i j hi]
    simp only [hxh, welfareCexNEconomy, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j <;> norm_num
    · simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  · rcases Nat.lt_or_ge i 1 with hi | hi
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [hxh, welfareCexNEconomy]
    · rw [welfareCexN_u i hi, welfareCexN_u i hi]
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · have hi1 : i = 1 := by omega
        subst hi1
        simp [hxh, welfareCexNEconomy]
        norm_num
      · rw [hxh0 i 0 hi2, hxh0 i 1 hi2, welfareCexN_ω_zero i 0 hi2, welfareCexN_ω_zero i 1 hi2]
  · rw [welfareCexN_u 1 le_rfl, welfareCexN_u 1 le_rfl]
    simp [hxh, welfareCexNEconomy]
    norm_num

/-! ### Non-vacuity of the corrected Theorem 5.5 -/

/-- One household, `u(x) = x₀`, endowment and price `(1, 0, 0, …)`, no firms: every hypothesis of
the corrected Theorem 5.5 holds, so the theorem applies (`theorem_5_5_instance`). -/
noncomputable def welfareOneEconomy : WelfareEconomy (Fin 1) Empty ℕ where
  X := fun _ => {x | ∀ j, 0 ≤ x j}
  u := fun _ x => x 0
  ω := fun _ => Pi.single 0 1
  Y := fun f => f.elim
  θ := fun _ f => f.elim

/-- The hypotheses of the corrected Theorem 5.5 are satisfiable (and its conclusion follows). -/
theorem theorem_5_5_instance :
    welfareOneEconomy.WellFormed ∧
    definition_5_1 welfareOneEconomy welfareOneEconomy.ω (fun f => f.elim) (Pi.single 0 1) ∧
    (∀ i, ∀ z ∈ welfareOneEconomy.X i, welfareOneEconomy.u i (welfareOneEconomy.ω i) ≤
      welfareOneEconomy.u i z → definition_5_3 (welfareOneEconomy.X i) (welfareOneEconomy.u i) z) ∧
    (Summable fun j => (Pi.single 0 1 : ℕ → ℝ) j * ∑ i, welfareOneEconomy.ω i j) ∧
    definition_5_2 welfareOneEconomy welfareOneEconomy.ω (fun f => f.elim) := by
  have hval : ∀ z : ℕ → ℝ, welfareValue (Pi.single 0 1) z = z 0 := fun z => by
    unfold welfareValue
    rw [tsum_eq_single 0 fun k hk => by simp [hk]]
    simp
  have hWF : welfareOneEconomy.WellFormed :=
    ⟨fun _ _ hx j => hx j, fun _ j => by
      simp only [welfareOneEconomy, Pi.single_apply]; split_ifs <;> norm_num,
      fun f => f.elim, fun _ f => f.elim, fun f => f.elim⟩
  have hCE : definition_5_1 welfareOneEconomy welfareOneEconomy.ω (fun f => f.elim)
      (Pi.single 0 1) :=
    ⟨fun j => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
      ⟨hWF.2.1, fun f => f.elim, fun j => ⟨Summable.of_finite, by simp⟩⟩, fun f => f.elim,
      fun i z _ hbud => by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hval] at hbud
        simpa [welfareOneEconomy] using hbud⟩
  have hLNS : ∀ i, ∀ z ∈ welfareOneEconomy.X i, welfareOneEconomy.u i
      (welfareOneEconomy.ω i) ≤ welfareOneEconomy.u i z →
      definition_5_3 (welfareOneEconomy.X i) (welfareOneEconomy.u i) z :=
    fun i z hz _ => ⟨0, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ⟨fun j => by
      have := hz j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> nlinarith, by simp [welfareOneEconomy]; linarith⟩⟩
  have hωv : Summable fun j => (Pi.single 0 1 : ℕ → ℝ) j * ∑ i, welfareOneEconomy.ω i j :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => by
      simp [Finset.mem_singleton.not.mp hj]
  exact ⟨hWF, hCE, hLNS, hωv, theorem_5_5 hWF hCE hLNS hωv fun f => f.elim⟩

end FirstWelfare

end Acemoglu.Foundations
