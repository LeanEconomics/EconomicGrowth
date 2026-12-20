/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# The Lucas tree on a finite Markov chain (Acemoglu, Exercise 16.13)

The dividend `z` follows a Markov chain on a finite set `ι` (values `z i`, transition `Q i j`,
nonnegative with rows summing to one); a tree costs `p i` in state `i`.

* (1) `exercise_16_13_1`: selling `x − y` trees and consuming at most dividends plus sales is the
  flow budget `c + p y ≤ (z + p)x`.
* (2) `exercise_16_13_2`: with `p > 0`, `c ≥ 0` and `y ≥ 0` (at equality in the budget) iff
  `y ∈ [0, (z + p)x/p]`, the choice set of the recursive form.
* (4) The stochastic Euler equation `p(z)u′(c) = βE[(z′ + p(z′))u′(c′) | z]`
  (`exercise_16_13_4`), from the first-order condition (`lucasTree_foc`) and the envelope
  condition `V_x = (z + p)u′(c)` (`lucasTree_envelope`), each proved from a value function that
  bounds every feasible choice and is attained at the policy, differentiable at the points used;
  `exercise_16_13_4_instance`: a concrete case (linear utility, `V(x) = 2x`) satisfying them all.
* (5) `exercise_16_13_5`: with the budget at equality and `p > 0`, the tree market clears
  (`x = y = 1`) iff the goods market clears (`c = z`) given `x = 1`.
* (6) `exercise_16_13_6`: the equilibrium price system
  `p(zᵢ)u′(zᵢ) = β∑ⱼ Qᵢⱼ u′(zⱼ)(zⱼ + p(zⱼ))` has exactly one solution, and it is nonnegative; in
  the i.i.d. case `p(zᵢ) = βE[u′(z)z]/((1 − β)u′(zᵢ))` (`lucasTree_price_iid`). The linear map
  `q ↦ βQ(u′z + q)` is a contraction of modulus `β` in the sup norm (`lucasTree_markov_dist`,
  `lucasTree_contracting`).

Not formalised: (3), the existence, monotonicity, concavity and differentiability of `V` from
Theorems 16.3–16.6. Those results assume a compact state space and a bounded return, while here
the holdings `x` range over `[0, ∞)`.
-/

namespace Acemoglu.StochasticDynamicProgramming

open Filter Topology

section LucasTree

variable {ι : Type*} [Fintype ι]

/-- Acemoglu, Exercise 16.13(1), MS p. 643: consuming at most the dividends `zx` plus the
proceeds `p(x − y)` of selling `x − y` trees is the flow budget `c + py ≤ (z + p)x`. -/
theorem exercise_16_13_1 (c p z x y : ℝ) : c ≤ z * x + p * (x - y) ↔ c + p * y ≤ (z + p) * x := by
  constructor <;> intro h <;> linarith

/-- Acemoglu, Exercise 16.13(2), MS p. 643: with the budget at equality,
`c = (z + p)x − py`, the constraints `c ≥ 0`, `y ≥ 0` are `y ∈ [0, (z + p)x/p]`. -/
theorem exercise_16_13_2 {p : ℝ} (hp : 0 < p) (z x y : ℝ) :
    (0 ≤ y ∧ 0 ≤ (z + p) * x - p * y) ↔ y ∈ Set.Icc 0 ((z + p) * x / p) := by
  rw [Set.mem_Icc, le_div_iff₀ hp]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The envelope condition of Exercise 16.13(3)–(4): if `V(x′) ≥ u((z + p)x′ − py) + K` for every
`x′` at which `y` is feasible, with equality at `x` where consumption is positive, then
`V′(x) = (z + p)u′(c)`. -/
theorem lucasTree_envelope {u V : ℝ → ℝ} {z p x y K du Vx : ℝ}
    (hc : 0 < (z + p) * x - p * y) (hu : HasDerivAt u du ((z + p) * x - p * y))
    (hV : HasDerivAt V Vx x)
    (hge : ∀ x', 0 ≤ (z + p) * x' - p * y → u ((z + p) * x' - p * y) + K ≤ V x')
    (heq : V x = u ((z + p) * x - p * y) + K) : Vx = (z + p) * du := by
  have hW : HasDerivAt (fun x' => u ((z + p) * x' - p * y) + K) (du * (z + p)) x := by
    have hin : HasDerivAt (fun x' => (z + p) * x' - p * y) (z + p) x := by
      simpa using ((hasDerivAt_id x).const_mul (z + p)).sub_const (p * y)
    exact (hu.comp x hin).add_const K
  have hmin : IsLocalMin (fun x' => V x' - (u ((z + p) * x' - p * y) + K)) x := by
    have hcont : Continuous fun x' : ℝ => (z + p) * x' - p * y := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hc)] with x' hx'
    rw [heq, sub_self]
    exact sub_nonneg.2 (hge x' hx'.le)
  have := hmin.hasDerivAt_eq_zero (hV.sub hW)
  linarith

/-- The first-order condition of Exercise 16.13(4): if `y` maximises
`u((z + p)x − py′) + G(y′)` over feasible `y′`, at an interior point (`y > 0`, `c > 0`), then
`p u′(c) = G′(y)`. -/
theorem lucasTree_foc {u G : ℝ → ℝ} {z p x y du dG M : ℝ} (hy : 0 < y)
    (hc : 0 < (z + p) * x - p * y) (hu : HasDerivAt u du ((z + p) * x - p * y))
    (hG : HasDerivAt G dG y)
    (hle : ∀ y', 0 ≤ y' → 0 ≤ (z + p) * x - p * y' → u ((z + p) * x - p * y') + G y' ≤ M)
    (heq : M = u ((z + p) * x - p * y) + G y) : p * du = dG := by
  have hin : HasDerivAt (fun y' => (z + p) * x - p * y') (-p) y := by
    simpa using ((hasDerivAt_id y).const_mul p).const_sub ((z + p) * x)
  have hF := (hu.comp y hin).add hG
  have hmax : IsLocalMax (fun y' => u ((z + p) * x - p * y') + G y') y := by
    have hcont : Continuous fun y' : ℝ => (z + p) * x - p * y' := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hc), lt_mem_nhds hy] with y' h1 h2
    rw [← heq]
    exact hle y' h2.le h1.le
  have := hmax.hasDerivAt_eq_zero hF
  linarith

/-- Acemoglu, Exercise 16.13(4), MS p. 643: the stochastic Euler equation
`p(zᵢ)u′(cᵢ) = β∑ⱼ Qᵢⱼ (zⱼ + p(zⱼ))u′(c′ⱼ)`. Hypotheses: `V(·, i)` bounds the value of every
feasible choice and is attained at the policy `g`; the choices are interior; `V(·, j)` is
differentiable at the chosen holdings `y = g(x, i)` for every `j`; holdings are nonnegative. -/
theorem exercise_16_13_4 {u du : ℝ → ℝ} (hu : ∀ c, HasDerivAt u (du c) c) {β : ℝ}
    (Q : ι → ι → ℝ) (z p : ι → ℝ) (V g : ℝ → ι → ℝ) (Vx : ι → ℝ)
    (hge : ∀ i x y, 0 ≤ y → 0 ≤ (z i + p i) * x - p i * y →
      u ((z i + p i) * x - p i * y) + β * ∑ j, Q i j * V y j ≤ V x i)
    (heq : ∀ i x, V x i = u ((z i + p i) * x - p i * g x i) + β * ∑ j, Q i j * V (g x i) j)
    (hg0 : ∀ x i, 0 ≤ g x i) (i : ι) (x : ℝ) (hy : 0 < g x i)
    (hc : 0 < (z i + p i) * x - p i * g x i)
    (hc' : ∀ j, 0 < (z j + p j) * g x i - p j * g (g x i) j)
    (hV : ∀ j, HasDerivAt (fun x' => V x' j) (Vx j) (g x i)) :
    p i * du ((z i + p i) * x - p i * g x i) =
      β * ∑ j, Q i j * ((z j + p j) * du ((z j + p j) * g x i - p j * g (g x i) j)) := by
  have hG : HasDerivAt (fun y => β * ∑ j, Q i j * V y j) (β * ∑ j, Q i j * Vx j) (g x i) :=
    (HasDerivAt.fun_sum fun j _ => (hV j).const_mul (Q i j)).const_mul β
  have hfoc := lucasTree_foc hy hc (hu _) hG (hge i x) (heq i x)
  have henv : ∀ j, Vx j = (z j + p j) * du ((z j + p j) * g x i - p j * g (g x i) j) := fun j =>
    lucasTree_envelope (hc' j) (hu _) (hV j) (fun x' hx' => hge j x' _ (hg0 _ _) hx')
      (heq j (g x i))
  rw [hfoc]
  simp_rw [henv]

/-- Acemoglu, Exercise 16.13(5), MS p. 643: with the budget at equality and `p > 0`, tree-market
clearing `x = y = 1` gives goods-market clearing `c = z`, and conversely `x = 1`, `c = z` force
`y = 1`. (With a unit measure of identical households, per-capita holdings equal aggregate
holdings, so `x = 1` is the tree market clearing condition.) -/
theorem exercise_16_13_5 {c p z x y : ℝ} (hp : 0 < p) (hb : c + p * y = (z + p) * x) :
    (x = 1 ∧ y = 1 → c = z) ∧ (x = 1 → c = z → y = 1) := by
  refine ⟨fun ⟨hx, hy⟩ => ?_, fun hx hcz => ?_⟩
  · subst hx hy
    linarith
  · subst hx hcz
    have : p * y = p * 1 := by linarith
    exact mul_left_cancel₀ hp.ne' this

/-- A Markov expectation is `1`-Lipschitz in the sup distance:
`|∑ⱼ Qᵢⱼ fⱼ − ∑ⱼ Qᵢⱼ gⱼ| ≤ ‖f − g‖`. -/
theorem lucasTree_markov_dist {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) (f g : ι → ℝ) (i : ι) :
    |∑ j, Q i j * f j - ∑ j, Q i j * g j| ≤ dist f g := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ j, (Q i j * f j - Q i j * g j)| ≤ ∑ j, |Q i j * f j - Q i j * g j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, Q i j * dist (f j) (g j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hQ0 i j), Real.dist_eq]
    _ ≤ ∑ j, Q i j * dist f g :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (dist_le_pi_dist f g j) (hQ0 i j)
    _ = dist f g := by rw [← Finset.sum_mul, hQ1, one_mul]

/-- The map `q ↦ βQ(u′z + q)` of the price system, in the variables `qᵢ = p(zᵢ)u′(zᵢ)`. -/
noncomputable def lucasTree_priceMap (Q : ι → ι → ℝ) (β : ℝ) (d z : ι → ℝ) (q : ι → ℝ) :
    ι → ℝ :=
  fun i => β * ∑ j, Q i j * (d j * z j + q j)

/-- The price map is a contraction of modulus `β` in the sup distance. -/
theorem lucasTree_contracting {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d z : ι → ℝ) :
    ContractingWith (Real.toNNReal β) (lucasTree_priceMap Q β d z) := by
  refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le' fun q q' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  have h := lucasTree_markov_dist hQ0 hQ1 (fun j => d j * z j + q j) (fun j => d j * z j + q' j) i
  have hd : dist (fun j => d j * z j + q j) (fun j => d j * z j + q' j) = dist q q' :=
    dist_add_left (fun j => d j * z j) q q'
  rw [hd] at h
  rw [Real.dist_eq, lucasTree_priceMap, lucasTree_priceMap, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left h hβ0

/-- A solution `p` of the price system gives the fixed point `qᵢ = p(zᵢ)u′(zᵢ)`. -/
theorem lucasTree_price_iff {Q : ι → ι → ℝ} {β : ℝ} {d z p : ι → ℝ} :
    (∀ i, p i * d i = β * ∑ j, Q i j * (d j * (z j + p j))) ↔
      lucasTree_priceMap Q β d z (fun i => p i * d i) = fun i => p i * d i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [lucasTree_priceMap, eq_comm]
  have : ∀ j, d j * (z j + p j) = d j * z j + p j * d j := fun j => by ring
  simp_rw [this]

/-- Acemoglu, Exercise 16.13(6), MS p. 643: under market clearing (`c = z`) the Euler equation
gives the price system `p(zᵢ)u′(zᵢ) = β∑ⱼ Qᵢⱼ u′(zⱼ)(zⱼ + p(zⱼ))`, a finite linear system with
exactly one solution when `u′ > 0`; the solution is nonnegative when `z ≥ 0`. -/
theorem exercise_16_13_6 {Q : ι → ι → ℝ} (hQ0 : ∀ i j, 0 ≤ Q i j) (hQ1 : ∀ i, ∑ j, Q i j = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (du : ℝ → ℝ) (z : ι → ℝ) (hd : ∀ i, 0 < du (z i)) :
    (∃! p : ι → ℝ, ∀ i, p i * du (z i) = β * ∑ j, Q i j * (du (z j) * (z j + p j))) ∧
    ∀ p : ι → ℝ, (∀ i, p i * du (z i) = β * ∑ j, Q i j * (du (z j) * (z j + p j))) →
      (∀ i, 0 ≤ z i) → ∀ i, 0 ≤ p i := by
  set d : ι → ℝ := fun i => du (z i)
  have hC := lucasTree_contracting hQ0 hQ1 hβ0 hβ1 d z
  set q := ContractingWith.fixedPoint _ hC
  have hq : lucasTree_priceMap Q β d z q = q := ContractingWith.fixedPoint_isFixedPt hC
  refine ⟨⟨fun i => q i / d i, ?_, fun p hp => ?_⟩, fun p hp hz i => ?_⟩
  · refine lucasTree_price_iff.2 ?_
    have e : (fun i => q i / d i * d i) = q := funext fun i => div_mul_cancel₀ _ (hd i).ne'
    rw [e]
    exact hq
  · have hfix := lucasTree_price_iff.1 hp
    have : (fun i => p i * d i) = q := ContractingWith.fixedPoint_unique hC hfix
    funext i
    have hi : p i * d i = q i := congrFun this i
    rw [← hi]
    exact (mul_div_cancel_right₀ _ (hd i).ne').symm
  · have hfix := lucasTree_price_iff.1 hp
    set r : ι → ℝ := fun i => p i * d i
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ r ⟨i, Finset.mem_univ i⟩
    have hrk : r k = β * ∑ j, Q k j * (d j * z j + r j) := (congrFun hfix k).symm
    have hlow : β * r k ≤ r k := by
      have hs : ∑ j, Q k j * r k ≤ ∑ j, Q k j * (d j * z j + r j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (by nlinarith [hk j (Finset.mem_univ j), hz j, (hd j).le]) (hQ0 k j)
      rw [← Finset.sum_mul, hQ1, one_mul] at hs
      nlinarith
    have hk0 : 0 ≤ r k := by nlinarith
    have hri : 0 ≤ r i := hk0.trans (hk i (Finset.mem_univ i))
    exact nonneg_of_mul_nonneg_left hri (hd i)

/-- Exercise 16.13(6) in the i.i.d. case `Qᵢⱼ = πⱼ`: `p(zᵢ) = βE[u′(z)z]/((1 − β)u′(zᵢ))`. -/
theorem lucasTree_price_iid {π : ι → ℝ} (hπ0 : ∀ j, 0 ≤ π j) (hπ1 : ∑ j, π j = 1) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (du : ℝ → ℝ) (z : ι → ℝ) (hd : ∀ i, 0 < du (z i))
    (p : ι → ℝ) (hp : ∀ i, p i * du (z i) = β * ∑ j, π j * (du (z j) * (z j + p j))) (i : ι) :
    p i = β * (∑ j, π j * (du (z j) * z j)) / ((1 - β) * du (z i)) := by
  have hpos : 0 < 1 - β := sub_pos.2 hβ1
  set S := ∑ j, π j * (du (z j) * z j)
  set p' : ι → ℝ := fun i => β * S / ((1 - β) * du (z i))
  have hp' : ∀ i, p' i * du (z i) = β * ∑ j, π j * (du (z j) * (z j + p' j)) := fun i => by
    have e : ∀ j, p' j * du (z j) = β * S / (1 - β) := fun j => by
      simp only [p']
      field_simp [(hd j).ne']
    have e2 : ∑ j, π j * (du (z j) * (z j + p' j)) = S + β * S / (1 - β) := by
      have : ∀ j, π j * (du (z j) * (z j + p' j)) =
          π j * (du (z j) * z j) + π j * (β * S / (1 - β)) := fun j => by
        rw [← e j]
        ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul]
    rw [e, e2]
    field_simp
    ring
  obtain ⟨_, -, huniq⟩ := (exercise_16_13_6 (Q := fun _ j => π j) (fun _ j => hπ0 j)
    (fun _ => hπ1) hβ0 hβ1 du z hd).1
  have := (huniq p hp).trans (huniq p' hp').symm
  rw [this]

/-- A non-vacuous instance of the hypotheses of `exercise_16_13_4`: one state, dividend `z = 1`,
linear utility `u(c) = c`, `β = 1/2` and price `p = βz/(1 − β) = 1`. Then `V(x) = 2x` satisfies
the Bellman bound for every feasible `y` (with equality, so the policy `g(x) = |x|` attains it),
the choices at `x = 1` are interior, `V` is differentiable, and the Euler equation
`p u′(c) = β(z + p)u′(c′)`, i.e. `1 = (1/2)·2`, holds. -/
theorem exercise_16_13_4_instance :
    (∀ c : ℝ, HasDerivAt (fun c : ℝ => c) 1 c) ∧
    (∀ (_ : Unit) (x y : ℝ), 0 ≤ y → 0 ≤ (1 + 1) * x - 1 * y →
      ((1 + 1) * x - 1 * y) + 1 / 2 * ∑ _j : Unit, (1 : ℝ) * (2 * y) ≤ 2 * x) ∧
    (∀ (_ : Unit) (x : ℝ), 2 * x = ((1 + 1) * x - 1 * |x|) +
      1 / 2 * ∑ _j : Unit, (1 : ℝ) * (2 * |x|)) ∧
    (∀ x : ℝ, 0 ≤ |x|) ∧ (0 : ℝ) < |1| ∧ (0 : ℝ) < (1 + 1) * 1 - 1 * |1| ∧
    (0 : ℝ) < (1 + 1) * |1| - 1 * |(|1| : ℝ)| ∧
    HasDerivAt (fun x : ℝ => 2 * x) 2 |1| ∧
    (1 : ℝ) * 1 = 1 / 2 * ∑ _j : Unit, (1 : ℝ) * ((1 + 1) * 1) := by
  have hu : ∀ c : ℝ, HasDerivAt (fun c : ℝ => c) 1 c := fun c => hasDerivAt_id' c
  have hge : ∀ (_ : Unit) (x y : ℝ), 0 ≤ y → 0 ≤ (1 + 1) * x - 1 * y →
      ((1 + 1) * x - 1 * y) + 1 / 2 * ∑ _j : Unit, (1 : ℝ) * (2 * y) ≤ 2 * x := fun _ x y _ _ => by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    linarith
  have heq : ∀ (_ : Unit) (x : ℝ), 2 * x = ((1 + 1) * x - 1 * |x|) +
      1 / 2 * ∑ _j : Unit, (1 : ℝ) * (2 * |x|) := fun _ x => by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    ring
  have hV : HasDerivAt (fun x : ℝ => 2 * x) 2 |1| := by
    simpa using (hasDerivAt_id' (|1| : ℝ)).const_mul (2 : ℝ)
  have heuler := exercise_16_13_4 (u := fun c => c) (du := fun _ => 1) hu (β := 1 / 2)
    (fun _ _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ => 1) (fun x _ => 2 * x) (fun x _ => |x|)
    (fun _ => 2) hge heq (fun x _ => abs_nonneg x) () 1 (by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => hV)
  exact ⟨hu, hge, heq, abs_nonneg, by norm_num, by norm_num, by norm_num, hV, heuler⟩

end LucasTree

end Acemoglu.StochasticDynamicProgramming
