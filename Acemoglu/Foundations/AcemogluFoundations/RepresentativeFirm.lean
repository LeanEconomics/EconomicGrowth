/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import MWGProduction

/-!
# The representative firm (Acemoglu §5.4, Theorem 5.4)

* `theorem_5_4`: finitely many firms and `N < ∞` commodities, from MWG Proposition 5.E.1(ii)
  (`MWG.Production.proposition_5_E_1_ii`): the profit-maximising net supplies of the aggregate
  production set `Y = ∑_f Yᶠ` are exactly the sums of the firms' profit-maximising net supplies.
  No convexity is needed.
* `theorem_5_4_countable`: countably (indeed arbitrarily) many firms in a topological vector
  space of commodities, with a continuous linear price functional `p` and the aggregate set
  defined by **summable** families (`repFirm_aggSet`). Summability and continuity of `p` are the
  hypotheses the book omits when it swaps `p · ∑_f yᶠ = ∑_f p · yᶠ`.
* `theorem_5_4_countable_finiteDim`: the case `N < ∞`, countable `F`, `p·y` the dot product.
* `theorem_5_4_printed_false`: with `N = ∞` (sequences, coordinatewise convergence of `∑_f yᶠ`)
  and `p · y = ∑_j p_j y_j`, the "if" direction fails, even with convex production sets: the
  firms `Yᶠ = [0, e_f - e_{f+1}]` each earn zero profit everywhere at `p = (1, 1, …)`, so
  `0 = ∑_f 0` is a sum of profit maximisers, but `e₀ = ∑_f (e_f - e_{f+1}) ∈ Y` earns `1`.
-/

namespace Acemoglu.Foundations

open Filter Topology

section RepresentativeFirm

/-- Acemoglu, Theorem 5.4 (representative firm), MS p. 191, for finitely many firms `J` and
`N < ∞` commodities. With `Y = ∑_f Yᶠ`, for every price vector `p` a net supply `ŷ` maximises
profit on `Y` iff `ŷ = ∑_f ŷᶠ` with each `ŷᶠ` maximising profit on `Yᶠ`. (MWG Proposition
5.E.1(ii); convexity of `Yᶠ`, assumed in the book, is not used.) -/
theorem theorem_5_4 {N J : ℕ} (Ys : Fin J → Set (Fin N → ℝ)) (p : Fin N → ℝ) (ŷ : Fin N → ℝ) :
    ŷ ∈ MWG.Production.supply (MWG.Production.aggSet Ys) p ↔
      ∃ ys : Fin J → Fin N → ℝ, (∀ f, ys f ∈ MWG.Production.supply (Ys f) p) ∧
        ŷ = ∑ f, ys f := by
  rw [MWG.Production.proposition_5_E_1_ii]
  rfl

variable {F E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

/-- Acemoglu, Theorem 5.4, MS p. 191 (proof): the aggregate production set
`Y = {∑_f yᶠ : yᶠ ∈ Yᶠ}`, read with the sum required to converge (unconditionally). -/
def repFirm_aggSet (Ys : F → Set E) : Set E :=
  {y | ∃ ys : F → E, (∀ f, ys f ∈ Ys f) ∧ HasSum ys y}

/-- Acemoglu, Theorem 5.4, MS p. 191: the profit-maximising net supplies `Ŷ(p)` of a production
set `Y` at the continuous linear price functional `p`. -/
def repFirm_supply (p : E →L[ℝ] ℝ) (Y : Set E) : Set E :=
  {y | y ∈ Y ∧ ∀ y' ∈ Y, p y' ≤ p y}

/-- Acemoglu, Theorem 5.4, MS p. 191: the set of (convergent) sums of profit maximisers. -/
def repFirm_aggSupply (p : E →L[ℝ] ℝ) (Ys : F → Set E) : Set E :=
  {y | ∃ ys : F → E, (∀ f, ys f ∈ repFirm_supply p (Ys f)) ∧ HasSum ys y}

/-- Acemoglu, Theorem 5.4 (representative firm), MS p. 191, corrected for countably many firms:
with commodities in a topological vector space, a **continuous** linear price functional `p`, and
`Y` the set of sums of **summable** families `yᶠ ∈ Yᶠ`, a net supply maximises profit on `Y` iff
it is the sum of a summable family of firm-level profit maximisers. -/
theorem theorem_5_4_countable [T2Space E] (Ys : F → Set E) (p : E →L[ℝ] ℝ) :
    repFirm_supply p (repFirm_aggSet Ys) = repFirm_aggSupply p Ys := by
  classical
  ext y
  constructor
  · rintro ⟨⟨ys, hys, hsum⟩, hmax⟩
    refine ⟨ys, fun k => ⟨hys k, fun y' hy' => ?_⟩, hsum⟩
    have hmem : y' - ys k + y ∈ repFirm_aggSet Ys := by
      refine ⟨Function.update ys k y', fun f => ?_, hsum.update k y'⟩
      by_cases hf : f = k
      · subst hf; simpa using hy'
      · simpa [Function.update_of_ne hf] using hys f
    have h := hmax _ hmem
    simp only [map_add, map_sub] at h
    linarith
  · rintro ⟨ys, hys, hsum⟩
    refine ⟨⟨ys, fun f => (hys f).1, hsum⟩, ?_⟩
    rintro y' ⟨ys', hys', hsum'⟩
    exact hasSum_le (fun f => (hys f).2 _ (hys' f)) (hsum'.mapL p) (hsum.mapL p)

/-- The dot product with a fixed price vector as a continuous linear functional. -/
noncomputable def repFirm_dotCLM {N : ℕ} (p : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => p ⬝ᵥ y
      map_add' := fun y y' => dotProduct_add p y y'
      map_smul' := fun c y => by simp [dotProduct_smul] }

/-- Acemoglu, Theorem 5.4, MS p. 191, for `N < ∞` commodities and a countable set `F` of
firms (with `∑_f yᶠ` required to converge): `ŷ ∈ Ŷ(p)` iff `ŷ = ∑_f ŷᶠ` with `ŷᶠ ∈ Ŷᶠ(p)`. -/
theorem theorem_5_4_countable_finiteDim {N : ℕ} [Countable F] (Ys : F → Set (Fin N → ℝ))
    (p : Fin N → ℝ) :
    repFirm_supply (repFirm_dotCLM p) (repFirm_aggSet Ys) =
      repFirm_aggSupply (repFirm_dotCLM p) Ys :=
  theorem_5_4_countable Ys _

/-- The pairing `p · y = ∑_j p_j y_j` with infinitely many commodities, as printed. -/
noncomputable def repFirm_seqPairing (p y : ℕ → ℝ) : ℝ := ∑' j, p j * y j

/-- Profit maximisers for the sequence pairing. -/
def repFirm_seqSupply (p : ℕ → ℝ) (Y : Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  {y | y ∈ Y ∧ ∀ y' ∈ Y, repFirm_seqPairing p y' ≤ repFirm_seqPairing p y}

/-- Sums (coordinatewise convergent) of profit maximisers for the sequence pairing. -/
def repFirm_seqAggSupply (p : ℕ → ℝ) (Ys : ℕ → Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  {y | ∃ ys : ℕ → ℕ → ℝ, (∀ f, ys f ∈ repFirm_seqSupply p (Ys f)) ∧ HasSum ys y}

/-- The vector `e_f - e_{f+1}`. -/
noncomputable def repFirm_step (f : ℕ) : ℕ → ℝ :=
  Pi.single f (1 : ℝ) - Pi.single (f + 1) (1 : ℝ)

theorem repFirm_pairing_single (j : ℕ) :
    repFirm_seqPairing (fun _ => 1) (Pi.single j (1 : ℝ)) = 1 := by
  simp only [repFirm_seqPairing, one_mul]
  exact tsum_pi_single j 1

theorem repFirm_pairing_smul_step (t : ℝ) (f : ℕ) :
    repFirm_seqPairing (fun _ => 1) (t • repFirm_step f) = 0 := by
  simp only [repFirm_seqPairing, one_mul, repFirm_step, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, mul_sub]
  rw [((hasSum_pi_single f (1 : ℝ)).mul_left t).sub
    ((hasSum_pi_single (f + 1) (1 : ℝ)).mul_left t) |>.tsum_eq]
  ring

theorem repFirm_hasSum_step : HasSum repFirm_step (Pi.single 0 (1 : ℝ)) := by
  rw [Pi.hasSum]
  intro j
  have h : HasSum (fun f => repFirm_step f j)
      (∑ f ∈ Finset.range (j + 1), repFirm_step f j) := by
    refine hasSum_sum_of_ne_finset_zero fun f hf => ?_
    simp only [Finset.mem_range, not_lt] at hf
    simp [repFirm_step, show j ≠ f by omega, show j ≠ f + 1 by omega]
  have htel : ∑ f ∈ Finset.range (j + 1), repFirm_step f j =
      (Pi.single 0 (1 : ℝ) : ℕ → ℝ) j - (Pi.single (j + 1) (1 : ℝ) : ℕ → ℝ) j := by
    simp only [repFirm_step, Pi.sub_apply]
    exact Finset.sum_range_sub' (fun f => Pi.single f (1 : ℝ) j) (j + 1)
  rw [htel, Pi.single_eq_of_ne (show j ≠ j + 1 by omega), sub_zero] at h
  exact h

/-- Acemoglu, Theorem 5.4, MS p. 191, **printed version false** for `N = ∞`. With sequences of
commodities, `∑_f yᶠ` converging coordinatewise and profits `p · y = ∑_j p_j y_j`, the "if"
direction fails even for convex `Yᶠ`: there are convex production sets and `p ≥ 0` such that
some sum of firm-level profit maximisers is not profit maximising on `Y = ∑_f Yᶠ`. -/
theorem theorem_5_4_printed_false :
    ¬ ∀ (Ys : ℕ → Set (ℕ → ℝ)), (∀ f, Convex ℝ (Ys f)) → ∀ p : ℕ → ℝ, (∀ j, 0 ≤ p j) →
      repFirm_seqAggSupply p Ys ⊆
        repFirm_seqSupply p {y | ∃ ys : ℕ → ℕ → ℝ, (∀ f, ys f ∈ Ys f) ∧ HasSum ys y} := by
  intro h
  let Ys : ℕ → Set (ℕ → ℝ) := fun f => segment ℝ 0 (repFirm_step f)
  have hzero : ∀ f, ∀ y ∈ Ys f, repFirm_seqPairing (fun _ => 1) y = 0 := by
    intro f y hy
    obtain ⟨t, -, hty⟩ : y ∈ AffineMap.lineMap (0 : ℕ → ℝ) (repFirm_step f) ''
        Set.Icc (0 : ℝ) 1 := by
      rw [← segment_eq_image_lineMap ℝ (0 : ℕ → ℝ)]; exact hy
    rw [← hty, AffineMap.lineMap_apply_module, smul_zero, zero_add]
    exact repFirm_pairing_smul_step t f
  have h0 : (0 : ℕ → ℝ) ∈ repFirm_seqAggSupply (fun _ => 1) Ys := by
    refine ⟨fun _ => 0, fun f => ⟨left_mem_segment ℝ _ _, fun y' hy' => ?_⟩, hasSum_zero⟩
    rw [hzero f y' hy', hzero f 0 (left_mem_segment ℝ _ _)]
  have hmem := h Ys (fun f => convex_segment _ _) (fun _ => 1) (fun _ => zero_le_one) h0
  have hle := hmem.2 (Pi.single 0 1)
    ⟨repFirm_step, fun f => right_mem_segment ℝ _ _, repFirm_hasSum_step⟩
  rw [repFirm_pairing_single] at hle
  simp [repFirm_seqPairing] at hle
  linarith

end RepresentativeFirm

end Acemoglu.Foundations
