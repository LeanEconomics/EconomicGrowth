/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.SocialChoice

/-!
# Voting, the Condorcet paradox and the median voter (Acemoglu, Sections 22.6.3–22.6.4)

Acemoglu, *Introduction to Modern Economic Growth*, Sections 22.6.3–22.6.4 (pp. 981–985) and
Exercises 22.20–22.24 (pp. 1015–1017).

Voters `i : H` (finite) have indirect utilities `U i : P → V` over policies (`V` any linear
order: `ℝ` in the book, `ℕ` in the computed examples). Under sincere voting (A2), `p` beats
`q` in a pairwise vote (`socialChoice_Beats`) when more voters strictly prefer `p` to `q` than
`q` to `p`; a Condorcet winner beats every other policy (Definition 22.1).

* Example 22.1 (the Condorcet paradox): `example_22_1`. Exercise 22.21: for none of the six
  orderings of `{a, b, c}` is the profile single peaked (`exercise_22_21`).
* Definition 22.2 (`socialChoice_SinglePeaked`), its equivalence with strict quasi-concavity
  (`definition_22_2_iff_quasiconcave`), sufficiency of strict concavity
  (`definition_22_2_of_strictConcave`) and that concavity is not necessary
  (`definition_22_2_not_concave`).
* Theorem 22.2 (the median voter theorem, H odd): `theorem_22_2`, via MWG Proposition 21.D.1.
  The printed proof's coalition `{i : pₘ < p(αᵢ)}` is not a majority
  (`theorem_22_2_proof_printed_false`); it must be `{i : p(αᵢ) ≥ pₘ}`. Exercise 22.23 (H even):
  `exercise_22_23` and `exercise_22_23_no_strict_winner`.
* Theorem 22.3 (sincere voting is weakly dominant in a pairwise vote; the median wins):
  `theorem_22_3_dominant`, `theorem_22_3`.
* Example 22.2 and Exercises 22.22(1) = 22.24 (SPNE of the two-stage agenda):
  `example_22_2`, `exercise_22_22_1`, `exercise_22_22_1_all_outcomes`. Exercise 22.22(2):
  the sophisticated (stagewise undominated) outcome of an `M`-stage amendment agenda is the
  median bliss point (`exercise_22_22_2`); "the unique SPNE" is false as printed
  (`exercise_22_22_2_printed_false`).
* Example 22.3 (strategic voting and agenda setting): `example_22_3`.
* Exercise 22.20: (1) `exercise_22_20_1` (corrected: four rules, two of them not dictatorial) and
  `exercise_22_20_1_printed_false`, (2) `exercise_22_20_2`, (3) `exercise_22_20_3`,
  (4) `exercise_22_20_4`, `exercise_22_20_4_arrow`, (5) `exercise_22_20_5`,
  (6) `exercise_22_20_6`.
-/

namespace Acemoglu.PoliticalEconomy

open Kreps.ChoicePreferenceUtility MWG.SocialChoice Finset

section Majority

variable {H P V : Type*} [Fintype H] [LinearOrder V]

/-- Acemoglu, Section 22.6.3, MS p. 982 (A1–A2): the number of voters who strictly prefer `p`
to `q`, hence vote for `p` when voting sincerely. -/
abbrev socialChoice_support (U : H → P → V) (p q : P) : ℕ :=
  (univ.filter fun i => U i q < U i p).card

/-- Acemoglu, Section 22.6.3, MS p. 982: under sincere majoritarian voting, `p` beats `q` in a
pairwise vote. -/
abbrev socialChoice_Beats (U : H → P → V) (p q : P) : Prop :=
  socialChoice_support U q p < socialChoice_support U p q

/-- **Definition 22.1** (Acemoglu, MS p. 982): a Condorcet winner beats every other feasible
policy in a pairwise vote. -/
abbrev definition_22_1 (U : H → P → V) (p : P) : Prop :=
  ∀ q, q ≠ p → socialChoice_Beats U p q

/-- Beating is asymmetric. -/
theorem socialChoice_beats_asymm {U : H → P → V} {p q : P} (h : socialChoice_Beats U p q) :
    ¬socialChoice_Beats U q p := fun h' => lt_asymm h h'

/-- The profile of relations `p ≿ᵢ q ↔ U i q ≤ U i p` induced by utilities. -/
def socialChoice_rel (U : H → P → V) : Profile H P := fun i a b => U i b ≤ U i a

omit [Fintype H] in
theorem socialChoice_rel_strict (U : H → P → V) (i : H) (a b : P) :
    Strict (socialChoice_rel U i) a b ↔ U i b < U i a := by
  simp only [Strict, socialChoice_rel, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

omit [Fintype H] in
theorem socialChoice_rel_rational (U : H → P → V) (i : H) : Rational (socialChoice_rel U i) :=
  ⟨fun a b => le_total (U i b) (U i a), fun _ _ _ h1 h2 => h2.trans h1⟩

/-- MWG's majority relation of the induced profile: `p` is not defeated by `q`. -/
theorem socialChoice_majorityRel_iff (U : H → P → V) (p q : P) :
    majorityRel (socialChoice_rel U) p q ↔ ¬socialChoice_Beats U q p := by
  classical
  rw [majorityRel_iff, socialChoice_Beats, not_lt, socialChoice_support, socialChoice_support]
  simp only [socialChoice_rel_strict]

end Majority

section SinglePeaked

variable {P V : Type*} [LinearOrder P] [LinearOrder V]

/-- **Definition 22.2** (Acemoglu, MS p. 982): the preferences `u` of a voter with bliss point
`b` are single peaked: for `p'' < p' ≤ b` or `p'' > p' ≥ b`, `u p'' < u p'`. -/
abbrev socialChoice_SinglePeaked (u : P → V) (b : P) : Prop :=
  ∀ p'' p', (p'' < p' ∧ p' ≤ b) ∨ (b ≤ p' ∧ p' < p'') → u p'' < u p'

/-- Under Definition 22.2 the bliss point is the unique best policy. -/
theorem socialChoice_SinglePeaked.bliss {u : P → V} {b : P} (h : socialChoice_SinglePeaked u b)
    {q : P} (hq : q ≠ b) : u q < u b := by
  rcases lt_or_gt_of_ne hq with hl | hl
  · exact h q b (Or.inl ⟨hl, le_rfl⟩)
  · exact h q b (Or.inr ⟨le_rfl, hl⟩)

/-- Definition 22.2 is MWG's peak (Definition 21.D.3) for the induced relation. -/
theorem socialChoice_SinglePeaked.isPeak {u : P → V} {b : P}
    (h : socialChoice_SinglePeaked u b) : IsPeak (fun x y => u y ≤ u x) b := by
  intro y z
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have := h y z (Or.inl ⟨h2, h1⟩)
    exact ⟨this.le, not_le.2 this⟩
  · have := h y z (Or.inr ⟨h1, h2⟩)
    exact ⟨this.le, not_le.2 this⟩

/-- A policy strictly between two others is not the worst of a single-peaked preference. -/
theorem socialChoice_SinglePeaked.middle {u : P → V} {b : P} (h : socialChoice_SinglePeaked u b)
    {a m c : P} (ham : a < m) (hmc : m < c) : u a < u m ∨ u c < u m := by
  by_cases hmb : m ≤ b
  · exact Or.inl (h a m (Or.inl ⟨ham, hmb⟩))
  · exact Or.inr (h c m (Or.inr ⟨(not_le.1 hmb).le, hmc⟩))

/-- **Definition 22.2** (Acemoglu, MS p. 982), "single-peakedness is equivalent to strict
quasi-concavity": for a preference with a unique bliss point `b`, Definition 22.2 holds iff
`u q > min (u p) (u r)` whenever `p < q < r`. -/
theorem definition_22_2_iff_quasiconcave {u : P → V} {b : P} (hb : ∀ q, q ≠ b → u q < u b) :
    socialChoice_SinglePeaked u b ↔ ∀ p q r, p < q → q < r → min (u p) (u r) < u q := by
  constructor
  · intro h p q r hpq hqr
    rcases h.middle hpq hqr with h' | h'
    · exact min_lt_of_left_lt h'
    · exact min_lt_of_right_lt h'
  · intro h p'' p' hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases eq_or_lt_of_le h2 with e | e
      · subst e
        exact hb p'' (ne_of_lt h1)
      · have := h p'' p' b h1 e
        rcases lt_or_ge (u p'') (u b) with hl | hl
        · rwa [min_eq_left hl.le] at this
        · exact absurd (hb p'' (ne_of_lt (h1.trans e))) (not_lt.2 hl)
    · rcases eq_or_lt_of_le h1 with e | e
      · subst e
        exact hb p'' (ne_of_gt h2)
      · have := h b p' p'' e h2
        rcases lt_or_ge (u p'') (u b) with hl | hl
        · rwa [min_eq_right hl.le] at this
        · exact absurd (hb p'' (ne_of_gt (e.trans h2))) (not_lt.2 hl)

end SinglePeaked

section Concavity

/-- **Definition 22.2** (Acemoglu, MS p. 982), "strict concavity is sufficient": the restriction
of a strictly concave `f : ℝ → ℝ` to a set of policies `S ⊆ ℝ` with a unique best policy `b`
is single peaked at `b`. -/
theorem definition_22_2_of_strictConcave {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ Set.univ f)
    {S : Set ℝ} {b : S} (hb : ∀ q : S, q ≠ b → f q < f b) :
    socialChoice_SinglePeaked (fun q : S => f q) b := by
  refine (definition_22_2_iff_quasiconcave hb).2 fun p q r hpq hqr => ?_
  have hpq' : (p : ℝ) < q := hpq
  have hqr' : (q : ℝ) < r := hqr
  set t := ((r : ℝ) - q) / (r - p) with ht
  have hrp : (0 : ℝ) < r - p := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hrp
  have ht1 : 0 < 1 - t := by
    rw [ht, one_sub_div hrp.ne']
    exact div_pos (by linarith) hrp
  have hq : t • (p : ℝ) + (1 - t) • (r : ℝ) = q := by
    simp only [smul_eq_mul, ht]
    field_simp
    ring
  have hne : (p : ℝ) ≠ r := by linarith
  have := hf.2 (Set.mem_univ (p : ℝ)) (Set.mem_univ (r : ℝ)) hne ht0 ht1 (by ring)
  rw [hq, smul_eq_mul, smul_eq_mul] at this
  rcases le_total (f p) (f r) with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

/-- The single-peaked utility `0, 1, 3` on the policies `0 < 1 < 2`. -/
def socialChoice_convexPeak : Fin 3 → ℝ := ![0, 1, 3]

/-- **Definition 22.2** (Acemoglu, MS p. 982), "strict concavity is not necessary": the utility
`0, 1, 3` on the policies `0 < 1 < 2` is single peaked (at `2`) but agrees with no concave
function on `ℝ`. -/
theorem definition_22_2_not_concave :
    socialChoice_SinglePeaked socialChoice_convexPeak 2 ∧
      ¬∃ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f ∧ ∀ k : Fin 3, f k = socialChoice_convexPeak k := by
  refine ⟨fun p'' p' h => ?_, ?_⟩
  · fin_cases p'' <;> fin_cases p' <;> simp_all [socialChoice_convexPeak]
  · rintro ⟨f, hf, hk⟩
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    simp only [socialChoice_convexPeak, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have := hf.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [h0, h1, h2] at this

end Concavity

section MedianVoter

variable {H P V : Type*} [Fintype H] [LinearOrder P] [LinearOrder V]

open Classical in
/-- **Theorem 22.2 (the Median Voter Theorem)** (Acemoglu, MS p. 983). With an odd number of
voters, each with single-peaked preferences and bliss point `bliss i`, the bliss point of a
median voter is a Condorcet winner; it is the only Condorcet winner, and the only stable point
of open-agenda majoritarian voting (A1–A3): the only policy that no other policy beats. Every
median voter has the same bliss point. -/
theorem theorem_22_2 {U : H → P → V} {bliss : H → P}
    (hSP : ∀ i, socialChoice_SinglePeaked (U i) (bliss i)) (hodd : Odd (Fintype.card H)) :
    ∃ pm, definition_22_1 U pm ∧ (∃ m, IsMedianAgent bliss m ∧ bliss m = pm) ∧
      (∀ m, IsMedianAgent bliss m → bliss m = pm) ∧
      (∀ q, definition_22_1 U q → q = pm) ∧
      ∀ q, (∀ q', ¬socialChoice_Beats U q' q) ↔ q = pm := by
  have hne : Nonempty H := Fintype.card_pos_iff.1 hodd.pos
  have hwin : ∀ m, IsMedianAgent bliss m → definition_22_1 U (bliss m) := by
    intro m hm q hq
    have := (proposition_21_D_1 (p := socialChoice_rel U) (fun i => (hSP i).isPeak) hm).2
      hodd q hq
    simp only [socialChoice_rel_strict] at this
    convert this
  have huniq : ∀ p q, definition_22_1 U p → definition_22_1 U q → q = p := by
    intro p q hp hq
    by_contra hne
    exact socialChoice_beats_asymm (hp q hne) (hq p (Ne.symm hne))
  obtain ⟨m, hm⟩ := median_exists bliss
  refine ⟨bliss m, hwin m hm, ⟨m, hm, rfl⟩, fun m' hm' => huniq _ _ (hwin m hm) (hwin m' hm'),
    fun q hq => huniq _ _ (hwin m hm) hq, fun q => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hq
    exact h _ (hwin m hm q hq)
  · rintro rfl q' hq'
    by_cases e : q' = bliss m
    · subst e
      exact lt_irrefl _ hq'
    · exact socialChoice_beats_asymm (hwin m hm q' e) hq'

/-- **Theorem 22.2**, non-vacuity: three voters with bliss points `0, 1, 2` on `Fin 3`
(utility `2` minus distance) are single peaked, and the median bliss point `1` is the Condorcet
winner. -/
theorem theorem_22_2_nonvacuous :
    ∀ i : Fin 3, socialChoice_SinglePeaked (![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]] i : Fin 3 → ℕ) i ∧
      definition_22_1 (![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]] : Fin 3 → Fin 3 → ℕ) 1 := by
  decide

/-- **Theorem 22.2, proof** (Acemoglu, MS p. 983) as printed is false: with three voters with
bliss points `0, 1, 2`, the median bliss point is `1` but the voters with `pₘ < p(αᵢ)` are a
minority; the supporting majority is `{i : p(αᵢ) ≥ pₘ}`. -/
theorem theorem_22_2_proof_printed_false :
    IsMedianAgent (fun i : Fin 3 => i) 1 ∧
      2 * (univ.filter fun i : Fin 3 => (1 : Fin 3) < i).card < Fintype.card (Fin 3) ∧
      Fintype.card (Fin 3) < 2 * (univ.filter fun i : Fin 3 => (1 : Fin 3) ≤ i).card := by
  refine ⟨?_, by decide, by decide⟩
  unfold IsMedianAgent
  decide

/-- **Exercise 22.23** (Acemoglu, MS p. 1017): Theorem 22.2 for any number of voters (in
particular `H` even): the bliss point of every median voter (at least half the bliss points
weakly on each side) is not beaten by any policy, and a Condorcet winner, if one exists, is a
policy no other policy beats. -/
theorem exercise_22_23 [Nonempty H] {U : H → P → V} {bliss : H → P}
    (hSP : ∀ i, socialChoice_SinglePeaked (U i) (bliss i)) :
    ∃ m, IsMedianAgent bliss m ∧ ∀ m', IsMedianAgent bliss m' →
      ∀ q, ¬socialChoice_Beats U q (bliss m') := by
  obtain ⟨m, hm⟩ := median_exists bliss
  refine ⟨m, hm, fun m' hm' q => ?_⟩
  have := (proposition_21_D_1 (p := socialChoice_rel U) (fun i => (hSP i).isPeak) hm').1 q
  exact (socialChoice_majorityRel_iff U _ _).1 this

/-- **Exercise 22.23** (Acemoglu, MS p. 1017): with an even number of voters a Condorcet winner
in the strict sense of Definition 22.1 need not exist: two voters with bliss points `0` and `1`
on `{0, 1}`. Both bliss points are median and neither beats the other. -/
theorem exercise_22_23_no_strict_winner :
    (∀ i : Fin 2, socialChoice_SinglePeaked (fun p : Fin 2 => if p = i then 1 else 0) i) ∧
      ¬∃ p : Fin 2, definition_22_1 (fun i : Fin 2 => fun p : Fin 2 => if p = i then 1 else 0)
        p := by
  refine ⟨by decide, ?_⟩
  unfold definition_22_1
  decide

end MedianVoter

section StrategicVoting

variable {H P V : Type*} [Fintype H] [LinearOrder V]

/-- Acemoglu, A2′, MS p. 984: the majoritarian voting rule `V^M` for a pairwise contest between
`p'` and `p''`, given votes `v i = true` (for `p'`) or `false` (for `p''`): `p'` is picked when it
receives more votes. -/
def socialChoice_majorityRule (p' p'' : P) (v : H → Bool) : P :=
  if (univ.filter fun i => v i = false).card < (univ.filter fun i => v i = true).card then p'
  else p''

theorem socialChoice_majorityRule_cases (p' p'' : P) (v : H → Bool) :
    socialChoice_majorityRule p' p'' v = p' ∨ socialChoice_majorityRule p' p'' v = p'' := by
  unfold socialChoice_majorityRule
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Changing one's vote from `p''` to `p'` cannot turn a win of `p'` into a loss. -/
theorem socialChoice_majorityRule_mono [DecidableEq H] (p' p'' : P) (v : H → Bool) (i : H)
    (h : socialChoice_majorityRule p' p'' (Function.update v i false) = p') (hne : p' ≠ p'') :
    socialChoice_majorityRule p' p'' (Function.update v i true) = p' := by
  unfold socialChoice_majorityRule at h ⊢
  split_ifs at h with h1
  · rw [ite_eq_left]
    have s1 : (univ.filter fun j => Function.update v i true j = false) ⊆
        univ.filter fun j => Function.update v i false j = false := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_cases hji : j = i
      · subst hji
        simp at hj
      · rwa [Function.update_of_ne hji] at hj ⊢
    have s2 : (univ.filter fun j => Function.update v i false j = true) ⊆
        univ.filter fun j => Function.update v i true j = true := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_cases hji : j = i
      · subst hji
        simp at hj
      · rwa [Function.update_of_ne hji] at hj ⊢
    exact (card_le_card s1).trans_lt (h1.trans_le (card_le_card s2))
  · exact absurd h.symm hne

/-- **Theorem 22.3** (Acemoglu, MS p. 984), first part: in a pairwise majoritarian vote,
sincere voting (vote for `p'` iff `U i p'' ≤ U i p'`) is a weakly dominant strategy: whatever
the others' votes `v`, no other vote gives voter `i` a strictly better outcome. -/
theorem theorem_22_3_dominant [DecidableEq H] (U : H → P → V) (p' p'' : P) (i : H)
    (v : H → Bool) (b : Bool) :
    U i (socialChoice_majorityRule p' p'' (Function.update v i b)) ≤
      U i (socialChoice_majorityRule p' p'' (Function.update v i (decide (U i p'' ≤ U i p')))) := by
  by_cases hne : p' = p''
  · subst hne
    have hc : ∀ w : H → Bool, socialChoice_majorityRule p' p' w = p' := fun w => by
      unfold socialChoice_majorityRule
      split_ifs <;> rfl
    simp only [hc, le_refl]
  have mono := socialChoice_majorityRule_mono p' p'' v i
  by_cases hs : U i p'' ≤ U i p'
  · simp only [hs, decide_true]
    cases b
    · rcases socialChoice_majorityRule_cases p' p'' (Function.update v i false) with h | h
      · simp only [h, mono h hne, le_refl]
      · rcases socialChoice_majorityRule_cases p' p'' (Function.update v i true) with h' | h'
        · simp only [h, h', hs]
        · simp only [h, h', le_refl]
    · exact le_rfl
  · have hs' : U i p' < U i p'' := not_le.1 hs
    simp only [hs, decide_false]
    cases b
    · exact le_rfl
    · rcases socialChoice_majorityRule_cases p' p'' (Function.update v i false) with h | h
      · simp only [h, mono h hne, le_refl]
      · rcases socialChoice_majorityRule_cases p' p'' (Function.update v i true) with h' | h'
        · simp only [h, h', hs'.le]
        · simp only [h, h', le_refl]

/-- **Theorem 22.3 (the MVT with strategic voting)** (Acemoglu, MS p. 984), second part: when
every voter votes sincerely in a contest between the median bliss point `pₘ` and any other
policy `q`, `pₘ` wins (by Theorem 22.2, H odd, single-peaked preferences). -/
theorem theorem_22_3 [LinearOrder P] {U : H → P → V} {bliss : H → P}
    (hSP : ∀ i, socialChoice_SinglePeaked (U i) (bliss i)) (hodd : Odd (Fintype.card H)) :
    ∃ pm, definition_22_1 U pm ∧ ∀ q, socialChoice_majorityRule pm q
      (fun i => decide (U i q ≤ U i pm)) = pm := by
  obtain ⟨pm, hpm, -⟩ := theorem_22_2 hSP hodd
  refine ⟨pm, hpm, fun q => ?_⟩
  by_cases hq : q = pm
  · subst hq
    unfold socialChoice_majorityRule
    split_ifs <;> rfl
  have hb := hpm q hq
  unfold socialChoice_Beats socialChoice_support at hb
  unfold socialChoice_majorityRule
  rw [ite_eq_left]
  have s1 : (univ.filter fun i => decide (U i q ≤ U i pm) = false) ⊆
      univ.filter fun i => U i pm < U i q := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not, not_le] at hi ⊢
    exact hi
  have s2 : (univ.filter fun i => U i q < U i pm) ⊆
      univ.filter fun i => decide (U i q ≤ U i pm) = true := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hi ⊢
    exact hi.le
  exact (card_le_card s1).trans_lt (hb.trans_le (card_le_card s2))

end StrategicVoting

section CondorcetParadox

/-- Acemoglu, Example 22.1, MS p. 981: the Condorcet profile with `a, b, c = 0, 1, 2`:
`a ≻₁ c ≻₁ b`, `b ≻₂ a ≻₂ c`, `c ≻₃ b ≻₃ a` (utilities are ranks). -/
def socialChoice_condorcetU : Fin 3 → Fin 3 → ℕ := ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]]

/-- **Example 22.1 (the Condorcet paradox)** (Acemoglu, MS pp. 981–982): `b` beats `a`, `c` beats
`b` and `a` beats `c`, so open-agenda voting cycles and there is no Condorcet winner. -/
theorem example_22_1 :
    socialChoice_Beats socialChoice_condorcetU 1 0 ∧
      socialChoice_Beats socialChoice_condorcetU 2 1 ∧
      socialChoice_Beats socialChoice_condorcetU 0 2 ∧
      ∀ p, ¬definition_22_1 socialChoice_condorcetU p := by
  unfold definition_22_1
  decide

/-- Three voters whose worst policies `x`, `y`, `z` are distinct cannot all be single peaked
for the same ordering: one of `x, y, z` lies between the other two. -/
theorem socialChoice_not_all_singlePeaked {P V : Type*} [LinearOrder P] [LinearOrder V]
    {u v w : P → V} {x y z : P} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hu : ∀ t, u x ≤ u t) (hv : ∀ t, v y ≤ v t) (hw : ∀ t, w z ≤ w t) :
    ¬((∃ b, socialChoice_SinglePeaked u b) ∧ (∃ b, socialChoice_SinglePeaked v b) ∧
      ∃ b, socialChoice_SinglePeaked w b) := by
  rintro ⟨⟨bu, hbu⟩, ⟨bv, hbv⟩, ⟨bw, hbw⟩⟩
  have worst : ∀ {f : P → V} {b m : P}, socialChoice_SinglePeaked f b → (∀ t, f m ≤ f t) →
      ∀ {a c : P}, a < m → m < c → False := by
    intro f b m hf hm a c h1 h2
    rcases hf.middle h1 h2 with h | h
    · exact absurd (hm a) (not_le.2 h)
    · exact absurd (hm c) (not_le.2 h)
  rcases three_middle hxy hxz hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩
  · exact worst hbv hv h1 h2
  · exact worst hbv hv h1 h2
  · exact worst hbu hu h1 h2
  · exact worst hbu hu h1 h2
  · exact worst hbw hw h1 h2
  · exact worst hbw hw h1 h2

/-- **Exercise 22.21** (Acemoglu, MS p. 1016) and the claim on p. 983: for every ordering of
`{a, b, c}`, the preferences of at least one voter of the Condorcet profile are not single
peaked (the worst policies of voters `1, 2, 3` are `b, c, a`). -/
theorem exercise_22_21 (L : LinearOrder (Fin 3)) :
    ¬∀ i, ∃ b, @socialChoice_SinglePeaked (Fin 3) ℕ L _ (socialChoice_condorcetU i) b := by
  intro h
  exact @socialChoice_not_all_singlePeaked (Fin 3) ℕ L _ _ _ _ 1 2 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ⟨h 0, h 1, h 2⟩

end CondorcetParadox

section Agendas

variable {H P V : Type*} [Fintype H] [LinearOrder V]

/-- The sophisticated outcome of an amendment agenda (Acemoglu, Example 22.2 and Exercise
22.22, MS pp. 985 and 1016–1017): the incumbent `w` faces the challengers in order; at each
stage every voter votes sincerely between the two continuation outcomes (the weakly dominant
vote at that stage, Theorem 22.3), and the challenger wins only if its continuation outcome
beats the incumbent's. -/
def socialChoice_agendaOutcome (U : H → P → V) : P → List P → P
  | w, [] => w
  | w, q :: rest =>
    if socialChoice_Beats U (socialChoice_agendaOutcome U q rest)
        (socialChoice_agendaOutcome U w rest) then socialChoice_agendaOutcome U q rest
    else socialChoice_agendaOutcome U w rest

/-- If the agenda contains a Condorcet winner, the sophisticated agenda outcome is that winner
(no transitivity of majority voting is needed). -/
theorem socialChoice_agendaOutcome_condorcet {U : H → P → V} {pm : P}
    (hpm : definition_22_1 U pm) (R : List P) :
    ∀ w, pm ∈ w :: R → socialChoice_agendaOutcome U w R = pm := by
  induction R with
  | nil =>
    intro w hw
    have e : pm = w := by simpa using hw
    rw [e]
    rfl
  | cons q rest ih =>
    intro w hw
    simp only [socialChoice_agendaOutcome]
    have hw' : pm = w ∨ pm = q ∨ pm ∈ rest := by simpa using hw
    rcases hw' with h | h | h
    · have e1 : socialChoice_agendaOutcome U w rest = pm := ih w (by simp [h])
      rw [e1]
      by_cases hq : socialChoice_agendaOutcome U q rest = pm
      · rw [hq, ite_eq_right (lt_irrefl _)]
      · rw [ite_eq_right (socialChoice_beats_asymm (hpm _ hq))]
    · have e1 : socialChoice_agendaOutcome U q rest = pm := ih q (by simp [h])
      rw [e1]
      by_cases hw2 : socialChoice_agendaOutcome U w rest = pm
      · rw [hw2, ite_eq_right (lt_irrefl _)]
      · rw [ite_eq_left (hpm _ hw2)]
    · rw [ih q (by simp [h]), ih w (by simp [h]), ite_eq_right (lt_irrefl _)]

/-- **Exercise 22.22(2)** (Acemoglu, MS pp. 1016–1017), corrected: with an odd number of voters
with single-peaked preferences, the `M − 1`-stage amendment agenda `p₁` vs `p₂`, the winner vs
`p₃`, …, over all policies, played in stagewise weakly undominated (sophisticated) votes,
implements the median bliss point. -/
theorem exercise_22_22_2 [LinearOrder P] {U : H → P → V} {bliss : H → P}
    (hSP : ∀ i, socialChoice_SinglePeaked (U i) (bliss i)) (hodd : Odd (Fintype.card H))
    (p₁ : P) (R : List P) (hall : ∀ p, p ∈ p₁ :: R) :
    ∃ m, IsMedianAgent bliss m ∧ socialChoice_agendaOutcome U p₁ R = bliss m := by
  obtain ⟨pm, hpm, ⟨m, hm, rfl⟩, -⟩ := theorem_22_2 hSP hodd
  exact ⟨m, hm, socialChoice_agendaOutcome_condorcet hpm R p₁ (hall _)⟩

/-- Acemoglu, Example 22.2, MS p. 985: `a ≻₁ b ≻₁ c`, `b ≻₂ c ≻₂ a`, `c ≻₃ b ≻₃ a`, with
`a, b, c = 0, 1, 2`. -/
def socialChoice_example222U : Fin 3 → Fin 3 → ℕ := ![![2, 1, 0], ![0, 2, 1], ![0, 1, 2]]

/-- A voter's strategy in the two-stage agenda of Example 22.2: the first-round vote (`true` =
`a`, `false` = `b`), the vote in the subgame `a` vs `c` (`true` = `a`) and the vote in the
subgame `b` vs `c` (`true` = `b`). -/
abbrev socialChoice_TwoStageStrategy := Bool × Bool × Bool

/-- Majority among three votes. -/
def socialChoice_maj3 (v : Fin 3 → Bool) : Bool := decide (2 ≤ (univ.filter fun i => v i).card)

/-- The outcome of the two-stage agenda (`a` vs `b`, then the winner vs `c`). -/
def socialChoice_twoStageOutcome (σ : Fin 3 → socialChoice_TwoStageStrategy) : Fin 3 :=
  if socialChoice_maj3 fun i => (σ i).1 then
    (if socialChoice_maj3 fun i => (σ i).2.1 then 0 else 2)
  else (if socialChoice_maj3 fun i => (σ i).2.2 then 1 else 2)

/-- A subgame perfect Nash equilibrium of the two-stage agenda with utilities `U`: Nash in each
second-round subgame (`a` vs `c`, `b` vs `c`) and Nash in the whole game. -/
abbrev socialChoice_IsTwoStageSPNE (U : Fin 3 → Fin 3 → ℕ)
    (σ : Fin 3 → socialChoice_TwoStageStrategy) : Prop :=
  (∀ i b, U i (if socialChoice_maj3 (Function.update (fun j => (σ j).2.1) i b) then 0 else 2) ≤
      U i (if socialChoice_maj3 (fun j => (σ j).2.1) then 0 else 2)) ∧
    (∀ i b, U i (if socialChoice_maj3 (Function.update (fun j => (σ j).2.2) i b) then 1 else 2) ≤
      U i (if socialChoice_maj3 (fun j => (σ j).2.2) then 1 else 2)) ∧
    ∀ i s, U i (socialChoice_twoStageOutcome (Function.update σ i s)) ≤
      U i (socialChoice_twoStageOutcome σ)

/-- Sincere voting in both rounds of Example 22.2: first-round votes `a`, `b`, `b`; sincere
votes in both second-round subgames. -/
def socialChoice_sincere222 : Fin 3 → socialChoice_TwoStageStrategy :=
  ![(true, true, true), (false, false, true), (false, false, false)]

/-- **Example 22.2** (Acemoglu, MS p. 985): the preferences are single peaked for `a < b < c`;
`b` is the Condorcet winner; sincere voting in the two-stage agenda yields `b`; but if voter `3`
deviates in the first round to `a`, the outcome is `c`, voter `3`'s bliss point, so sincere
first-round voting is not an equilibrium. -/
theorem example_22_2 :
    (∀ i, socialChoice_SinglePeaked (socialChoice_example222U i) i) ∧
      definition_22_1 socialChoice_example222U 1 ∧
      socialChoice_twoStageOutcome socialChoice_sincere222 = 1 ∧
      socialChoice_twoStageOutcome
        (Function.update socialChoice_sincere222 2 (true, false, false)) = 2 ∧
      socialChoice_example222U 2 1 < socialChoice_example222U 2 2 := by
  unfold definition_22_1
  decide

/-- The stagewise-undominated profile of Exercise 22.22(1): second-round votes are sincere,
first-round votes are sincere over the continuation outcomes (`a` leads to `c`, `b` to `b`):
voters `1` and `2` vote `b`, voter `3` votes `a`. -/
def socialChoice_spne222 : Fin 3 → socialChoice_TwoStageStrategy :=
  ![(false, true, true), (false, false, true), (true, false, false)]

/-- A voter's strategy is stagewise weakly undominated (sophisticated): sincere in each
second-round subgame, and in the first round sincere over the continuation outcomes (the
sincere majority outcomes of the two subgames). -/
abbrev socialChoice_IsSophisticated222 (U : Fin 3 → Fin 3 → ℕ) (i : Fin 3)
    (s : socialChoice_TwoStageStrategy) : Prop :=
  s.2.1 = decide (U i 2 < U i 0) ∧ s.2.2 = decide (U i 2 < U i 1) ∧
    s.1 = decide
      (U i (if socialChoice_maj3 (fun j => decide (U j 2 < U j 1)) then 1 else 2) <
        U i (if socialChoice_maj3 (fun j => decide (U j 2 < U j 0)) then 0 else 2))

/-- **Exercise 22.22(1) = Exercise 22.24** (Acemoglu, MS pp. 1016–1017): in the two-stage agenda
of Example 22.2 the profile in which voters `1`, `2` vote `b` and voter `3` votes `a` in the
first round, with sincere second-round votes, is a subgame perfect Nash equilibrium with
outcome `b` (the median bliss point); it is the unique profile of stagewise weakly undominated
strategies. -/
theorem exercise_22_22_1 :
    socialChoice_IsTwoStageSPNE socialChoice_example222U socialChoice_spne222 ∧
      socialChoice_twoStageOutcome socialChoice_spne222 = 1 ∧
      ∀ i s, socialChoice_IsSophisticated222 socialChoice_example222U i s ↔
        s = socialChoice_spne222 i := by
  decide

/-- **Exercise 22.24** (Acemoglu, MS p. 1017), a duplicate of Exercise 22.22(1): the subgame
perfect equilibrium of the game of Example 22.2 in stagewise undominated strategies. -/
theorem exercise_22_24 :
    socialChoice_IsTwoStageSPNE socialChoice_example222U socialChoice_spne222 ∧
      socialChoice_twoStageOutcome socialChoice_spne222 = 1 ∧
      ∀ i s, socialChoice_IsSophisticated222 socialChoice_example222U i s ↔
        s = socialChoice_spne222 i :=
  exercise_22_22_1

/-- The profile in which everybody votes `a` in the first round and `a` in the subgame `a` vs
`c` (and sincerely in `b` vs `c`). -/
def socialChoice_allA222 : Fin 3 → socialChoice_TwoStageStrategy :=
  ![(true, true, true), (true, true, true), (true, true, false)]

/-- The profile in which everybody votes `a` in the first round and `c` in the subgame `a` vs
`c` (and sincerely in `b` vs `c`). -/
def socialChoice_allC222 : Fin 3 → socialChoice_TwoStageStrategy :=
  ![(true, false, true), (true, false, true), (true, false, false)]

/-- **Exercise 22.22(1)** (Acemoglu, MS p. 1016): the subgame perfect equilibria of the voting
game are not unique: unanimous votes make nobody pivotal, and each of `a`, `b`, `c` is the
outcome of some SPNE. -/
theorem exercise_22_22_1_all_outcomes :
    socialChoice_IsTwoStageSPNE socialChoice_example222U socialChoice_allA222 ∧
      socialChoice_twoStageOutcome socialChoice_allA222 = 0 ∧
      socialChoice_IsTwoStageSPNE socialChoice_example222U socialChoice_allC222 ∧
      socialChoice_twoStageOutcome socialChoice_allC222 = 2 := by
  decide

/-- **Exercise 22.22(2)** (Acemoglu, MS p. 1017) as printed ("the unique subgame perfect Nash
equilibrium implements the bliss point of the median voter") is false: in the case `M = 3`
of Example 22.2 (single-peaked, `H = 3`) there is an SPNE with outcome `c`, while the
median bliss point is `b`. The corrected statement is `exercise_22_22_2`. -/
theorem exercise_22_22_2_printed_false :
    (∀ i, socialChoice_SinglePeaked (socialChoice_example222U i) i) ∧
      IsMedianAgent (fun i : Fin 3 => i) 1 ∧
      ¬∀ σ, socialChoice_IsTwoStageSPNE socialChoice_example222U σ →
        socialChoice_twoStageOutcome σ = 1 := by
  refine ⟨by decide, by unfold IsMedianAgent; decide, fun h => ?_⟩
  have := h socialChoice_allC222 exercise_22_22_1_all_outcomes.2.2.1
  rw [exercise_22_22_1_all_outcomes.2.2.2] at this
  exact absurd this (by decide)

/-- Sincere voting in the agenda `a` vs `b`, then the winner vs `c` (Example 22.3). -/
def socialChoice_sincereAgendaOutcome (U : Fin 3 → Fin 3 → ℕ) (v1 : Fin 3 → Bool) : Fin 3 :=
  if socialChoice_maj3 v1 then
    (if socialChoice_maj3 (fun i => decide (U i 2 < U i 0)) then 0 else 2)
  else (if socialChoice_maj3 (fun i => decide (U i 2 < U i 1)) then 1 else 2)

/-- **Example 22.3** (Acemoglu, MS p. 985), for the Condorcet profile: with sincere voting in the
agenda `a` vs `b` then vs `c`, `b` wins the first round and `c` the second; if voter `2` votes
`a` in the first round, `a` wins both rounds, which voter `2` prefers to `c`. Agenda setting:
the sophisticated outcomes of the three agendas are `a` (`a` vs `b` first), `c` (`a` vs `c`
first) and `b` (`b` vs `c` first), so agent `1` picks the first and obtains `a`, agent `3` picks
the second and obtains `c`; in the second agenda agent `1` votes for `c` in the first round
(continuation `c` vs `b`), although `a ≻₁ c`. -/
theorem example_22_3 :
    socialChoice_sincereAgendaOutcome socialChoice_condorcetU ![true, false, false] = 2 ∧
      socialChoice_sincereAgendaOutcome socialChoice_condorcetU ![true, true, false] = 0 ∧
      socialChoice_condorcetU 1 2 < socialChoice_condorcetU 1 0 ∧
      socialChoice_agendaOutcome socialChoice_condorcetU 0 [1, 2] = 0 ∧
      socialChoice_agendaOutcome socialChoice_condorcetU 0 [2, 1] = 2 ∧
      socialChoice_agendaOutcome socialChoice_condorcetU 1 [2, 0] = 1 ∧
      socialChoice_agendaOutcome socialChoice_condorcetU 2 [1] = 2 ∧
      socialChoice_agendaOutcome socialChoice_condorcetU 0 [1] = 1 ∧
      socialChoice_condorcetU 0 1 < socialChoice_condorcetU 0 2 ∧
      socialChoice_condorcetU 0 2 < socialChoice_condorcetU 0 0 := by
  decide

end Agendas

section Exercise2220

/-- Exercise 22.20(1): a strict ranking of `{a, b, c}` recorded by its pairwise comparisons
`(a ≻ b, a ≻ c, b ≻ c)`. -/
abbrev arrow_Ranking3 := Bool × Bool × Bool

/-- The pairwise comparisons form a (transitive) strict ordering: no cycle `a ≻ b ≻ c ≻ a` or
`a ≺ b ≺ c ≺ a`. -/
abbrev arrow_IsLinear3 (s : arrow_Ranking3) : Prop :=
  (s.1 = true → s.2.2 = true → s.2.1 = true) ∧ (s.1 = false → s.2.2 = false → s.2.1 = false)

/-- Exercise 22.20(1): `φ` is Paretian when individual `1` has `a ≻ b ≻ c`: if individual `2`
agrees on a pair, so does society. -/
abbrev arrow_Paretian3 (φ : arrow_Ranking3 → arrow_Ranking3) : Prop :=
  ∀ s, arrow_IsLinear3 s → (s.1 = true → (φ s).1 = true) ∧ (s.2.1 = true → (φ s).2.1 = true) ∧
    (s.2.2 = true → (φ s).2.2 = true)

/-- Exercise 22.20(1): independence from irrelevant alternatives (individual `1` is fixed): the
social ranking of a pair depends only on individual `2`'s ranking of that pair. -/
abbrev arrow_IIA3 (φ : arrow_Ranking3 → arrow_Ranking3) : Prop :=
  ∀ s t, arrow_IsLinear3 s → arrow_IsLinear3 t → (s.1 = t.1 → (φ s).1 = (φ t).1) ∧
    (s.2.1 = t.2.1 → (φ s).2.1 = (φ t).2.1) ∧ (s.2.2 = t.2.2 → (φ s).2.2 = (φ t).2.2)

/-- **Exercise 22.20(1)** (Acemoglu, MS pp. 1015–1016), corrected: with two individuals, three
policies, strict orderings and individual `1`'s ranking fixed at `a ≻ b ≻ c`, the Paretian
social orderings `s = φ(s₂)` with strict transitive values satisfying independence from
irrelevant alternatives are exactly four: the two dictatorships `φ ≡ abc` and `φ(s₂) = s₂`, and
two non-dictatorial rules, "`c` last, individual `2` ranks `a` against `b`" and "`a` first,
individual `2` ranks `b` against `c`". (Individual `1`'s ranking does not vary, so the
unrestricted domain of Theorem 22.1 fails; see `exercise_22_20_1_printed_false`.) -/
theorem exercise_22_20_1 (φ : arrow_Ranking3 → arrow_Ranking3) (hP : arrow_Paretian3 φ)
    (hI : arrow_IIA3 φ) (hL : ∀ s, arrow_IsLinear3 s → arrow_IsLinear3 (φ s)) :
    (∀ s, arrow_IsLinear3 s → φ s = (true, true, true)) ∨ (∀ s, arrow_IsLinear3 s → φ s = s) ∨
      (∀ s, arrow_IsLinear3 s → φ s = (s.1, true, true)) ∨
      ∀ s, arrow_IsLinear3 s → φ s = (true, true, s.2.2) := by
  have h0 : arrow_IsLinear3 (false, false, false) := by decide
  have key : ∀ s, arrow_IsLinear3 s → φ s = (s.1 || (φ (false, false, false)).1,
      s.2.1 || (φ (false, false, false)).2.1, s.2.2 || (φ (false, false, false)).2.2) := by
    rintro ⟨a, b, c⟩ hs
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · cases a
      · simpa using (hI _ _ hs h0).1 rfl
      · simpa using (hP _ hs).1 rfl
    · cases b
      · simpa using (hI _ _ hs h0).2.1 rfl
      · simpa using (hP _ hs).2.1 rfl
    · cases c
      · simpa using (hI _ _ hs h0).2.2 rfl
      · simpa using (hP _ hs).2.2 rfl
  have gen : ∀ f : arrow_Ranking3, (∀ s : arrow_Ranking3, arrow_IsLinear3 s →
      arrow_IsLinear3 (s.1 || f.1, s.2.1 || f.2.1, s.2.2 || f.2.2)) →
      (∀ s : arrow_Ranking3, arrow_IsLinear3 s →
        (s.1 || f.1, s.2.1 || f.2.1, s.2.2 || f.2.2) = (true, true, true)) ∨
      (∀ s : arrow_Ranking3, arrow_IsLinear3 s →
        (s.1 || f.1, s.2.1 || f.2.1, s.2.2 || f.2.2) = s) ∨
      (∀ s : arrow_Ranking3, arrow_IsLinear3 s →
        (s.1 || f.1, s.2.1 || f.2.1, s.2.2 || f.2.2) = (s.1, true, true)) ∨
      ∀ s : arrow_Ranking3, arrow_IsLinear3 s →
        (s.1 || f.1, s.2.1 || f.2.1, s.2.2 || f.2.2) = (true, true, s.2.2) := by
    rintro ⟨a, b, c⟩ hf
    cases a <;> cases b <;> cases c <;>
      first
        | exact Or.inl (by decide)
        | exact Or.inr (Or.inl (by decide))
        | exact Or.inr (Or.inr (Or.inl (by decide)))
        | exact Or.inr (Or.inr (Or.inr (by decide)))
        | exact absurd hf (by decide)
  rcases gen (φ (false, false, false)) (fun s hs => by rw [← key s hs]; exact hL s hs) with
    h | h | h | h
  · exact Or.inl fun s hs => by rw [key s hs]; exact h s hs
  · exact Or.inr (Or.inl fun s hs => by rw [key s hs]; exact h s hs)
  · exact Or.inr (Or.inr (Or.inl fun s hs => by rw [key s hs]; exact h s hs))
  · exact Or.inr (Or.inr (Or.inr fun s hs => by rw [key s hs]; exact h s hs))

/-- The rule "`c` last, individual `2` ranks `a` against `b`" of Exercise 22.20(1). -/
def arrow_mixedRule3 (s : arrow_Ranking3) : arrow_Ranking3 := (s.1, true, true)

/-- **Exercise 22.20(1)** (Acemoglu, MS pp. 1015–1016) as printed is false: with individual
`1`'s ranking fixed, the rule "`c` last, individual `2` ranks `a` against `b`" is Paretian,
satisfies independence from irrelevant alternatives and has strict transitive values, but it is
neither individual `1`'s ranking (`φ(bac) = bac`) nor individual `2`'s (`φ(cba) = bac`). -/
theorem exercise_22_20_1_printed_false :
    arrow_Paretian3 arrow_mixedRule3 ∧ arrow_IIA3 arrow_mixedRule3 ∧
      (∀ s, arrow_IsLinear3 s → arrow_IsLinear3 (arrow_mixedRule3 s)) ∧
      arrow_mixedRule3 (false, true, true) ≠ (true, true, true) ∧
      arrow_mixedRule3 (false, false, false) ≠ (false, false, false) := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩ <;> unfold arrow_mixedRule3 <;> decide

/-- **Exercise 22.20(1)**, non-vacuity: both dictatorships satisfy the conditions. -/
theorem exercise_22_20_1_nonvacuous :
    (arrow_Paretian3 (fun _ => (true, true, true)) ∧ arrow_IIA3 (fun _ => (true, true, true)) ∧
      ∀ s, arrow_IsLinear3 s → arrow_IsLinear3 ((fun _ => (true, true, true)) s)) ∧
    (arrow_Paretian3 id ∧ arrow_IIA3 id ∧ ∀ s, arrow_IsLinear3 s → arrow_IsLinear3 (id s)) :=
  ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide⟩

/-- Exercise 22.20(2): the points of individual `1` (`6, 3, 1`) and of individual `2`
(`8, 4, 0`) by position (`0` = top); a ranking `r` gives the position `r x` of policy `x`. -/
def arrow_scoreTotal (r₁ r₂ : Fin 3 → Fin 3) (x : Fin 3) : ℕ :=
  (![6, 3, 1] : Fin 3 → ℕ) (r₁ x) + (![8, 4, 0] : Fin 3 → ℕ) (r₂ x)

/-- **Exercise 22.20(2)** (Acemoglu, MS p. 1016): the scoring rule is Paretian (if both rank `x`
above `y`, `x` gets more points) and not dictatorial, and it violates independence from
irrelevant alternatives: with `r₁ = abc`, the profiles `r₂ = cab` and `r₂ = cba` rank `a`
against `c` identically, yet society ranks `a` above `c` in the first and `c` above `a` in the
second. -/
theorem exercise_22_20_2 :
    (∀ r₁ r₂ : Fin 3 → Fin 3, ∀ x y, r₁ x < r₁ y → r₂ x < r₂ y →
      arrow_scoreTotal r₁ r₂ y < arrow_scoreTotal r₁ r₂ x) ∧
    (arrow_scoreTotal ![0, 1, 2] ![1, 0, 2] 0 < arrow_scoreTotal ![0, 1, 2] ![1, 0, 2] 1) ∧
    (arrow_scoreTotal ![0, 1, 2] ![1, 2, 0] 2 < arrow_scoreTotal ![0, 1, 2] ![1, 2, 0] 0) ∧
    (arrow_scoreTotal ![0, 1, 2] ![2, 1, 0] 0 < arrow_scoreTotal ![0, 1, 2] ![2, 1, 0] 2) := by
  refine ⟨fun r₁ r₂ x y h1 h2 => ?_, by decide, by decide, by decide⟩
  unfold arrow_scoreTotal
  generalize r₁ x = a at h1
  generalize r₁ y = b at h1
  generalize r₂ x = c at h2
  generalize r₂ y = d at h2
  revert a b c d
  decide

/-- **Exercise 22.20(3)** (Acemoglu, MS p. 1016): with the scoring rule, each individual can gain
by misreporting. If the true rankings are `abc` and `bac`, the winner is `b`; individual `1`
reporting `acb` makes `a` (his favourite) the winner. If the true rankings are `abc` and `cab`,
the winner is `a`; individual `2` reporting `cba` makes `c` (her favourite) the winner. -/
theorem exercise_22_20_3 :
    (∀ x, x ≠ 1 → arrow_scoreTotal ![0, 1, 2] ![1, 0, 2] x <
        arrow_scoreTotal ![0, 1, 2] ![1, 0, 2] 1) ∧
      (∀ x, x ≠ 0 → arrow_scoreTotal ![0, 2, 1] ![1, 0, 2] x <
        arrow_scoreTotal ![0, 2, 1] ![1, 0, 2] 0) ∧
      (∀ x, x ≠ 0 → arrow_scoreTotal ![0, 1, 2] ![1, 2, 0] x <
        arrow_scoreTotal ![0, 1, 2] ![1, 2, 0] 0) ∧
      ∀ x, x ≠ 2 → arrow_scoreTotal ![0, 1, 2] ![2, 1, 0] x <
        arrow_scoreTotal ![0, 1, 2] ![2, 1, 0] 2 := by
  decide

/-- Exercise 22.20(4): `a ≻₁ b ≻₁ c`, `c ≻₂ a ≻₂ b`, `b ≻₃ c ≻₃ a`. -/
def socialChoice_ex2220U : Fin 3 → Fin 3 → ℕ := ![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]]

/-- **Exercise 22.20(4)** (Acemoglu, MS p. 1016): sincere pairwise voting gives `a ≻ b`, `b ≻ c`
and `c ≻ a`: the social ordering is intransitive, and there is no Condorcet winner. -/
theorem exercise_22_20_4 :
    socialChoice_Beats socialChoice_ex2220U 0 1 ∧ socialChoice_Beats socialChoice_ex2220U 1 2 ∧
      socialChoice_Beats socialChoice_ex2220U 2 0 ∧
      ∀ p, ¬definition_22_1 socialChoice_ex2220U p := by
  decide

/-- **Exercise 22.20(4)** (Acemoglu, MS p. 1016), relation to Theorem 22.1: with three
individuals and three policies, pairwise majority voting is a weakly Paretian social ordering
satisfying independence from irrelevant alternatives and is not dictatorial; by Theorem 22.1 it
cannot be transitive. -/
theorem exercise_22_20_4_arrow :
    arrow_IsSocialOrdering (majorityRel (ι := Fin 3) (X := Fin 3)) ∧
      arrow_WeaklyParetian (majorityRel (ι := Fin 3) (X := Fin 3)) ∧
      arrow_IIA (majorityRel (ι := Fin 3) (X := Fin 3)) ∧
      ¬arrow_Dictatorial (majorityRel (ι := Fin 3) (X := Fin 3)) ∧
      ¬arrow_Transitive (majorityRel (ι := Fin 3) (X := Fin 3)) := by
  have hS : arrow_IsSocialOrdering (majorityRel (ι := Fin 3) (X := Fin 3)) :=
    fun ρ _ => ⟨complete_refl (majorityRel_complete ρ), majorityRel_complete ρ⟩
  have hP : arrow_WeaklyParetian (majorityRel (ι := Fin 3) (X := Fin 3)) :=
    majorityRel_paretian _
  have hI : arrow_IIA (majorityRel (ι := Fin 3) (X := Fin 3)) :=
    (arrow_IIA_iff hS).2 (majorityRel_independent _)
  have hnd : ¬arrow_Dictatorial (majorityRel (ι := Fin 3) (X := Fin 3)) := by
    rw [arrow_dictatorial_iff]
    refine majorityRel_not_dictatorial (by decide) (x := 0) (y := 1) fun h => ?_
    refine ⟨splitProfile h ![1, 0, 0] ![0, 1, 0], fun i => natPref_rational _, ?_, fun i hi => ?_⟩
    · simp [splitProfile, natPref_strict_iff]
    · simp [splitProfile, hi, natPref_strict_iff]
  exact ⟨hS, hP, hI, hnd, fun ht => hnd (theorem_22_1 ⟨0, 1, 2, by decide, by decide, by decide⟩
    hS ht hP hI)⟩

/-- Exercise 22.20(5): individual `2` now has `b ≻ a ≻ c`. -/
def socialChoice_ex2220U5 : Fin 3 → Fin 3 → ℕ := ![![2, 1, 0], ![1, 2, 0], ![0, 2, 1]]

/-- **Exercise 22.20(5)** (Acemoglu, MS p. 1016): with `b ≻₂ a ≻₂ c` the majority ordering is
`b ≻ a ≻ c`, transitive, with Condorcet winner `b`; all three preferences are single peaked for
`a < b < c` (bliss points `a, b, b`). -/
theorem exercise_22_20_5 :
    socialChoice_Beats socialChoice_ex2220U5 1 0 ∧ socialChoice_Beats socialChoice_ex2220U5 0 2 ∧
      socialChoice_Beats socialChoice_ex2220U5 1 2 ∧ definition_22_1 socialChoice_ex2220U5 1 ∧
      ∀ i, socialChoice_SinglePeaked (socialChoice_ex2220U5 i) (![0, 1, 1] i) := by
  decide

/-- **Exercise 22.20(6)** (Acemoglu, MS p. 1016): with an odd number of individuals whose strict
preferences are single peaked for a common ordering, the pairwise majority relation is
transitive (MWG Proposition 21.D.2), so no Condorcet cycle arises; this restricts the
unrestricted domain assumed in Theorem 22.1. -/
theorem exercise_22_20_6 {ι X : Type*} [Fintype ι] [LinearOrder X]
    (hodd : Odd (Fintype.card ι)) {ρ : Profile ι X} (hρ : ρ ∈ StrictSinglePeakedProfiles ι X) :
    TransitivePref (majorityRel ρ) :=
  ((proposition_21_D_2 hodd).1 ρ hρ).2

end Exercise2220

end Acemoglu.PoliticalEconomy
