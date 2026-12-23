/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.Voting

/-!
# Party competition and single crossing (Acemoglu, Sections 22.6.5–22.6.6)

Acemoglu, *Introduction to Modern Economic Growth*, Sections 22.6.5–22.6.6 (pp. 985–989) and
Exercises 22.25, 22.27–22.29 (pp. 1017–1018).

Two office-seeking parties announce platforms `pA, pB`; party `A` wins with probability
`P(pA, pB)` and the parties maximise `P Q` and `(1 − P) Q` ((22.39)). With sincere majority
voting, `P` is `1`, `0` or `1/2` (Assumption A4 at ties) (`downs_winProb`).

* (22.39)–(22.40) and Theorem 22.4: `equation_22_40`, `downs_nash_iff` (abstract form),
  `theorem_22_4` (H odd, single-peaked). As printed (no `H` odd, "the median-ranked bliss
  point") it is false: `theorem_22_4_printed_false`.
* Exercise 22.25 (without A4): `exercise_22_25`, `exercise_22_25_unique`,
  `exercise_22_25_not_unique`.
* The claim of p. 987 that with cycling there is no pure-strategy equilibrium:
  `downs_no_nash_of_cycle`, `downs_condorcet_no_nash`.
* Definition 22.3 (`definition_22_3`), Example 22.4 (`example_22_4`, and
  `example_22_4_printed_false`: with the printed order `a > b > c` the profile is not single
  crossing).
* Theorem 22.5 (extended MVT): `theorem_22_5`, with `H` odd (missing in the book;
  `theorem_22_5_printed_false`).
* Theorem 22.6 = Exercise 22.27: `theorem_22_6`, `exercise_22_27`.
* Exercise 22.28 (intermediate preferences, H odd): `exercise_22_28`; without `H` odd it is
  false: `exercise_22_28_printed_false`.
* Exercise 22.29 (divide the dollar): `exercise_22_29_2` (no Condorcet winner),
  `exercise_22_29_1_singleCrossing`, `exercise_22_29_1_intermediate`.
-/

namespace Acemoglu.PoliticalEconomy

open Kreps.ChoicePreferenceUtility MWG.SocialChoice Finset

section DownsAbstract

variable {X : Type*}

/-- Acemoglu, (22.39), MS p. 986: `(pA, pB)` is a Nash equilibrium of the platform game in which
party `A` maximises `P(pA, pB) Q` and party `B` maximises `(1 − P(pA, pB)) Q`. -/
def downs_IsNash (Pw : X → X → ℝ) (Q : ℝ) (pA pB : X) : Prop :=
  (∀ a, Pw a pB * Q ≤ Pw pA pB * Q) ∧ ∀ b, (1 - Pw pA b) * Q ≤ (1 - Pw pA pB) * Q

/-- Acemoglu, (22.40), MS p. 986: the median bliss point `pm` wins against every other
platform. -/
def downs_MedianWins (Pw : X → X → ℝ) (pm : X) : Prop :=
  (∀ a, a ≠ pm → Pw a pm = 0) ∧ ∀ b, b ≠ pm → Pw pm b = 1

/-- **Theorem 22.4**, abstract form (Acemoglu, MS pp. 986–987): under (22.40) and A4
(`P(pm, pm) = 1/2`), with `Q > 0`, `(pA, pB)` is an equilibrium iff `pA = pB = pm`. -/
theorem downs_nash_iff {Pw : X → X → ℝ} {Q : ℝ} {pm : X} (hQ : 0 < Q)
    (h40 : downs_MedianWins Pw pm) (hA4 : Pw pm pm = 1 / 2) (pA pB : X) :
    downs_IsNash Pw Q pA pB ↔ pA = pm ∧ pB = pm := by
  constructor
  · rintro ⟨hA, hB⟩
    have hpA : pA = pm := by
      by_contra hne
      by_cases hpB : pB = pm
      · subst hpB
        have := hA pB
        rw [hA4, h40.1 pA hne] at this
        nlinarith
      · have h1 := hA pm
        have h2 := hB pm
        rw [h40.2 pB hpB] at h1
        rw [h40.1 pA hne] at h2
        nlinarith
    subst hpA
    refine ⟨rfl, ?_⟩
    by_contra hne
    have := hB pA
    rw [hA4, h40.2 pB hne] at this
    nlinarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    refine ⟨fun a => ?_, fun b => ?_⟩
    · by_cases ha : a = pm
      · rw [ha]
      · rw [h40.1 a ha, hA4]
        nlinarith
    · by_cases hb : b = pm
      · rw [hb]
      · rw [h40.2 b hb, hA4]
        nlinarith

/-- **Exercise 22.25** (Acemoglu, MS p. 1017): Theorem 22.4 without A4. Let `P(pm, pm) = π` be
arbitrary. Then `(pm, pm)` is an equilibrium, and in every equilibrium the implemented policy
is `pm` with probability one: a party with a platform other than `pm` wins with probability
zero. -/
theorem exercise_22_25 {Pw : X → X → ℝ} {Q : ℝ} {pm : X} (hQ : 0 < Q)
    (h40 : downs_MedianWins Pw pm) (hπ : 0 ≤ Pw pm pm ∧ Pw pm pm ≤ 1) :
    downs_IsNash Pw Q pm pm ∧ ∀ pA pB, downs_IsNash Pw Q pA pB →
      (pA ≠ pm → Pw pA pB = 0) ∧ (pB ≠ pm → Pw pA pB = 1) := by
  refine ⟨⟨fun a => ?_, fun b => ?_⟩, fun pA pB hN => ⟨fun hA => ?_, fun hB => ?_⟩⟩
  · by_cases ha : a = pm
    · rw [ha]
    · rw [h40.1 a ha]
      nlinarith
  · by_cases hb : b = pm
    · rw [hb]
    · rw [h40.2 b hb]
      nlinarith
  · by_cases hpB : pB = pm
    · rw [hpB]
      exact h40.1 pA hA
    · have h1 := hN.2 pm
      rw [h40.1 pA hA] at h1
      have h2 := hN.1 pm
      rw [h40.2 pB hpB] at h2
      nlinarith
  · by_cases hpA : pA = pm
    · rw [hpA]
      exact h40.2 pB hB
    · have h1 := hN.1 pm
      rw [h40.2 pB hB] at h1
      have h2 := hN.2 pm
      rw [h40.1 pA hpA] at h2
      nlinarith

/-- **Exercise 22.25** (Acemoglu, MS p. 1017): if `0 < P(pm, pm) < 1`, `(pm, pm)` is the unique
equilibrium. -/
theorem exercise_22_25_unique {Pw : X → X → ℝ} {Q : ℝ} {pm : X} (hQ : 0 < Q)
    (h40 : downs_MedianWins Pw pm) (hπ : 0 < Pw pm pm ∧ Pw pm pm < 1) (pA pB : X) :
    downs_IsNash Pw Q pA pB ↔ pA = pm ∧ pB = pm := by
  refine ⟨fun hN => ?_, ?_⟩
  · have key := (exercise_22_25 hQ h40 ⟨hπ.1.le, hπ.2.le⟩).2 pA pB hN
    have hpA : pA = pm := by
      by_contra hne
      have h0 := key.1 hne
      by_cases hpB : pB = pm
      · have := hN.1 pm
        rw [h0, hpB] at this
        nlinarith
      · rw [key.2 hpB] at h0
        norm_num at h0
    subst hpA
    refine ⟨rfl, ?_⟩
    by_contra hne
    have := hN.2 pA
    rw [h40.2 pB hne] at this
    nlinarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact (exercise_22_25 hQ h40 ⟨hπ.1.le, hπ.2.le⟩).1

/-- **Exercise 22.25** (Acemoglu, MS p. 1017): if `P(pm, pm) = 1` (and winning probabilities are
at most one), platform convergence fails: `(pm, b)` is an equilibrium for every `b` (party `A`
wins for sure and party `B` cannot change that). -/
theorem exercise_22_25_not_unique {Pw : X → X → ℝ} {Q : ℝ} {pm : X} (hQ : 0 < Q)
    (h40 : downs_MedianWins Pw pm) (hπ : Pw pm pm = 1) (hP1 : ∀ a b, Pw a b ≤ 1) (b : X) :
    downs_IsNash Pw Q pm b := by
  have hone : ∀ b', Pw pm b' = 1 := by
    intro b'
    by_cases h : b' = pm
    · rw [h, hπ]
    · exact h40.2 b' h
  refine ⟨fun a => ?_, fun b' => ?_⟩
  · rw [hone b]
    nlinarith [hP1 a b]
  · rw [hone b', hone b]

end DownsAbstract

section DownsVoting

variable {H P V : Type*} [Fintype H] [LinearOrder V]

open Classical in
/-- A coalition of at least half of an odd electorate strictly preferring `p` to `q` makes `p`
beat `q` (the counting step of the MVT proofs; MWG `majority_of_supporters`). -/
theorem downs_beats_of_coalition {U : H → P → V} {p q : P} (S : Finset H)
    (hS : Fintype.card H ≤ 2 * S.card) (hodd : Odd (Fintype.card H))
    (hpref : ∀ i ∈ S, U i q < U i p) : socialChoice_Beats U p q := by
  have := (majority_of_supporters (socialChoice_rel U) S hS
    fun i hi => (socialChoice_rel_strict U i p q).2 (hpref i hi)).2 hodd
  simp only [socialChoice_rel_strict] at this
  convert this

/-- Beating depends only on the strict preferences. -/
theorem socialChoice_beats_congr {V' : Type*} [LinearOrder V'] {U : H → P → V}
    {U' : H → P → V'} (h : ∀ i x y, U i x < U i y ↔ U' i x < U' i y) (p q : P) :
    socialChoice_Beats U p q ↔ socialChoice_Beats U' p q := by
  unfold socialChoice_Beats socialChoice_support
  rw [filter_congr (fun i _ => h i p q), filter_congr (fun i _ => h i q p)]

/-- Acemoglu, (22.39)–(22.40), A4, MS p. 986: with sincere majority voting, party `A` wins for
sure if its platform beats `B`'s, loses for sure if it is beaten, and wins with probability
`1/2` otherwise. -/
noncomputable def downs_winProb (U : H → P → V) (pA pB : P) : ℝ :=
  if socialChoice_Beats U pA pB then 1 else if socialChoice_Beats U pB pA then 0 else 1 / 2

/-- **(22.40)** (Acemoglu, MS p. 986): if `pm` is a Condorcet winner, it wins against every other
platform, and A4 holds at `(pm, pm)`. -/
theorem equation_22_40 {U : H → P → V} {pm : P} (h : definition_22_1 U pm) :
    downs_MedianWins (downs_winProb U) pm ∧ downs_winProb U pm pm = 1 / 2 := by
  refine ⟨⟨fun a ha => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [downs_winProb, ite_eq_right (socialChoice_beats_asymm (h a ha)), ite_eq_left (h a ha)]
  · rw [downs_winProb, ite_eq_left (h b hb)]
  · rw [downs_winProb, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]

/-- Without a Condorcet winner (every platform is beaten by some other), the platform game has
no pure-strategy equilibrium (Acemoglu, MS p. 987). -/
theorem downs_no_nash_of_cycle {U : H → P → V} {Q : ℝ} (hQ : 0 < Q)
    (h : ∀ x, ∃ y, socialChoice_Beats U y x) (pA pB : P) :
    ¬downs_IsNash (downs_winProb U) Q pA pB := by
  rintro ⟨hA, hB⟩
  obtain ⟨y, hy⟩ := h pB
  have hy1 : downs_winProb U y pB = 1 := by rw [downs_winProb, ite_eq_left hy]
  by_cases hAB : socialChoice_Beats U pA pB
  · obtain ⟨z, hz⟩ := h pA
    have hz0 : downs_winProb U pA z = 0 := by
      rw [downs_winProb, ite_eq_right (socialChoice_beats_asymm hz), ite_eq_left hz]
    have h1 : downs_winProb U pA pB = 1 := by rw [downs_winProb, ite_eq_left hAB]
    have := hB z
    rw [hz0, h1] at this
    nlinarith
  · have hle : downs_winProb U pA pB ≤ 1 / 2 := by
      unfold downs_winProb
      split_ifs <;> norm_num
    have := hA y
    rw [hy1] at this
    nlinarith

/-- Acemoglu, MS p. 987 ("there is no pure strategy equilibrium in the political competition
game" with the Condorcet profile of Example 22.1; the book refers to Exercise 22.27, which is
the proof of Theorem 22.6). -/
theorem downs_condorcet_no_nash {Q : ℝ} (hQ : 0 < Q) (pA pB : Fin 3) :
    ¬downs_IsNash (downs_winProb socialChoice_condorcetU) Q pA pB :=
  downs_no_nash_of_cycle hQ (by decide) pA pB

/-- **Theorem 22.4 (Downsian Policy Convergence Theorem)** (Acemoglu, MS p. 986), with `H` odd:
two office-seeking parties, sincere voters with single-peaked preferences and A4; then `(pA, pB)`
is an equilibrium iff both parties choose the median bliss point `pm`. -/
theorem theorem_22_4 [LinearOrder P] {U : H → P → V} {bliss : H → P}
    (hSP : ∀ i, socialChoice_SinglePeaked (U i) (bliss i)) (hodd : Odd (Fintype.card H))
    {Q : ℝ} (hQ : 0 < Q) :
    ∃ pm, (∃ m, IsMedianAgent bliss m ∧ bliss m = pm) ∧
      ∀ pA pB, downs_IsNash (downs_winProb U) Q pA pB ↔ pA = pm ∧ pB = pm := by
  obtain ⟨pm, hpm, hmed, -⟩ := theorem_22_2 hSP hodd
  obtain ⟨h40, hA4⟩ := equation_22_40 hpm
  exact ⟨pm, hmed, downs_nash_iff hQ h40 hA4⟩

/-- **Theorem 22.4** (Acemoglu, MS p. 986) as printed (no parity assumption) is false: with two
voters with bliss points `0` and `1` on `{0, 1}` (single peaked), every pair of platforms
ties, so `(0, 1)` is an equilibrium without convergence, whichever bliss point is called the
median-ranked one. -/
theorem theorem_22_4_printed_false :
    (∀ i : Fin 2, socialChoice_SinglePeaked (fun p : Fin 2 => if p = i then 1 else 0) i) ∧
      ∀ pm : Fin 2, ¬∀ pA pB, downs_IsNash
        (downs_winProb fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) 1 pA pB →
          pA = pm ∧ pB = pm := by
  refine ⟨exercise_22_23_no_strict_winner.1, fun pm h => ?_⟩
  have hb : ∀ a b : Fin 2, ¬socialChoice_Beats
      (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) a b := by decide
  have hw : ∀ a b : Fin 2, downs_winProb
      (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) a b = 1 / 2 := by
    intro a b
    rw [downs_winProb, ite_eq_right (hb a b), ite_eq_right (hb b a)]
  have hN : ∀ a b : Fin 2, downs_IsNash
      (downs_winProb fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) 1 a b :=
    fun a b => ⟨fun a' => by rw [hw, hw], fun b' => by rw [hw, hw]⟩
  have h1 := h 0 1 (hN 0 1)
  have h2 := h 1 0 (hN 1 0)
  rw [← h1.1] at h2
  exact absurd h2.1 (by decide)

end DownsVoting

section SingleCrossing

variable {H A P V : Type*}

/-- **Definition 22.3** (Acemoglu, MS p. 988): with policies and voters ordered (voter `i` by
`α i`), preferences are single crossing if for `p > p'` and `α i' > α i`, or `p < p'` and
`α i' < α i`, `U(p; αᵢ) > U(p'; αᵢ)` implies `U(p; αᵢ') > U(p'; αᵢ')`. -/
abbrev definition_22_3 [LinearOrder A] [LinearOrder P] [LinearOrder V] (U : H → P → V)
    (α : H → A) : Prop :=
  ∀ p p' i i', ((p' < p ∧ α i < α i') ∨ (p < p' ∧ α i' < α i)) → U i p' < U i p →
    U i' p' < U i' p

variable [Fintype H] [LinearOrder A] [LinearOrder P] [LinearOrder V]

/-- **Theorem 22.5 (Extended Median Voter Theorem)** (Acemoglu, MS p. 988), with the hypotheses
it needs: an odd number of voters (missing in the book), each with a unique bliss point, and
voters with the same `α` having the same preferences (as in the book's `U(p; αᵢ)`). Under
single crossing, the bliss point of the voter with the median `α` is a Condorcet winner. The
book's proof transfers `pₘ ≻ p'` for `p' > pₘ` to the voters with `αᵢ > αₘ`; Definition 22.3
transfers it to `αᵢ < αₘ` (used here). -/
theorem theorem_22_5 {U : H → P → V} {α : H → A} {bliss : H → P}
    (hbliss : ∀ i q, q ≠ bliss i → U i q < U i (bliss i))
    (hsame : ∀ i j, α i = α j → ∀ p q, U i p < U i q → U j p < U j q)
    (hSC : definition_22_3 U α) (hodd : Odd (Fintype.card H)) :
    ∃ m, IsMedianAgent α m ∧ ∀ m', IsMedianAgent α m' → definition_22_1 U (bliss m') := by
  have hne : Nonempty H := Fintype.card_pos_iff.1 hodd.pos
  obtain ⟨m, hm⟩ := median_exists α
  refine ⟨m, hm, fun m' hm' q hq => ?_⟩
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · refine downs_beats_of_coalition (univ.filter fun i => α m' ≤ α i) hm'.1 hodd fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    rcases eq_or_lt_of_le hi with e | e
    · exact hsame m' i e _ _ (hbliss m' q hq)
    · exact hSC (bliss m') q m' i (Or.inl ⟨hlt, e⟩) (hbliss m' q hq)
  · refine downs_beats_of_coalition (univ.filter fun i => α i ≤ α m') hm'.2 hodd fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    rcases eq_or_lt_of_le hi with e | e
    · exact hsame m' i e.symm _ _ (hbliss m' q hq)
    · exact hSC (bliss m') q m' i (Or.inr ⟨hgt, e⟩) (hbliss m' q hq)

/-- **Theorem 22.6 (Extended Downsian Policy Convergence)** (Acemoglu, MS p. 989), under the
hypotheses of `theorem_22_5`: with A4, `(pA, pB)` is an equilibrium iff both parties choose the
bliss point of the median voter. -/
theorem theorem_22_6 {U : H → P → V} {α : H → A} {bliss : H → P}
    (hbliss : ∀ i q, q ≠ bliss i → U i q < U i (bliss i))
    (hsame : ∀ i j, α i = α j → ∀ p q, U i p < U i q → U j p < U j q)
    (hSC : definition_22_3 U α) (hodd : Odd (Fintype.card H)) {Q : ℝ} (hQ : 0 < Q) :
    ∃ m, IsMedianAgent α m ∧
      ∀ pA pB, downs_IsNash (downs_winProb U) Q pA pB ↔ pA = bliss m ∧ pB = bliss m := by
  obtain ⟨m, hm, hw⟩ := theorem_22_5 hbliss hsame hSC hodd
  obtain ⟨h40, hA4⟩ := equation_22_40 (hw m hm)
  exact ⟨m, hm, downs_nash_iff hQ h40 hA4⟩

/-- **Exercise 22.27** (Acemoglu, MS p. 1017): prove Theorem 22.6. -/
theorem exercise_22_27 {U : H → P → V} {α : H → A} {bliss : H → P}
    (hbliss : ∀ i q, q ≠ bliss i → U i q < U i (bliss i))
    (hsame : ∀ i j, α i = α j → ∀ p q, U i p < U i q → U j p < U j q)
    (hSC : definition_22_3 U α) (hodd : Odd (Fintype.card H)) {Q : ℝ} (hQ : 0 < Q) :
    ∃ m, IsMedianAgent α m ∧
      ∀ pA pB, downs_IsNash (downs_winProb U) Q pA pB ↔ pA = bliss m ∧ pB = bliss m :=
  theorem_22_6 hbliss hsame hSC hodd hQ

end SingleCrossing

section Example224

/-- Acemoglu, Example 22.4, MS p. 988, with the policies ordered `a < b < c` (`a, b, c = 0, 1, 2`):
`a ≻₁ b ≻₁ c`, `a ≻₂ c ≻₂ b`, `c ≻₃ b ≻₃ a`. -/
def downs_ex224U : Fin 3 → Fin 3 → ℕ := ![![2, 1, 0], ![2, 0, 1], ![0, 1, 2]]

/-- Example 22.4 with the printed order `a > b > c` (`a, b, c = 2, 1, 0`). -/
def downs_ex224Uprinted : Fin 3 → Fin 3 → ℕ := ![![0, 1, 2], ![1, 0, 2], ![2, 1, 0]]

/-- **Example 22.4** (Acemoglu, MS p. 988), corrected: for the order `a < b < c` and voters
`1 < 2 < 3` the profile satisfies single crossing; it is single peaked for no ordering of the
policies; and the bliss point `a` of the median voter `2` is the Condorcet winner. -/
theorem example_22_4 :
    definition_22_3 downs_ex224U (fun i : Fin 3 => i) ∧
      (∀ L : LinearOrder (Fin 3), ¬∀ i, ∃ b, @socialChoice_SinglePeaked (Fin 3) ℕ L _
        (downs_ex224U i) b) ∧
      definition_22_1 downs_ex224U 0 := by
  refine ⟨by decide, fun L h => ?_, by decide⟩
  exact @socialChoice_not_all_singlePeaked (Fin 3) ℕ L _ _ _ _ 2 1 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ⟨h 0, h 1, h 2⟩

/-- **Example 22.4** (Acemoglu, MS p. 988) as printed is false: with the stated order
`a > b > c` and voters `1 < 2 < 3`, the profile does not satisfy single crossing (voter `1`
prefers the higher policy `a` to `b`, voter `3` does not). -/
theorem example_22_4_printed_false :
    ¬definition_22_3 downs_ex224Uprinted (fun i : Fin 3 => i) := by
  decide

/-- **Theorem 22.5** (Acemoglu, MS p. 988) as printed (no parity assumption) is false: two
voters `α = 0, 1` with bliss points `0`, `1` on `{0, 1}` satisfy single crossing, every voter is
a median voter, and there is no Condorcet winner. -/
theorem theorem_22_5_printed_false :
    definition_22_3 (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0)
        (fun i : Fin 2 => i) ∧
      IsMedianAgent (fun i : Fin 2 => i) 0 ∧ IsMedianAgent (fun i : Fin 2 => i) 1 ∧
      ∀ p, ¬definition_22_1 (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) p :=
  by
  refine ⟨by decide, ?_, ?_, fun p h => exercise_22_23_no_strict_winner.2 ⟨p, h⟩⟩ <;>
    unfold IsMedianAgent <;> decide

end Example224

section IntermediatePreferences

variable {H A P : Type*} [Fintype H] [LinearOrder A]

/-- **Exercise 22.28** (Acemoglu, MS pp. 1017–1018), intermediate preferences
`U(p; αᵢ) = J₁(p) + K(αᵢ) J₂(p)` with `K` monotone, on any policy set (e.g. `P ⊆ ℝ^I`), with an
odd number of voters (needed, as in Theorem 22.5): the bliss point of the voter with the median
`α`, if it is that voter's unique best policy, is a Condorcet winner. -/
theorem exercise_22_28 (J₁ J₂ : P → ℝ) (K : A → ℝ) (hK : Monotone K ∨ Antitone K) (α : H → A)
    (hodd : Odd (Fintype.card H)) {m : H} (hm : IsMedianAgent α m) {pm : P}
    (hpm : ∀ q, q ≠ pm → J₁ q + K (α m) * J₂ q < J₁ pm + K (α m) * J₂ pm) :
    definition_22_1 (fun i p => J₁ p + K (α i) * J₂ p) pm := by
  intro q hq
  have h0 := hpm q hq
  have up : 0 ≤ J₂ pm - J₂ q → ∀ k, K (α m) ≤ k → J₁ q + k * J₂ q < J₁ pm + k * J₂ pm :=
    fun hd k hk => by nlinarith
  have dn : J₂ pm - J₂ q ≤ 0 → ∀ k, k ≤ K (α m) → J₁ q + k * J₂ q < J₁ pm + k * J₂ pm :=
    fun hd k hk => by nlinarith
  rcases le_total 0 (J₂ pm - J₂ q) with hd | hd <;> rcases hK with hK | hK
  · exact downs_beats_of_coalition (univ.filter fun i => α m ≤ α i) hm.1 hodd fun i hi =>
      up hd _ (hK (by simpa using hi))
  · exact downs_beats_of_coalition (univ.filter fun i => α i ≤ α m) hm.2 hodd fun i hi =>
      up hd _ (hK (by simpa using hi))
  · exact downs_beats_of_coalition (univ.filter fun i => α i ≤ α m) hm.2 hodd fun i hi =>
      dn hd _ (hK (by simpa using hi))
  · exact downs_beats_of_coalition (univ.filter fun i => α m ≤ α i) hm.1 hodd fun i hi =>
      dn hd _ (hK (by simpa using hi))

/-- **Exercise 22.28** (Acemoglu, MS pp. 1017–1018) as printed (no parity assumption) is false:
two voters with intermediate preferences `U(p; α) = K(α) (p − 1/2)` on `P = {0, 1}`, with
`K(0) = −1`, `K(1) = 1` (monotone), have bliss points `0` and `1`; both are median voters and
there is no Condorcet winner. -/
theorem exercise_22_28_printed_false :
    Monotone (![-1, 1] : Fin 2 → ℝ) ∧ IsMedianAgent (fun i : Fin 2 => i) 0 ∧
      IsMedianAgent (fun i : Fin 2 => i) 1 ∧
      ∀ pm : Fin 2, ¬definition_22_1
        (fun i (p : Fin 2) => (0 : ℝ) + (![-1, 1] : Fin 2 → ℝ) i * ((p : ℝ) - 1 / 2)) pm := by
  refine ⟨fun a b hab => ?_, by unfold IsMedianAgent; decide, by unfold IsMedianAgent; decide,
    fun pm h => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all
  · have hrep : ∀ (i : Fin 2) (x y : Fin 2),
        (0 : ℝ) + (![-1, 1] : Fin 2 → ℝ) i * ((x : ℝ) - 1 / 2) <
            0 + (![-1, 1] : Fin 2 → ℝ) i * ((y : ℝ) - 1 / 2) ↔
          (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) i x <
            (fun i : Fin 2 => fun p : Fin 2 => if p = i then (1 : ℕ) else 0) i y := by
      intro i x y
      fin_cases i <;> fin_cases x <;> fin_cases y <;> norm_num
    refine exercise_22_23_no_strict_winner.2 ⟨pm, fun q hq => ?_⟩
    exact (socialChoice_beats_congr hrep pm q).1 (h q hq)

end IntermediatePreferences

section DivideTheDollar

/-- Acemoglu, Exercise 22.29, MS p. 1018: the policies `(x₁, x₂)` with `x₁, x₂ ≥ 0`,
`x₁ + x₂ ≤ 1`; individual `3` receives `1 − x₁ − x₂`. -/
abbrev downs_Simplex := {x : ℝ × ℝ // 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-- Individual `i`'s share (and utility) under the policy `x`. -/
def downs_share (i : Fin 3) (x : downs_Simplex) : ℝ :=
  (![x.1.1, x.1.2, 1 - x.1.1 - x.1.2] : Fin 3 → ℝ) i

/-- **Exercise 22.29(2)** (Acemoglu, MS p. 1018): every division of the dollar is beaten by
another (take the share of one individual with a positive share and split it between the other
two), so there is no Condorcet winner. -/
theorem exercise_22_29_2 (x : downs_Simplex) :
    (∃ y, socialChoice_Beats downs_share y x) ∧ ¬definition_22_1 downs_share x := by
  have hodd : Odd (Fintype.card (Fin 3)) := by decide
  obtain ⟨⟨a, b⟩, ha, hb, hab⟩ := x
  have key : ∃ y, socialChoice_Beats downs_share y ⟨(a, b), ha, hb, hab⟩ := by
    rcases lt_or_eq_of_le ha with ha' | ha'
    · refine ⟨⟨(0, b + a / 2), le_rfl, by linarith, by simp only; linarith⟩,
        downs_beats_of_coalition {1, 2} (by decide) hodd fun i hi => ?_⟩
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [downs_share] <;> linarith
    rcases lt_or_eq_of_le hb with hb' | hb'
    · refine ⟨⟨(a + b / 2, 0), by linarith, le_rfl, by simp only; linarith⟩,
        downs_beats_of_coalition {0, 2} (by decide) hodd fun i hi => ?_⟩
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [downs_share] <;> linarith
    · subst ha' hb'
      refine ⟨⟨(1 / 2, 1 / 2), by norm_num, by norm_num, by norm_num⟩,
        downs_beats_of_coalition {0, 1} (by decide) hodd fun i hi => ?_⟩
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [downs_share]
  refine ⟨key, fun h => ?_⟩
  obtain ⟨y, hy⟩ := key
  have hne : y ≠ ⟨(a, b), ha, hb, hab⟩ := by
    rintro rfl
    exact lt_irrefl _ hy
  exact socialChoice_beats_asymm hy (h y hne)

/-- The bliss points of Exercise 22.29: everything to individual `i`. -/
def downs_dollarBliss (i : Fin 3) : downs_Simplex :=
  (![⟨(1, 0), by norm_num⟩, ⟨(0, 1), by norm_num⟩, ⟨(0, 0), by norm_num⟩] : Fin 3 → downs_Simplex) i

/-- Each individual's unique best division gives him the whole dollar. -/
theorem downs_dollarBliss_spec (i : Fin 3) (q : downs_Simplex) (hq : q ≠ downs_dollarBliss i) :
    downs_share i q < downs_share i (downs_dollarBliss i) := by
  obtain ⟨⟨a, b⟩, ha, hb, hab⟩ := q
  simp only at ha hb hab
  fin_cases i <;> simp only [downs_dollarBliss, downs_share, Fin.zero_eta, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.mk_one, Fin.reduceFinMk, ne_eq, Subtype.mk.injEq, Prod.mk.injEq]
    at hq ⊢
  · by_contra h
    exact hq ⟨by linarith, by linarith⟩
  · by_contra h
    exact hq ⟨by linarith, by linarith⟩
  · by_contra h
    exact hq ⟨by linarith, by linarith⟩

/-- **Exercise 22.29(1)** (Acemoglu, MS p. 1018), single crossing: for no ordering of the
divisions and no ordering `α` of the individuals that distinguishes them are the preferences
single crossing (otherwise Theorem 22.5 would give a Condorcet winner, contradicting
`exercise_22_29_2`). -/
theorem exercise_22_29_1_singleCrossing (LP : LinearOrder downs_Simplex) {A : Type*}
    [LinearOrder A] (α : Fin 3 → A) (hα : Function.Injective α) :
    ¬@definition_22_3 (Fin 3) A downs_Simplex ℝ _ LP _ downs_share α := by
  intro hSC
  obtain ⟨m, hm, hw⟩ := @theorem_22_5 (Fin 3) A downs_Simplex ℝ _ _ LP _ downs_share α
    downs_dollarBliss downs_dollarBliss_spec (fun i j hij p q h => by rwa [← hα hij]) hSC
    (by decide)
  exact (exercise_22_29_2 (downs_dollarBliss m)).2 (hw m hm)

/-- **Exercise 22.29(1)** (Acemoglu, MS p. 1018), intermediate preferences: for no ordering `α`
of the individuals are the preferences intermediate in the sense of Exercise 22.28, i.e. no
`J₁`, `J₂` and monotone `K` make `J₁ + K(αᵢ) J₂` represent individual `i`'s strict preferences
(otherwise Exercise 22.28 would give a Condorcet winner). -/
theorem exercise_22_29_1_intermediate {A : Type*} [LinearOrder A] (α : Fin 3 → A)
    (J₁ J₂ : downs_Simplex → ℝ) (K : A → ℝ) (hK : Monotone K ∨ Antitone K) :
    ¬∀ i x y, downs_share i x < downs_share i y ↔
      J₁ x + K (α i) * J₂ x < J₁ y + K (α i) * J₂ y := by
  intro hrep
  obtain ⟨m, hm⟩ := median_exists α
  have hpm : ∀ q, q ≠ downs_dollarBliss m → J₁ q + K (α m) * J₂ q <
      J₁ (downs_dollarBliss m) + K (α m) * J₂ (downs_dollarBliss m) := fun q hq =>
    (hrep m q _).1 (downs_dollarBliss_spec m q hq)
  have hw := exercise_22_28 J₁ J₂ K hK α (by decide) hm hpm
  obtain ⟨y, hy⟩ := (exercise_22_29_2 (downs_dollarBliss m)).1
  have hy' := (socialChoice_beats_congr hrep y (downs_dollarBliss m)).1 hy
  have hne : y ≠ downs_dollarBliss m := by
    rintro rfl
    exact lt_irrefl _ hy
  exact socialChoice_beats_asymm hy' (hw y hne)

end DivideTheDollar

end Acemoglu.PoliticalEconomy
