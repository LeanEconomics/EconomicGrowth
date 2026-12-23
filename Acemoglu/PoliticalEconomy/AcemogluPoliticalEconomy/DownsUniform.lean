/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.Downs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Downsian competition with a uniform electorate (Acemoglu, Exercise 22.26)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 22.26 (p. 1017). A continuum of
voters with bliss points uniform on `[0, 1]` votes for the nearest platform (symmetric
single-peaked preferences); parties at the same position split their voters equally.

* Two parties: `downs_share2` is the vote share of the party at `x` against a party at `y`;
  `downs_share2_eq_volume` checks it against the Lebesgue measure of the voters closer to `x`.
  `exercise_22_26_1_share` and `exercise_22_26_1_prob`: with either objective (vote share,
  probability of winning) the unique equilibrium is `pA = pB = 1/2`.
* Three parties: `downs_share3` (the length of a party's cell divided by the number of parties
  at its position) and `downs_win3` (winning probability under plurality with equal tie
  breaking). `exercise_22_26_2_no_convergence` (no equilibrium with all three parties at the
  same position) and `exercise_22_26_2_example` (`(1/8, 1/8, 3/4)` is an equilibrium) for
  probability-maximising parties; the full characterisation is not formalised.
  `exercise_22_26_3`: with vote-share-maximising parties there is no pure-strategy equilibrium.
  Part (4) (the mixed equilibrium) is not formalised.
-/

namespace Acemoglu.PoliticalEconomy

section TwoParties

/-- Exercise 22.26(1): the vote share of a party at `x` against a party at `y`, voters uniform on
`[0, 1]` voting for the nearest platform (equal split if `x = y`). -/
noncomputable def downs_share2 (x y : ℝ) : ℝ :=
  if x < y then (x + y) / 2 else if y < x then 1 - (x + y) / 2 else 1 / 2

/-- The two vote shares add up to one. -/
theorem downs_share2_add (x y : ℝ) : downs_share2 x y + downs_share2 y x = 1 := by
  unfold downs_share2
  split_ifs <;> linarith

/-- For `0 ≤ x < y ≤ 1`, `downs_share2 x y` is the Lebesgue measure of the voters in `[0, 1]`
strictly closer to `x` than to `y`. -/
theorem downs_share2_eq_volume {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    (MeasureTheory.volume {t ∈ Set.Icc (0 : ℝ) 1 | |t - x| < |t - y|}).toReal =
      downs_share2 x y := by
  have hset : {t ∈ Set.Icc (0 : ℝ) 1 | |t - x| < |t - y|} = Set.Ico 0 ((x + y) / 2) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    rw [← sq_lt_sq]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩
      exact ⟨h0, by nlinarith⟩
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, by linarith⟩, by nlinarith⟩
  rw [hset, Real.volume_Ico, downs_share2, ite_eq_left hxy, sub_zero,
    ENNReal.toReal_ofReal (by linarith)]

/-- A party facing an opponent at `y` can always secure a vote share of one half (by copying). -/
theorem downs_share2_copy (y : ℝ) : downs_share2 y y = 1 / 2 := by
  simp [downs_share2]

/-- If the vote shares are one half but the platforms are not both `1/2`, some deviation of
party `A` within `[0, 1]` wins more than half of the votes. -/
theorem downs_share2_improve {pA pB : ℝ} (hA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hB : pB ∈ Set.Icc (0 : ℝ) 1) (h : downs_share2 pA pB = 1 / 2)
    (hne : ¬(pA = 1 / 2 ∧ pB = 1 / 2)) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, 1 / 2 < downs_share2 a pB := by
  obtain ⟨hA0, hA1⟩ := hA
  obtain ⟨hB0, hB1⟩ := hB
  unfold downs_share2 at h
  rcases lt_trichotomy pA pB with hl | he | hg
  · rw [ite_eq_left hl] at h
    refine ⟨(pA + pB) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [downs_share2, ite_eq_left (by linarith)]
    linarith
  · subst he
    rcases lt_trichotomy pA (1 / 2) with h1 | h1 | h1
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [downs_share2, ite_eq_right (by linarith), ite_eq_left h1]
      linarith
    · exact absurd ⟨h1, h1⟩ hne
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [downs_share2, ite_eq_left h1]
      linarith
  · rw [ite_eq_right (by linarith), ite_eq_left hg] at h
    refine ⟨(pA + pB) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [downs_share2, ite_eq_right (by linarith), ite_eq_left (by linarith)]
    linarith

/-- At `(1/2, 1/2)` no deviation of a party wins more than half of the votes. -/
theorem downs_share2_half (a : ℝ) : downs_share2 a (1 / 2) ≤ 1 / 2 := by
  unfold downs_share2
  split_ifs <;> linarith

/-- **Exercise 22.26(1)** (Acemoglu, MS p. 1017), vote-share-maximising parties: `(pA, pB)` is an
equilibrium (each platform in `[0, 1]` maximises its party's vote share given the other) iff
`pA = pB = 1/2`. -/
theorem exercise_22_26_1_share {pA pB : ℝ} (hA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hB : pB ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ a ∈ Set.Icc (0 : ℝ) 1, downs_share2 a pB ≤ downs_share2 pA pB) ∧
        ∀ b ∈ Set.Icc (0 : ℝ) 1, downs_share2 b pA ≤ downs_share2 pB pA) ↔
      pA = 1 / 2 ∧ pB = 1 / 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    have s1 := h1 pB hB
    have s2 := h2 pA hA
    rw [downs_share2_copy] at s1 s2
    have hsum := downs_share2_add pA pB
    have hh : downs_share2 pA pB = 1 / 2 := by linarith
    by_contra hne
    obtain ⟨a, ha, hlt⟩ := downs_share2_improve hA hB hh hne
    linarith [h1 a ha]
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun a _ => by rw [downs_share2_copy]; exact downs_share2_half a,
      fun b _ => by rw [downs_share2_copy]; exact downs_share2_half b⟩

/-- Exercise 22.26(1): the probability that the party at `x` wins against a party at `y`. -/
noncomputable def downs_win2 (x y : ℝ) : ℝ :=
  if 1 / 2 < downs_share2 x y then 1 else if downs_share2 x y < 1 / 2 then 0 else 1 / 2

theorem downs_win2_add (x y : ℝ) : downs_win2 x y + downs_win2 y x = 1 := by
  have := downs_share2_add x y
  unfold downs_win2
  split_ifs <;> linarith

/-- **Exercise 22.26(1)** (Acemoglu, MS p. 1017), parties maximising the probability of coming to
power: `(pA, pB)` is an equilibrium iff `pA = pB = 1/2`. -/
theorem exercise_22_26_1_prob {pA pB : ℝ} (hA : pA ∈ Set.Icc (0 : ℝ) 1)
    (hB : pB ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ a ∈ Set.Icc (0 : ℝ) 1, downs_win2 a pB ≤ downs_win2 pA pB) ∧
        ∀ b ∈ Set.Icc (0 : ℝ) 1, downs_win2 b pA ≤ downs_win2 pB pA) ↔
      pA = 1 / 2 ∧ pB = 1 / 2 := by
  have hcopy : ∀ y, downs_win2 y y = 1 / 2 := fun y => by
    simp [downs_win2, downs_share2_copy]
  constructor
  · rintro ⟨h1, h2⟩
    have s1 := h1 pB hB
    have s2 := h2 pA hA
    rw [hcopy] at s1 s2
    have hsum := downs_win2_add pA pB
    have hw : downs_win2 pA pB = 1 / 2 := by linarith
    have hh : downs_share2 pA pB = 1 / 2 := by
      unfold downs_win2 at hw
      split_ifs at hw with c1 c2 <;> linarith
    by_contra hne
    obtain ⟨a, ha, hlt⟩ := downs_share2_improve hA hB hh hne
    have := h1 a ha
    rw [downs_win2, ite_eq_left hlt, hw] at this
    norm_num at this
  · rintro ⟨rfl, rfl⟩
    have hle : ∀ a, downs_win2 a (1 / 2) ≤ 1 / 2 := fun a => by
      have := downs_share2_half a
      unfold downs_win2
      split_ifs <;> linarith
    exact ⟨fun a _ => by rw [hcopy]; exact hle a, fun b _ => by rw [hcopy]; exact hle b⟩

end TwoParties

section ThreeParties

/-- The left end of the cell of a party at `x` caused by a party at `y`. -/
noncomputable def downs_lowB (x y : ℝ) : ℝ := if y < x then (x + y) / 2 else 0

/-- The right end of the cell of a party at `x` caused by a party at `y`. -/
noncomputable def downs_highB (x y : ℝ) : ℝ := if x < y then (x + y) / 2 else 1

/-- Exercise 22.26(2)–(3): the vote share of a party at `x` when the other two parties are at `y`
and `z`: the length of the set of voters for whom `x` is a nearest platform, divided by the
number of parties at `x`. -/
noncomputable def downs_share3 (x y z : ℝ) : ℝ :=
  (min (downs_highB x y) (downs_highB x z) - max (downs_lowB x y) (downs_lowB x z)) /
    (1 + (if y = x then 1 else 0) + (if z = x then 1 else 0))

theorem downs_share3_left {x y z : ℝ} (hxy : x < y) (hxz : x < z) (_hy : y ≤ 1) (_hz : z ≤ 1) :
    downs_share3 x y z = min ((x + y) / 2) ((x + z) / 2) := by
  unfold downs_share3 downs_highB downs_lowB
  rw [ite_eq_left hxy, ite_eq_left hxz, ite_eq_right (not_lt.2 hxy.le),
      ite_eq_right (not_lt.2 hxz.le),
    ite_eq_right (ne_of_gt hxy), ite_eq_right (ne_of_gt hxz), max_self]
  norm_num

theorem downs_share3_right {x y z : ℝ} (hyx : y < x) (hzx : z < x) (_hy : 0 ≤ y) (_hz : 0 ≤ z) :
    downs_share3 x y z = 1 - max ((x + y) / 2) ((x + z) / 2) := by
  unfold downs_share3 downs_highB downs_lowB
  rw [ite_eq_left hyx, ite_eq_left hzx, ite_eq_right (not_lt.2 hyx.le),
      ite_eq_right (not_lt.2 hzx.le),
    ite_eq_right (ne_of_lt hyx), ite_eq_right (ne_of_lt hzx), min_self]
  norm_num

theorem downs_share3_mid {x y z : ℝ} (hyx : y < x) (hxz : x < z) (hy : 0 ≤ y) (hz : z ≤ 1) :
    downs_share3 x y z = (z - y) / 2 := by
  unfold downs_share3 downs_highB downs_lowB
  rw [ite_eq_left hyx, ite_eq_right (not_lt.2 hyx.le), ite_eq_left hxz,
      ite_eq_right (not_lt.2 hxz.le),
    ite_eq_right (ne_of_lt hyx), ite_eq_right (ne_of_gt hxz), min_eq_right (by linarith),
    max_eq_left (by linarith)]
  ring

theorem downs_share3_pairLeft {x y z : ℝ} (hyx : y = x) (hxz : x < z) (hz : z ≤ 1) :
    downs_share3 x y z = (x + z) / 4 := by
  subst hyx
  unfold downs_share3 downs_highB downs_lowB
  rw [ite_eq_right (lt_irrefl _), ite_eq_left hxz, ite_eq_right (lt_irrefl _),
      ite_eq_right (not_lt.2 hxz.le),
    ite_eq_left rfl, ite_eq_right (ne_of_gt hxz), min_eq_right (by linarith), max_self]
  ring

theorem downs_share3_pairRight {x y z : ℝ} (hyx : y = x) (hzx : z < x) (hz : 0 ≤ z) :
    downs_share3 x y z = (1 - (x + z) / 2) / 2 := by
  subst hyx
  unfold downs_share3 downs_highB downs_lowB
  rw [ite_eq_right (lt_irrefl _), ite_eq_right (not_lt.2 hzx.le), ite_eq_right (lt_irrefl _),
      ite_eq_left hzx,
    ite_eq_left rfl, ite_eq_right (ne_of_lt hzx), min_self, max_eq_right (by linarith)]
  ring

theorem downs_share3_all (x : ℝ) : downs_share3 x x x = 1 / 3 := by
  unfold downs_share3 downs_highB downs_lowB
  simp only [lt_irrefl, ite_false, ite_true, min_self, max_self]
  norm_num

theorem downs_share3_comm (x y z : ℝ) : downs_share3 x y z = downs_share3 x z y := by
  unfold downs_share3
  rw [min_comm, max_comm, add_assoc, add_comm (if y = x then (1 : ℝ) else 0), ← add_assoc]

/-- Exercise 22.26(2): the probability that a party with vote share `s₀` wins against parties
with shares `s₁`, `s₂` under plurality rule with equal tie breaking. -/
noncomputable def downs_win3 (s₀ s₁ s₂ : ℝ) : ℝ :=
  if s₁ < s₀ ∧ s₂ < s₀ then 1 else if s₀ < s₁ ∨ s₀ < s₂ then 0
  else if s₁ = s₀ ∧ s₂ = s₀ then 1 / 3 else 1 / 2

theorem downs_win3_le_one (s₀ s₁ s₂ : ℝ) : downs_win3 s₀ s₁ s₂ ≤ 1 := by
  unfold downs_win3
  split_ifs <;> norm_num

theorem downs_win3_zero {s₀ s₁ s₂ : ℝ} (h : s₀ < s₁ ∨ s₀ < s₂) : downs_win3 s₀ s₁ s₂ = 0 := by
  unfold downs_win3
  rw [ite_eq_right (fun h' => by rcases h with h | h <;> linarith [h'.1, h'.2]), ite_eq_left h]

/-- The winning probability of a party at `x` when the others are at `y` and `z`. -/
noncomputable def downs_winAt3 (x y z : ℝ) : ℝ :=
  downs_win3 (downs_share3 x y z) (downs_share3 y x z) (downs_share3 z x y)

/-- Exercise 22.26(2)–(3): `(a, b, c)` is a pure-strategy equilibrium for the payoff `f` of a
party at its first argument when the other two are at the remaining ones. -/
def downs_IsNash3 (f : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∀ q ∈ Set.Icc (0 : ℝ) 1, f q b c ≤ f a b c ∧ f q a c ≤ f b a c ∧ f q a b ≤ f c a b

/-- **Exercise 22.26(2)** (Acemoglu, MS p. 1017), probability-maximising parties: Downsian
convergence fails, there is no equilibrium with all three parties at the same position (a
party moving slightly towards the larger side wins for sure). -/
theorem exercise_22_26_2_no_convergence {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ¬downs_IsNash3 downs_winAt3 x x x := by
  obtain ⟨hx0, hx1⟩ := hx
  intro hN
  have hcur : downs_winAt3 x x x = 1 / 3 := by
    unfold downs_winAt3 downs_win3
    rw [downs_share3_all]
    norm_num
  have hwin : ∀ q, downs_share3 x x q < downs_share3 q x x → downs_winAt3 q x x = 1 := by
    intro q hq
    rw [downs_share3_comm x x q] at hq
    unfold downs_winAt3 downs_win3
    rw [ite_eq_left ⟨hq, hq⟩]
  rcases le_or_gt x (1 / 2) with h | h
  · have hq : downs_share3 x x ((x + 1) / 2) < downs_share3 ((x + 1) / 2) x x := by
      rw [downs_share3_pairLeft rfl (by linarith) (by linarith),
        downs_share3_right (by linarith) (by linarith) hx0 hx0, max_self]
      linarith
    have := (hN ((x + 1) / 2) ⟨by linarith, by linarith⟩).1
    rw [hwin _ hq, hcur] at this
    norm_num at this
  · have hq : downs_share3 x x (x / 2) < downs_share3 (x / 2) x x := by
      rw [downs_share3_pairRight rfl (by linarith) (by linarith),
        downs_share3_left (by linarith) (by linarith) hx1 hx1, min_self]
      linarith
    have := (hN (x / 2) ⟨by linarith, by linarith⟩).1
    rw [hwin _ hq, hcur] at this
    norm_num at this

/-- **Exercise 22.26(2)** (Acemoglu, MS p. 1017), probability-maximising parties: `(1/8, 1/8, 3/4)`
is a pure-strategy equilibrium (the party at `3/4` wins with vote share `9/16`, and neither of
the other two can win or tie by moving). -/
theorem exercise_22_26_2_example : downs_IsNash3 downs_winAt3 (1 / 8) (1 / 8) (3 / 4) := by
  have hloser : downs_winAt3 (1 / 8) (1 / 8) (3 / 4) = 0 := by
    unfold downs_winAt3
    refine downs_win3_zero (Or.inr ?_)
    rw [downs_share3_pairLeft rfl (by norm_num) (by norm_num),
      downs_share3_right (by norm_num) (by norm_num) (by norm_num) (by norm_num), max_self]
    norm_num
  have hdev : ∀ q ∈ Set.Icc (0 : ℝ) 1, downs_winAt3 q (1 / 8) (3 / 4) = 0 := by
    rintro q ⟨hq0, hq1⟩
    unfold downs_winAt3
    refine downs_win3_zero ?_
    rcases lt_trichotomy q (1 / 8) with h1 | h1 | h1
    · left
      rw [downs_share3_left h1 (by linarith) (by norm_num) (by norm_num),
        downs_share3_mid h1 (by norm_num) hq0 (by norm_num), min_eq_left (by linarith)]
      linarith
    · right
      subst h1
      rw [downs_share3_pairLeft rfl (by norm_num) (by norm_num),
        downs_share3_right (by norm_num) (by norm_num) (by norm_num) (by norm_num), max_self]
      norm_num
    rcases lt_trichotomy q (3 / 4) with h2 | h2 | h2
    · rw [downs_share3_mid h1 h2 (by norm_num) (by norm_num),
        downs_share3_left h1 (by norm_num) hq1 (by norm_num),
        downs_share3_right h2 (by norm_num) (by linarith) (by norm_num),
        min_eq_left (by linarith), max_eq_left (by linarith)]
      by_contra hc
      push Not at hc
      linarith [hc.1, hc.2]
    · left
      subst h2
      rw [downs_share3_comm, downs_share3_pairRight rfl (by norm_num) (by norm_num),
        downs_share3_left (by norm_num) (by norm_num) (by norm_num) (by norm_num), min_self]
      norm_num
    · left
      rw [downs_share3_right (by linarith) h2 (by norm_num) (by norm_num),
        downs_share3_left (by linarith) (by norm_num) hq1 (by norm_num),
        max_eq_right (by linarith), min_eq_right (by linarith)]
      linarith
  have hC : downs_winAt3 (3 / 4) (1 / 8) (1 / 8) = 1 := by
    unfold downs_winAt3 downs_win3
    rw [downs_share3_right (x := 3 / 4) (y := 1 / 8) (z := 1 / 8) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      downs_share3_comm (1 / 8) (3 / 4) (1 / 8),
      downs_share3_pairLeft rfl (by norm_num) (by norm_num), max_self,
      ite_eq_left (by norm_num)]
  intro q hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hdev q hq, hloser]
  · rw [hdev q hq, hloser]
  · rw [hC]
    exact downs_win3_le_one _ _ _

/-- A party alone at the left of the other two gains votes by moving towards them. -/
theorem downs_share3_moveRight {x y z : ℝ} (hxy : x < y) (hxz : x < z) (hy : y ≤ 1)
    (hz : z ≤ 1) :
    downs_share3 x y z < downs_share3 ((x + min y z) / 2) y z := by
  have hm1 : x < min y z := lt_min hxy hxz
  have hq1 : (x + min y z) / 2 < y := by linarith [min_le_left y z]
  have hq2 : (x + min y z) / 2 < z := by linarith [min_le_right y z]
  rw [downs_share3_left hxy hxz hy hz, downs_share3_left hq1 hq2 hy hz]
  rcases le_total y z with h | h
  · rw [min_eq_left h, min_eq_left (by linarith), min_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h, min_eq_right (by linarith), min_eq_right (by linarith)]
    linarith

/-- A party alone at the right of the other two gains votes by moving towards them. -/
theorem downs_share3_moveLeft {x y z : ℝ} (hyx : y < x) (hzx : z < x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    downs_share3 x y z < downs_share3 ((x + max y z) / 2) y z := by
  have hm1 : max y z < x := max_lt hyx hzx
  have hq1 : y < (x + max y z) / 2 := by linarith [le_max_left y z]
  have hq2 : z < (x + max y z) / 2 := by linarith [le_max_right y z]
  rw [downs_share3_right hyx hzx hy hz, downs_share3_right hq1 hq2 hy hz]
  rcases le_total y z with h | h
  · rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith

/-- **Exercise 22.26(3)** (Acemoglu, MS p. 1017): if the three parties maximise their vote
shares, there is no pure-strategy equilibrium: a party alone at an extreme position moves
inwards; if all three coincide, any party moves towards the larger side. -/
theorem exercise_22_26_3 {a b c : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) : ¬downs_IsNash3 downs_share3 a b c := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hc0, hc1⟩ := hc
  intro hN
  have hmem : ∀ {u v w : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      (u + min v w) / 2 ∈ Set.Icc (0 : ℝ) 1 ∧ (u + max v w) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    fun {u v w} h1 h2 h3 h4 h5 h6 => ⟨⟨by linarith [le_min h3 h5], by linarith [min_le_left v w]⟩,
      ⟨by linarith [le_max_left v w], by linarith [max_le h4 h6]⟩⟩
  have lA : a < b → a < c → False := fun h1 h2 => by
    have := (hN _ (hmem ha0 ha1 hb0 hb1 hc0 hc1).1).1
    linarith [downs_share3_moveRight h1 h2 hb1 hc1]
  have lB : b < a → b < c → False := fun h1 h2 => by
    have := (hN _ (hmem hb0 hb1 ha0 ha1 hc0 hc1).1).2.1
    linarith [downs_share3_moveRight h1 h2 ha1 hc1]
  have lC : c < a → c < b → False := fun h1 h2 => by
    have := (hN _ (hmem hc0 hc1 ha0 ha1 hb0 hb1).1).2.2
    linarith [downs_share3_moveRight h1 h2 ha1 hb1]
  have rA : b < a → c < a → False := fun h1 h2 => by
    have := (hN _ (hmem ha0 ha1 hb0 hb1 hc0 hc1).2).1
    linarith [downs_share3_moveLeft h1 h2 hb0 hc0]
  have rB : a < b → c < b → False := fun h1 h2 => by
    have := (hN _ (hmem hb0 hb1 ha0 ha1 hc0 hc1).2).2.1
    linarith [downs_share3_moveLeft h1 h2 ha0 hc0]
  have rC : a < c → b < c → False := fun h1 h2 => by
    have := (hN _ (hmem hc0 hc1 ha0 ha1 hb0 hb1).2).2.2
    linarith [downs_share3_moveLeft h1 h2 ha0 hb0]
  have eq3 : a = b → a = c → False := fun h1 h2 => by
    subst h1 h2
    rcases le_or_gt a (1 / 2) with h | h
    · have := (hN ((a + 1) / 2) ⟨by linarith, by linarith⟩).1
      rw [downs_share3_all, downs_share3_right (by linarith) (by linarith) ha0 ha0,
        max_self] at this
      linarith
    · have := (hN (a / 2) ⟨by linarith, by linarith⟩).1
      rw [downs_share3_all, downs_share3_left (by linarith) (by linarith) ha1 ha1,
        min_self] at this
      linarith
  rcases lt_trichotomy a b with h1 | h1 | h1 <;> rcases lt_trichotomy a c with h2 | h2 | h2 <;>
    rcases lt_trichotomy b c with h3 | h3 | h3 <;>
    first
      | exact lA (by linarith) (by linarith)
      | exact lB (by linarith) (by linarith)
      | exact lC (by linarith) (by linarith)
      | exact rA (by linarith) (by linarith)
      | exact rB (by linarith) (by linarith)
      | exact rC (by linarith) (by linarith)
      | exact eq3 (by linarith) (by linarith)

end ThreeParties

end Acemoglu.PoliticalEconomy
