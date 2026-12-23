/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluPoliticalEconomy.MedianVoterGrowth
import AcemogluPoliticalEconomy.RedistributionExercises
import AcemogluPoliticalEconomy.Downs

/-!
# The median voter decides the tax: Proposition 22.23 and Exercise 22.35(4) via §22.6

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 22.23 (MS p. 999) and Exercise
22.35(4) (MS p. 1020), connected to the median voter theorems of §22.6 (Theorems 22.2, 22.4,
22.5, 22.6). In both models the continuation value does not depend on the tax being voted on,
so in a Markov perfect equilibrium each period's vote is a static majority vote over the tax
with the indirect preferences of the period; the equilibrium tax is the Condorcet winner, which
is also the unique Downsian (two-party) equilibrium platform. The electorate is a finite odd
set of voters `H` (the library's MVT is for finite electorates); policies are taxes in
`[0, 1]` (the subtype `Icc 0 1`).

* Proposition 22.23 (yeoman entrepreneurs, voters ordered by `−A_i`): single crossing
  (Proposition 22.22) gives Theorems 22.5–22.6. With each voter's most preferred tax unique
  (needed by Theorem 22.5; Exercise 22.33(1) shows `Ṽ` need not be quasi-concave), the most
  preferred tax `τ^m` of the voter with the median productivity is the unique Condorcet winner
  and the unique Downsian equilibrium platform, `τ^m < 1`, `τ^m = 0` iff `A^m ≥ Ā`:
  `proposition_22_23_medianVoter`. With Cobb–Douglas technology every voter's most preferred
  tax is unique (`medianVoterLink_cd_unique`), so the result holds without that hypothesis:
  `proposition_22_23_medianVoter_cd`.
* Exercise 22.35(4) (Alesina–Rodrik, voters ordered by capital share `θ_i`): strict concavity
  gives a unique most preferred tax, single-peaked preferences
  (`medianVoterLink_singlePeaked_of_strictConcave`), a positive most preferred tax
  (`medianVoterLink_J_exists_max`), and Theorems 22.2 and 22.4: the most preferred tax of the
  voter with the median capital share is the unique Condorcet winner and the unique Downsian
  equilibrium platform: `exercise_22_35_4_medianVoter`.
-/

namespace Acemoglu.PoliticalEconomy

open Set Real Kreps.ChoicePreferenceUtility MWG.SocialChoice

section Helpers

/-- On a convex set, if `b` maximises a strictly concave `u` and `x ≠ b`, then `u` is strictly
larger than `u x` at every point `a x + (1 − a) b` with `0 ≤ a < 1`. -/
theorem medianVoterLink_strictConcave_between {s : Set ℝ} {u : ℝ → ℝ} {x b a : ℝ}
    (hu : StrictConcaveOn ℝ s u) (hx : x ∈ s) (hb : b ∈ s) (hxb : x ≠ b)
    (hmax : ∀ t ∈ s, u t ≤ u b) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    u x < u (a * x + (1 - a) * b) := by
  rcases eq_or_lt_of_le ha0 with h | h
  · subst h
    have hmid := hu.2 hx hb hxb (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hm := hmax _ (hu.1 hx hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
    simp only [smul_eq_mul] at hmid hm
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    linarith
  · have hc := hu.2 hx hb hxb h (by linarith : 0 < 1 - a) (by ring)
    simp only [smul_eq_mul] at hc
    have := hmax x hx
    nlinarith

/-- A strictly concave function on `[0, 1]` with maximiser `b` gives single-peaked preferences
(Definition 22.2) over taxes in `[0, 1]` with bliss point `b`. -/
theorem medianVoterLink_singlePeaked_of_strictConcave {u : ℝ → ℝ}
    (hu : StrictConcaveOn ℝ (Icc 0 1) u) (b : Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ u b) :
    socialChoice_SinglePeaked (fun p : Icc (0 : ℝ) 1 => u p) b := by
  intro p'' p' h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (p'' : ℝ) < p' := h1
    have h2' : (p' : ℝ) ≤ b := h2
    have hd : 0 < (b : ℝ) - p'' := by linarith
    have := medianVoterLink_strictConcave_between hu p''.2 b.2 (by linarith) hmax
      (a := ((b : ℝ) - p') / ((b : ℝ) - p'')) (div_nonneg (by linarith) hd.le)
      ((div_lt_one hd).2 (by linarith))
    have e : ((b : ℝ) - p') / ((b : ℝ) - p'') * p'' + (1 - ((b : ℝ) - p') / ((b : ℝ) - p'')) * b
        = p' := by field_simp; ring
    rw [e] at this; exact this
  · have h1' : (b : ℝ) ≤ p' := h1
    have h2' : (p' : ℝ) < p'' := h2
    have hd : 0 < (p'' : ℝ) - b := by linarith
    have := medianVoterLink_strictConcave_between hu p''.2 b.2 (by linarith) hmax
      (a := ((p' : ℝ) - b) / ((p'' : ℝ) - b)) (div_nonneg (by linarith) hd.le)
      ((div_lt_one hd).2 (by linarith))
    have e : ((p' : ℝ) - b) / ((p'' : ℝ) - b) * p'' + (1 - ((p' : ℝ) - b) / ((p'' : ℝ) - b)) * b
        = p' := by field_simp; ring
    rw [e] at this; exact this

/-- A Condorcet winner is unique. -/
theorem medianVoterLink_condorcet_unique {H P V : Type*} [Fintype H] [LinearOrder V]
    {U : H → P → V} {p q : P} (hp : definition_22_1 U p) (hq : definition_22_1 U q) : q = p := by
  by_contra hne
  exact socialChoice_beats_asymm (hp q hne) (hq p (Ne.symm hne))

/-- A median agent for `A` is a median agent for `−A`. -/
theorem medianVoterLink_median_neg {H : Type*} [Fintype H] {A : H → ℝ} {m : H} :
    IsMedianAgent (fun i => -A i) m ↔ IsMedianAgent A m := by
  simp only [IsMedianAgent, neg_le_neg_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- If `b` is antitone in `θ`, a median agent for `θ` is a median agent for `b`. -/
theorem medianVoterLink_median_antitone {H X : Type*} [Fintype H] [LinearOrder X] {θ : H → ℝ}
    {b : H → X} (hanti : ∀ i j, θ i ≤ θ j → b j ≤ b i) {m : H} (hm : IsMedianAgent θ m) :
    IsMedianAgent b m := by
  obtain ⟨h1, h2⟩ := hm
  refine ⟨le_trans h2 ?_, le_trans h1 ?_⟩
  · exact Nat.mul_le_mul_left 2 (Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hanti i m hi))
  · exact Nat.mul_le_mul_left 2 (Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hanti m i hi))

end Helpers

section Proposition23

variable {H : Type*} [Fintype H] {β : ℝ} {f kh : ℝ → ℝ}

/-- Acemoglu, Proposition 22.23, MS p. 999, with Theorems 22.5–22.6 (MS pp. 988–989): with an
odd number of voters with productivities `A_i ≥ 0`, each with a unique most preferred tax
`bliss i ∈ [0, 1]` of the indirect utility (22.54), the most preferred tax `τ^m` of a voter `m`
with the median productivity is the Condorcet winner, the only Condorcet winner, and the only
Downsian equilibrium platform (both parties propose `τ^m`); moreover `τ^m < 1`, `τ^m = 0` if
`A^m ≥ Ā`, and `τ^m > 0` if `A^m < Ā`. Single crossing (Proposition 22.22) holds with voters
ordered by `−A_i`. -/
theorem proposition_22_23_medianVoter (hβ : 0 < β) (hR : medianVoter_Regular β f kh)
    {Abar : ℝ} (hAbar : 0 < Abar) (A : H → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hodd : Odd (Fintype.card H)) (bliss : H → Icc (0 : ℝ) 1)
    (hbliss : ∀ i (q : Icc (0 : ℝ) 1), q ≠ bliss i →
      medianVoter_Vt β f kh Abar (A i) q < medianVoter_Vt β f kh Abar (A i) (bliss i))
    {Q : ℝ} (hQ : 0 < Q) :
    ∃ m, IsMedianAgent A m ∧
      definition_22_1 (fun i (p : Icc (0 : ℝ) 1) => medianVoter_Vt β f kh Abar (A i) p)
        (bliss m) ∧
      (∀ q, definition_22_1 (fun i (p : Icc (0 : ℝ) 1) => medianVoter_Vt β f kh Abar (A i) p) q →
        q = bliss m) ∧
      (∀ pA pB, downs_IsNash (downs_winProb
          (fun i (p : Icc (0 : ℝ) 1) => medianVoter_Vt β f kh Abar (A i) p)) Q pA pB ↔
        pA = bliss m ∧ pB = bliss m) ∧
      (bliss m : ℝ) < 1 ∧ (Abar ≤ A m → (bliss m : ℝ) = 0) ∧ (A m < Abar → 0 < (bliss m : ℝ)) := by
  set U := fun i (p : Icc (0 : ℝ) 1) => medianVoter_Vt β f kh Abar (A i) p with hU
  have hfpos := medianVoter_fpos hR
  have hf0 : 0 ≤ f 0 := le_of_eq hR.2.2.2.2.1.symm
  have hSC : definition_22_3 U (fun i => -A i) := by
    intro p p' i i' hcase hpref
    have := proposition_22_22 hβ hR.1 hfpos hf0 Abar p p.2 p' p'.2 (-A i) (-A i')
      (by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩)
      (by simpa [hU] using hpref)
    simpa [hU] using this
  have hsame : ∀ i j, (fun i => -A i) i = (fun i => -A i) j → ∀ p q, U i p < U i q →
      U j p < U j q := by
    intro i j hij p q h
    have : A i = A j := by simpa using hij
    simpa [hU, this] using h
  obtain ⟨m, hm, hw⟩ := theorem_22_5 hbliss hsame hSC hodd
  have hcw := hw m hm
  obtain ⟨h40, hA4⟩ := equation_22_40 hcw
  have hmaxb : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      medianVoter_Vt β f kh Abar (A i) t ≤ medianVoter_Vt β f kh Abar (A i) (bliss i) := by
    intro i t ht
    by_cases h : (⟨t, ht⟩ : Icc (0 : ℝ) 1) = bliss i
    · rw [← h]
    · exact (hbliss i ⟨t, ht⟩ h).le
  obtain ⟨p1, p2, p3, -⟩ := proposition_22_23 hβ hR hAbar
  refine ⟨m, medianVoterLink_median_neg.1 hm, hcw,
    fun q hq => medianVoterLink_condorcet_unique hcw hq, downs_nash_iff hQ h40 hA4, ?_, ?_, ?_⟩
  · obtain ⟨τm, hτm, hτmax⟩ := p1 (A m) (hA m)
    by_contra hge
    have hne : (⟨τm, Ico_subset_Icc_self hτm⟩ : Icc (0 : ℝ) 1) ≠ bliss m := by
      intro e
      have : (bliss m : ℝ) = τm := by rw [← e]
      linarith [hτm.2]
    have := hbliss m _ hne
    have := hτmax _ (bliss m).2
    simp only at *
    linarith
  · intro hle
    by_contra hne
    have hpos : 0 < (bliss m : ℝ) := lt_of_le_of_ne (bliss m).2.1 (Ne.symm hne)
    have := p2 (A m) (lt_of_lt_of_le hAbar hle) hle (bliss m) ⟨hpos, (bliss m).2.2⟩
    have := hmaxb m 0 ⟨le_rfl, zero_le_one⟩
    linarith
  · intro hlt
    exact p3 (A m) (hA m) hlt (bliss m) (bliss m).2 (hmaxb m)

end Proposition23

section Exercise35

variable {α A β : ℝ}

theorem medianVoterLink_J_continuousOn (hα : 0 < α) (hα1 : α < 1) (hβ1 : β < 1) (hA : 0 < A)
    {θ : ℝ} (hθ : 0 < θ) : ContinuousOn (redistribution_J α A β θ) (Icc 0 1) := by
  have hβ' : 0 < 1 - β := by linarith
  have hp : Continuous (fun t : ℝ => t ^ α) := Real.continuous_rpow_const hα.le
  have hRc : Continuous (redistribution_R α A) := by
    unfold redistribution_R; fun_prop
  have hωc : Continuous (redistribution_ω α A) := by
    unfold redistribution_ω; fun_prop
  have hRpos := fun t (ht : t ∈ Icc (0 : ℝ) 1) => redistribution_R_pos hα1 hA ht
  have hω0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ redistribution_ω α A t := fun t ht => by
    unfold redistribution_ω; have := Real.rpow_nonneg ht.1 α; positivity
  unfold redistribution_J
  apply ContinuousOn.add
  · apply ContinuousOn.log ((continuousOn_const.mul hRc.continuousOn).add
      (hωc.div_const _).continuousOn)
    intro t ht
    have := hRpos t ht
    have := hω0 t ht
    have : 0 < θ * redistribution_R α A t + redistribution_ω α A t / (1 - β) := by positivity
    exact this.ne'
  · exact continuousOn_const.mul (hRc.continuousOn.log fun t ht => (hRpos t ht).ne')

/-- For capital share `θ > 0`, `J_θ` has a maximiser on `[0, 1]`, and every maximiser is
positive: a small tax raises the return `R` above `R(0) = 1` (as `(1 − α)Aτ^α > τ` for small
`τ`) and the wage `ω` above `ω(0) = 0`. -/
theorem medianVoterLink_J_exists_max (hα : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hA : 0 < A) {θ : ℝ} (hθ : 0 < θ) :
    (∃ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      redistribution_J α A β θ t ≤ redistribution_J α A β θ τ) ∧
    ∃ t0 ∈ Ioc (0 : ℝ) 1, redistribution_J α A β θ 0 < redistribution_J α A β θ t0 := by
  have hβ' : 0 < 1 - β := by linarith
  have hα' : 0 < 1 - α := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (medianVoterLink_J_continuousOn hα hα1 hβ1 hA hθ)
    exact ⟨τ, hτ, fun t ht => hmax ht⟩
  set c := (1 - α) * A / 2 with hc
  have hc0 : 0 < c := by positivity
  set t0 := min 1 (c ^ (1 - α)⁻¹) with ht0
  have ht0pos : 0 < t0 := lt_min one_pos (Real.rpow_pos_of_pos hc0 _)
  have ht01 : t0 ≤ 1 := min_le_left _ _
  have hpow : t0 ^ (1 - α) ≤ c := by
    calc t0 ^ (1 - α) ≤ (c ^ (1 - α)⁻¹) ^ (1 - α) :=
          Real.rpow_le_rpow ht0pos.le (min_le_right _ _) hα'.le
      _ = c := Real.rpow_inv_rpow hc0.le hα'.ne'
  have hsplit : t0 = t0 ^ α * t0 ^ (1 - α) := by
    rw [← Real.rpow_add ht0pos]; simp
  have hta : 0 < t0 ^ α := Real.rpow_pos_of_pos ht0pos α
  have hR1 : 1 < redistribution_R α A t0 := by
    unfold redistribution_R
    have : t0 ^ α * t0 ^ (1 - α) ≤ t0 ^ α * c := mul_le_mul_of_nonneg_left hpow hta.le
    have : t0 ^ α * c < t0 ^ α * ((1 - α) * A) := mul_lt_mul_of_pos_left (by linarith) hta
    nlinarith
  have hω : 0 < redistribution_ω α A t0 := by unfold redistribution_ω; positivity
  have hR0 : redistribution_R α A 0 = 1 := by
    simp [redistribution_R, Real.zero_rpow hα.ne']
  have hω0 : redistribution_ω α A 0 = 0 := by simp [redistribution_ω, Real.zero_rpow hα.ne']
  refine ⟨t0, ⟨ht0pos, ht01⟩, ?_⟩
  unfold redistribution_J
  rw [hR0, hω0]
  simp only [mul_one, zero_div, add_zero, Real.log_one, mul_zero]
  have h1 : θ < θ * redistribution_R α A t0 + redistribution_ω α A t0 / (1 - β) := by
    have : θ < θ * redistribution_R α A t0 := by nlinarith
    have : 0 < redistribution_ω α A t0 / (1 - β) := by positivity
    linarith
  have h2 := Real.log_lt_log hθ h1
  have h3 : 0 ≤ β / (1 - β) * Real.log (redistribution_R α A t0) :=
    mul_nonneg (by positivity) (Real.log_nonneg hR1.le)
  linarith

/-- Acemoglu, Exercise 22.35(4), MS p. 1020, with Theorems 22.2 and 22.4 (MS pp. 983, 986):
with an odd number of voters with capital shares `θ_i > 0`, every voter has a unique most
preferred constant tax `bliss i ∈ (0, 1]` (strict concavity of `J_θ`), preferences over the tax
are single peaked, and the most preferred tax of a voter `m` with the median capital share is
the Condorcet winner, the only Condorcet winner, and the only Downsian equilibrium platform. -/
theorem exercise_22_35_4_medianVoter {H : Type*} [Fintype H] (hα : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (θ : H → ℝ) (hθ : ∀ i, 0 < θ i)
    (hodd : Odd (Fintype.card H)) {Q : ℝ} (hQ : 0 < Q) :
    ∃ bliss : H → Icc (0 : ℝ) 1,
      (∀ i (q : Icc (0 : ℝ) 1), q ≠ bliss i →
        redistribution_J α A β (θ i) q < redistribution_J α A β (θ i) (bliss i)) ∧
      (∀ i, 0 < (bliss i : ℝ)) ∧
      (∀ i, socialChoice_SinglePeaked (fun p : Icc (0 : ℝ) 1 => redistribution_J α A β (θ i) p)
        (bliss i)) ∧
      ∃ m, IsMedianAgent θ m ∧
        definition_22_1 (fun i (p : Icc (0 : ℝ) 1) => redistribution_J α A β (θ i) p)
          (bliss m) ∧
        (∀ q, definition_22_1 (fun i (p : Icc (0 : ℝ) 1) => redistribution_J α A β (θ i) p) q →
          q = bliss m) ∧
        (∀ pA pB, downs_IsNash (downs_winProb
            (fun i (p : Icc (0 : ℝ) 1) => redistribution_J α A β (θ i) p)) Q pA pB ↔
          pA = bliss m ∧ pB = bliss m) := by
  obtain ⟨hconc, hmono, -, -⟩ := exercise_22_35_4 hα hα1 hβ0 hβ1 hA
  have hex : ∀ i, ∃ b : Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      redistribution_J α A β (θ i) t ≤ redistribution_J α A β (θ i) b := fun i => by
    obtain ⟨⟨τ, hτ, hmax⟩, -⟩ := medianVoterLink_J_exists_max hα hα1 hβ0 hβ1 hA (hθ i)
    exact ⟨⟨τ, hτ⟩, hmax⟩
  choose bliss hbmax using hex
  have huniq : ∀ i (q : Icc (0 : ℝ) 1), q ≠ bliss i →
      redistribution_J α A β (θ i) q < redistribution_J α A β (θ i) (bliss i) := by
    intro i q hq
    have hq' : (q : ℝ) ≠ bliss i := fun e => hq (Subtype.ext e)
    have := medianVoterLink_strictConcave_between (hconc (θ i) (hθ i)) q.2 (bliss i).2 hq'
      (hbmax i) le_rfl one_pos
    simpa using this
  have hpos : ∀ i, 0 < (bliss i : ℝ) := by
    intro i
    obtain ⟨-, t0, ht0, hlt⟩ := medianVoterLink_J_exists_max hα hα1 hβ0 hβ1 hA (hθ i)
    by_contra hle
    have h0 : (bliss i : ℝ) = 0 := le_antisymm (not_lt.1 hle) (bliss i).2.1
    have := hbmax i t0 ⟨ht0.1.le, ht0.2⟩
    rw [h0] at this
    linarith
  have hSP : ∀ i, socialChoice_SinglePeaked
      (fun p : Icc (0 : ℝ) 1 => redistribution_J α A β (θ i) p) (bliss i) :=
    fun i => medianVoterLink_singlePeaked_of_strictConcave (hconc (θ i) (hθ i)) _ (hbmax i)
  have hanti : ∀ i j, θ i ≤ θ j → bliss j ≤ bliss i := by
    intro i j hij
    rcases eq_or_lt_of_le hij with e | e
    · have : bliss j = bliss i := by
        by_contra hne
        have := huniq i (bliss j) hne
        have := hbmax j (bliss i) (bliss i).2
        rw [← e] at this
        linarith
      rw [this]
    · exact hmono (θ i) (θ j) (bliss i) (bliss j) (hθ i).le e ⟨hpos i, (bliss i).2.2⟩
        ⟨hpos j, (bliss j).2.2⟩ (hbmax i) (hbmax j)
  obtain ⟨pm, hcw, -, hall, -⟩ := theorem_22_2 hSP hodd
  have hne : Nonempty H := Fintype.card_pos_iff.1 hodd.pos
  obtain ⟨m, hm⟩ := median_exists θ
  have hbm : bliss m = pm := hall m (medianVoterLink_median_antitone hanti hm)
  rw [← hbm] at hcw
  obtain ⟨h40, hA4⟩ := equation_22_40 hcw
  exact ⟨bliss, huniq, hpos, hSP, m, hm, hcw,
    fun q hq => medianVoterLink_condorcet_unique hcw hq, downs_nash_iff hQ h40 hA4⟩

end Exercise35

section CobbDouglasUnique

/-- The peak of `χ(s) = s^e (Ā − D s)` on `[0, 1]`: `s₀ = 1` if `(1 + e) D ≤ e Ā`, else
`s₀ = e Ā/((1 + e) D)` (the root of `χ'`). -/
noncomputable def medianVoterLink_peak (e Abar D : ℝ) : ℝ :=
  if (1 + e) * D ≤ e * Abar then 1 else e * Abar / ((1 + e) * D)

/-- `χ(s) = s^e (Ā − D s)` (`e > 0`, `Ā > 0`) has the unique maximiser `s₀ ∈ (0, 1]` on
`[0, 1]`: `χ' = (s^e/s)(eĀ − (1 + e)D s)` is positive below `s₀` and negative above. -/
theorem medianVoterLink_chi_unique {e Abar D : ℝ} (he : 0 < e) (hAbar : 0 < Abar) :
    0 < medianVoterLink_peak e Abar D ∧ medianVoterLink_peak e Abar D ≤ 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, s ≠ medianVoterLink_peak e Abar D →
        s ^ e * (Abar - D * s) <
          medianVoterLink_peak e Abar D ^ e * (Abar - D * medianVoterLink_peak e Abar D) := by
  set s0 := medianVoterLink_peak e Abar D with hs0
  have heA : 0 < e * Abar := mul_pos he hAbar
  -- position of `s₀` and sign of `eĀ − (1 + e)Ds`
  have hpos : 0 < s0 ∧ s0 ≤ 1 ∧ (∀ s, 0 < s → s < s0 → 0 < e * Abar - (1 + e) * D * s) ∧
      ∀ s, s0 < s → s < 1 → e * Abar - (1 + e) * D * s < 0 := by
    rw [hs0]; unfold medianVoterLink_peak
    split_ifs with h
    · refine ⟨one_pos, le_rfl, fun s hs hs1 => ?_, fun s hs hs1 => absurd hs1 (not_lt.2 hs.le)⟩
      rcases le_or_gt D 0 with hD | hD
      · have : (1 + e) * D * s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hD) hs.le
        linarith
      · have : (1 + e) * D * s < (1 + e) * D * 1 :=
          mul_lt_mul_of_pos_left hs1 (by positivity)
        linarith
    · push Not at h
      have hD : 0 < (1 + e) * D := lt_trans heA h
      refine ⟨div_pos heA hD, (div_le_one hD).2 h.le, fun s hs hs1 => ?_, fun s hs hs1 => ?_⟩
      · rw [lt_div_iff₀ hD] at hs1; nlinarith
      · rw [div_lt_iff₀ hD] at hs; nlinarith
  obtain ⟨h0, h1, hup, hdown⟩ := hpos
  set χ := fun s : ℝ => s ^ e * (Abar - D * s) with hχ
  have hcont : ContinuousOn χ (Icc 0 1) :=
    ((Real.continuous_rpow_const he.le).mul (by fun_prop)).continuousOn
  have hder : ∀ s, 0 < s → HasDerivAt χ (s ^ e / s * (e * Abar - (1 + e) * D * s)) s := by
    intro s hs
    have h1 := Real.hasDerivAt_rpow_const (p := e) (Or.inl hs.ne')
    have h2 := ((hasDerivAt_id s).const_mul D).const_sub Abar
    have h3 : HasDerivAt (fun x => x ^ e * (Abar - D * id x)) _ s := h1.mul h2
    rw [Real.rpow_sub_one hs.ne'] at h3
    simp only [id] at h3
    convert h3 using 1
    field_simp
    ring
  have hmono : StrictMonoOn χ (Icc 0 s0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 s0) (hcont.mono (Icc_subset_Icc
      le_rfl h1)) (fun s hs => by rw [interior_Icc] at hs; exact (hder s hs.1).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have := hup s hs.1 hs.2
    have : 0 < s ^ e / s := div_pos (Real.rpow_pos_of_pos hs.1 e) hs.1
    positivity
  have hanti : StrictAntiOn χ (Icc s0 1) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc s0 1) (hcont.mono (Icc_subset_Icc
      h0.le le_rfl)) (fun s hs => by
        rw [interior_Icc] at hs; exact (hder s (lt_trans h0 hs.1)).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have := hdown s hs.1 hs.2
    have : 0 < s ^ e / s := div_pos (Real.rpow_pos_of_pos (lt_trans h0 hs.1) e) (lt_trans h0 hs.1)
    nlinarith
  refine ⟨h0, h1, fun s hs hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono ⟨hs.1, hlt.le⟩ ⟨h0.le, le_rfl⟩ hlt
  · exact hanti ⟨le_rfl, h1⟩ ⟨hgt.le, hs.2⟩ hgt

variable {α β : ℝ}

/-- The Cobb–Douglas indirect utility (22.54) in closed form: with `x = αβ(1 − τ)` and
`e = α/(1 − α)`, `Ṽ(τ) = β x^e (Ā − (Ā − (1 − α)A)(1 − τ))`. -/
theorem medianVoterLink_cd_Vt (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (Abar A : ℝ) {τ : ℝ}
    (hτ : τ ≤ 1) :
    medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar A τ =
      β * (β * α) ^ (α / (1 - α)) * ((1 - τ) ^ (α / (1 - α)) *
        (Abar - (Abar - A * (1 - α)) * (1 - τ))) := by
  have hα' : 0 < 1 - α := by linarith
  have hx : 0 ≤ β * (1 - τ) * α := by have : 0 ≤ 1 - τ := by linarith
                                      positivity
  have hfk : medianVoter_cdK α β τ ^ α = (β * (1 - τ) * α) ^ (α / (1 - α)) := by
    unfold medianVoter_cdK
    rw [← Real.rpow_mul hx]; congr 1; field_simp
  have hk : medianVoter_cdK α β τ =
      (β * (1 - τ) * α) * (β * (1 - τ) * α) ^ (α / (1 - α)) := by
    unfold medianVoter_cdK
    rw [show 1 / (1 - α) = 1 + α / (1 - α) by field_simp; ring,
      Real.rpow_add' hx (by have : 0 < α / (1 - α) := by positivity
                            linarith), Real.rpow_one]
  have hsplit : (β * (1 - τ) * α) ^ (α / (1 - α)) =
      (β * α) ^ (α / (1 - α)) * (1 - τ) ^ (α / (1 - α)) := by
    rw [show β * (1 - τ) * α = (β * α) * (1 - τ) by ring,
      Real.mul_rpow (by positivity) (by linarith)]
  unfold medianVoter_Vt medianVoter_g medianVoter_obj
  simp only
  rw [hfk, hk, hsplit]
  ring

/-- With Cobb–Douglas technology `f(k) = k^α`, every voter (`A ≥ 0`, `Ā > 0`) has a unique most
preferred tax `τ* = 1 − s₀` with `s₀ = medianVoterLink_peak (α/(1 − α)) Ā (Ā − (1 − α)A)`. -/
theorem medianVoterLink_cd_unique (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) {Abar : ℝ}
    (hAbar : 0 < Abar) (A : ℝ) :
    1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A * (1 - α)) ∈ Icc (0 : ℝ) 1 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        τ ≠ 1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A * (1 - α)) →
        medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar A τ <
          medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar A
            (1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A * (1 - α))) := by
  have hα' : 0 < 1 - α := by linarith
  have he : 0 < α / (1 - α) := by positivity
  obtain ⟨h0, h1, hu⟩ := medianVoterLink_chi_unique (D := Abar - A * (1 - α)) he hAbar
  refine ⟨⟨by linarith, by linarith⟩, fun τ hτ hne => ?_⟩
  rw [medianVoterLink_cd_Vt hα hα1 hβ Abar A hτ.2, medianVoterLink_cd_Vt hα hα1 hβ Abar A
    (by linarith), sub_sub_cancel]
  have hK : 0 < β * (β * α) ^ (α / (1 - α)) := mul_pos hβ (Real.rpow_pos_of_pos (by positivity) _)
  exact mul_lt_mul_of_pos_left (hu (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    (fun e => hne (by linarith))) hK

/-- The Cobb–Douglas most preferred tax in closed form: `τ* = 0` if `A ≥ Ā`, and
`τ* = (1 − α)(Ā − A)/(Ā − (1 − α)A)` if `A < Ā`. -/
theorem medianVoterLink_cd_tax (hα : 0 < α) (hα1 : α < 1) {Abar A : ℝ} (hA : 0 ≤ A) :
    (Abar ≤ A → 1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A * (1 - α)) = 0) ∧
      (A < Abar → 1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A * (1 - α)) =
        (1 - α) * (Abar - A) / (Abar - (1 - α) * A)) := by
  have hα' : 0 < 1 - α := by linarith
  have hcond : (1 + α / (1 - α)) * (Abar - A * (1 - α)) ≤ α / (1 - α) * Abar ↔ Abar ≤ A := by
    rw [show (1 + α / (1 - α)) * (Abar - A * (1 - α)) = (Abar - A * (1 - α)) / (1 - α) by
      field_simp; ring, show α / (1 - α) * Abar = α * Abar / (1 - α) by ring,
      div_le_div_iff_of_pos_right hα']
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  unfold medianVoterLink_peak
  split_ifs with hc
  · exact ⟨fun _ => by ring, fun h => absurd (hcond.1 hc) (not_le.2 h)⟩
  refine ⟨fun h => absurd (hcond.2 h) hc, fun h => ?_⟩
  have hD : 0 < Abar - (1 - α) * A := by nlinarith
  field_simp
  ring

/-- Acemoglu, Proposition 22.23, MS p. 999, Cobb–Douglas case, with Theorems 22.5–22.6: for
`f(k) = k^α`, an odd number of voters with productivities `A_i ≥ 0` and `Ā > 0`, every voter's
most preferred tax is unique (`τ_i = 0` if `A_i ≥ Ā`, else `(1 − α)(Ā − A_i)/(Ā − (1 − α)A_i)`,
`medianVoterLink_cd_tax`), and the most preferred tax of a voter with the median productivity
is the unique Condorcet winner and the unique Downsian equilibrium platform; it is below one,
zero iff `A^m ≥ Ā`. -/
theorem proposition_22_23_medianVoter_cd {H : Type*} [Fintype H] (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) {Abar : ℝ} (hAbar : 0 < Abar) (A : H → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hodd : Odd (Fintype.card H)) {Q : ℝ} (hQ : 0 < Q) :
    ∃ bliss : H → Icc (0 : ℝ) 1,
      (∀ i, (bliss i : ℝ) = 1 - medianVoterLink_peak (α / (1 - α)) Abar (Abar - A i * (1 - α))) ∧
      ∃ m, IsMedianAgent A m ∧
        definition_22_1 (fun i (p : Icc (0 : ℝ) 1) =>
          medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (A i) p) (bliss m) ∧
        (∀ q, definition_22_1 (fun i (p : Icc (0 : ℝ) 1) =>
          medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (A i) p) q →
          q = bliss m) ∧
        (∀ pA pB, downs_IsNash (downs_winProb (fun i (p : Icc (0 : ℝ) 1) =>
            medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (A i) p)) Q pA pB ↔
          pA = bliss m ∧ pB = bliss m) ∧
        (bliss m : ℝ) < 1 ∧ (Abar ≤ A m → (bliss m : ℝ) = 0) ∧
        (A m < Abar → 0 < (bliss m : ℝ)) := by
  set bliss : H → Icc (0 : ℝ) 1 := fun i =>
    ⟨_, (medianVoterLink_cd_unique hα hα1 hβ hAbar (A i)).1⟩ with hb
  have hbliss : ∀ i (q : Icc (0 : ℝ) 1), q ≠ bliss i →
      medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (A i) q <
        medianVoter_Vt β (fun k => k ^ α) (medianVoter_cdK α β) Abar (A i) (bliss i) :=
    fun i q hq => (medianVoterLink_cd_unique hα hα1 hβ hAbar (A i)).2 q q.2
      (fun e => hq (Subtype.ext e))
  exact ⟨bliss, fun i => rfl, proposition_22_23_medianVoter hβ (medianVoter_cd_regular hα hα1 hβ)
    hAbar A hA hodd bliss hbliss hQ⟩

end CobbDouglasUnique

end Acemoglu.PoliticalEconomy
