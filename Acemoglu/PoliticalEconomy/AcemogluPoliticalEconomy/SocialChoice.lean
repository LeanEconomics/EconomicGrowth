/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import MWGSocialChoice.ArrowConditions
import ChoicePreferenceUtility.CountableUtility
import ChoicePreferenceUtility.FiniteUtility
import ChoicePreferenceUtility.Lexicographic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Social orderings and Arrow's theorem (Acemoglu, Sections 22.6.1–22.6.2)

Acemoglu, *Introduction to Modern Economic Growth*, Section 22.6.1 (pp. 976–977) and
Section 22.6.2 (pp. 977–981), with Exercise 22.19 (p. 1015).

Preferences are relations `r : X → X → Prop` (`r p p'` reads `p ≿ p'`); a profile `ρ` is in
`𝓡^H` (`MWG.SocialChoice.RationalProfiles`). A *social ordering* is a map
`φ : 𝓡^H → 𝓘` to reflexive and complete relations (`arrow_IsSocialOrdering`). We state the
book's conditions (`arrow_Transitive`, `arrow_WeaklyParetian`, `arrow_IIA` in the book's
"restriction" form, `arrow_DecisiveBetween`, `arrow_DictatorialBetween`, `arrow_Dictatorial`,
`arrow_StronglyDecisiveBetween`) and bridge them to the LeanMicroeconomics (MWG Chapter 21)
vocabulary, from which Arrow's theorem is imported.

* `theorem_22_1`: Arrow's theorem, with the hypotheses it needs: finitely many individuals
  and at least three alternatives (the book assumes `H` finite in Section 22.6.1 but never
  states `|P| ≥ 3`). `theorem_22_1_printed_false`: with two alternatives majority rule is a
  counterexample; `theorem_22_1_infinite_society`: with infinitely many individuals the
  ultrafilter rule (a hyperfilter on `ℕ`) is a counterexample.
* The two steps of the book's proof: `theorem_22_1_step_1` (a set strongly decisive between
  one pair is strongly decisive between every pair and imposes its unanimous strict
  preferences on every pair), `theorem_22_1_step_2` (some singleton is strongly decisive).
  `theorem_22_1_step_1_printed_false`: the book's Step 1 conclusion "`J` is dictatorial" (in
  its weak sense of decisiveness) is false for `|J| ≥ 2`.
* Exercise 22.19: rational preferences have a utility representation for countable
  (`exercise_22_19`) and finite (`exercise_22_19_finite`) `P`; as printed (for every `P`) it is
  false (`exercise_22_19_printed_false`, the lexicographic order on the unit square).
  `socialChoice_rational_of_represents`: the converse direction used on p. 977.
-/

namespace Acemoglu.PoliticalEconomy

open Kreps.ChoicePreferenceUtility MWG.SocialChoice Finset

variable {ι X : Type*}

section UtilityRepresentation

/-- Acemoglu, Section 22.6.1, MS p. 977: a preference represented by a utility function
`U(·; αᵢ)` is reflexive, complete and transitive. -/
theorem socialChoice_rational_of_represents {u : X → ℝ} {r : X → X → Prop}
    (hu : Represents u r) : (∀ x, r x x) ∧ Rational r := by
  refine ⟨fun x => (hu x x).2 le_rfl, fun x y => ?_, fun x y z hxy hyz => ?_⟩
  · rcases le_total (u y) (u x) with h | h
    · exact Or.inl ((hu x y).2 h)
    · exact Or.inr ((hu y x).2 h)
  · exact (hu x z).2 (((hu y z).1 hyz).trans ((hu x y).1 hxy))

/-- **Exercise 22.19** (Acemoglu, MS p. 1015), corrected: a reflexive, complete and transitive
preference on a countable set of policies has a real-valued utility representation (Kreps,
Proposition 1.11). -/
theorem exercise_22_19 [Countable X] {r : X → X → Prop} (hr : Rational r) :
    ∃ u : X → ℝ, Represents u r :=
  proposition_1_11 hr

/-- **Exercise 22.19** (Acemoglu, MS p. 1015), the finite case used in Section 22.6.2 (`P`
finite): the number of policies no better than `p` represents the preference (Kreps,
Proposition 1.8). -/
theorem exercise_22_19_finite [Finite X] {r : X → X → Prop} (hr : Rational r) :
    Represents (FiniteUtility r) r :=
  proposition_1_8 hr

/-- **Exercise 22.19** (Acemoglu, MS p. 1015) as printed is false: the lexicographic order on
the unit square is reflexive, complete and transitive but has no real-valued utility
representation (Kreps, Problem 1.10). -/
theorem exercise_22_19_printed_false :
    ¬∀ (Y : Type) (r : Y → Y → Prop), (∀ y, r y y) → Complete r → TransitivePref r →
      ∃ u : Y → ℝ, Represents u r := by
  intro h
  have hr := lexicographic_rational
  exact lexicographic_not_representable
    (h _ LexicographicPreference (complete_refl hr.1) hr.1 hr.2)

end UtilityRepresentation

section ArrowDefinitions

/-- Acemoglu, Section 22.6.2, MS p. 978: `φ : 𝓡^H → 𝓘` is a social ordering: for every profile
of weak orders it gives a reflexive and complete (not necessarily transitive) relation. -/
def arrow_IsSocialOrdering (φ : Profile ι X → X → X → Prop) : Prop :=
  ∀ ρ ∈ RationalProfiles ι X, (∀ p, φ ρ p p) ∧ Complete (φ ρ)

/-- Acemoglu, Theorem 22.1, MS p. 979: the social ordering `φ` is transitive. -/
def arrow_Transitive (φ : Profile ι X → X → X → Prop) : Prop :=
  ∀ ρ ∈ RationalProfiles ι X, TransitivePref (φ ρ)

/-- Acemoglu, Section 22.6.2, MS p. 978: `φ` is weakly Paretian: unanimous strict preference
for `p` over `p'` makes `p` socially strictly preferred. -/
def arrow_WeaklyParetian (φ : Profile ι X → X → X → Prop) : Prop :=
  ∀ ρ ∈ RationalProfiles ι X, ∀ p p', (∀ i, Strict (ρ i) p p') → Strict (φ ρ) p p'

/-- Acemoglu, Section 22.6.2, MS p. 978: given `ρ`, the set `D` is decisive between `p` and
`p'`: if all of `D` weakly prefer `p` and some member strictly prefers it, society strictly
prefers `p`. -/
def arrow_DecisiveBetween (φ : Profile ι X → X → X → Prop) (ρ : Profile ι X) (D : Set ι)
    (p p' : X) : Prop :=
  (∀ i ∈ D, ρ i p p') → (∃ i ∈ D, Strict (ρ i) p p') → Strict (φ ρ) p p'

/-- Acemoglu, Section 22.6.2, MS p. 978: `D` is dictatorial between `p` and `p'`: decisive
between them for every profile. -/
def arrow_DictatorialBetween (φ : Profile ι X → X → X → Prop) (D : Set ι) (p p' : X) :
    Prop :=
  ∀ ρ ∈ RationalProfiles ι X, arrow_DecisiveBetween φ ρ D p p'

/-- Acemoglu, Section 22.6.2, MS p. 978: `D` is dictatorial (between every pair). -/
def arrow_IsDictatorialSet (φ : Profile ι X → X → X → Prop) (D : Set ι) : Prop :=
  ∀ p p', arrow_DictatorialBetween φ D p p'

/-- Acemoglu, Section 22.6.2, MS p. 978: `φ` is dictatorial: some singleton is dictatorial;
its element is a dictator. -/
def arrow_Dictatorial (φ : Profile ι X → X → X → Prop) : Prop :=
  ∃ h, arrow_IsDictatorialSet φ {h}

/-- Acemoglu, Section 22.6.2, MS p. 978: independence from irrelevant alternatives:
`ρ|{p,p'} = ρ'|{p,p'}` implies `φ(ρ)|{p,p'} = φ(ρ')|{p,p'}`. -/
def arrow_IIA (φ : Profile ι X → X → X → Prop) : Prop :=
  ∀ ρ ∈ RationalProfiles ι X, ∀ ρ' ∈ RationalProfiles ι X, ∀ p p',
    (∀ i, restrictPair (ρ i) p p' = restrictPair (ρ' i) p p') →
      restrictPair (φ ρ) p p' = restrictPair (φ ρ') p p'

/-- Acemoglu, proof of Theorem 22.1, Step 1, MS p. 979: `J` is strongly decisive between `p₁`
and `p₂`: whenever all of `J` strictly prefer `p₁` and all others strictly prefer `p₂`,
society strictly prefers `p₁`. -/
def arrow_StronglyDecisiveBetween (φ : Profile ι X → X → X → Prop) (J : Set ι) (p₁ p₂ : X) :
    Prop :=
  ∀ ρ ∈ RationalProfiles ι X, (∀ i ∈ J, Strict (ρ i) p₁ p₂) → (∀ j ∉ J, Strict (ρ j) p₂ p₁) →
    Strict (φ ρ) p₁ p₂

/-- A transitive social ordering is exactly a social welfare functional on `𝓡^H` in the
sense of MWG Definition 21.C.1. -/
theorem arrow_isSWF_iff (φ : Profile ι X → X → X → Prop) :
    (arrow_IsSocialOrdering φ ∧ arrow_Transitive φ) ↔ IsSWF (RationalProfiles ι X) φ := by
  constructor
  · rintro ⟨h1, h2⟩ ρ hρ
    exact ⟨(h1 ρ hρ).2, h2 ρ hρ⟩
  · intro h
    exact ⟨fun ρ hρ => ⟨complete_refl (h ρ hρ).1, (h ρ hρ).1⟩, fun ρ hρ => (h ρ hρ).2⟩

/-- Weakly Paretian is MWG's Pareto property on `𝓡^H`. -/
theorem arrow_weaklyParetian_iff (φ : Profile ι X → X → X → Prop) :
    arrow_WeaklyParetian φ ↔ Paretian (RationalProfiles ι X) φ :=
  Iff.rfl

/-- Strong decisiveness is MWG's decisiveness (Definition 21.C.4(i)) on `𝓡^H`. -/
theorem arrow_stronglyDecisive_iff (φ : Profile ι X → X → X → Prop) (J : Set ι) (p₁ p₂ : X) :
    arrow_StronglyDecisiveBetween φ J p₁ p₂ ↔ DecisiveFor (RationalProfiles ι X) φ J p₁ p₂ :=
  Iff.rfl

/-- For a social ordering, the book's restriction form of independence from irrelevant
alternatives is MWG's pairwise independence (MWG footnote 7); transitivity is not needed. -/
theorem arrow_IIA_iff {φ : Profile ι X → X → X → Prop} (hφ : arrow_IsSocialOrdering φ) :
    arrow_IIA φ ↔ PairwiseIndependent (RationalProfiles ι X) φ := by
  have hrefl : ∀ ρ ∈ RationalProfiles ι X, ∀ i a, ρ i a a := fun ρ hρ i a =>
    complete_refl (hρ i).1 a
  constructor
  · intro hI ρ hρ ρ' hρ' x y hag
    refine (restrictPair_eq_iff (hφ ρ hρ).1 (hφ ρ' hρ').1 x y).1 (hI ρ hρ ρ' hρ' x y ?_)
    exact fun i => (restrictPair_eq_iff (hrefl ρ hρ i) (hrefl ρ' hρ' i) x y).2 (hag i)
  · intro hI ρ hρ ρ' hρ' x y h
    refine (restrictPair_eq_iff (hφ ρ hρ).1 (hφ ρ' hρ').1 x y).2 (hI ρ hρ ρ' hρ' x y ?_)
    exact fun i => (restrictPair_eq_iff (hrefl ρ hρ i) (hrefl ρ' hρ' i) x y).1 (h i)

/-- A singleton `{h}` is dictatorial exactly when `h` is a dictator in MWG's sense: every
strict preference of `h` is a strict social preference. -/
theorem arrow_isDictatorialSet_singleton_iff (φ : Profile ι X → X → X → Prop) (h : ι) :
    arrow_IsDictatorialSet φ {h} ↔ IsDictator (RationalProfiles ι X) φ h := by
  constructor
  · intro hd ρ hρ p p' hs
    exact hd p p' ρ hρ (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; exact hs.1) ⟨h, rfl, hs⟩
  · rintro hd p p' ρ hρ - ⟨i, hi, hs⟩
    rw [Set.mem_singleton_iff.1 hi] at hs
    exact hd ρ hρ p p' hs

/-- The book's dictatorship is MWG's (Proposition 21.C.1). -/
theorem arrow_dictatorial_iff (φ : Profile ι X → X → X → Prop) :
    arrow_Dictatorial φ ↔ Dictatorial (RationalProfiles ι X) φ := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, (arrow_isDictatorialSet_singleton_iff φ h).1 hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, (arrow_isDictatorialSet_singleton_iff φ h).2 hh⟩

end ArrowDefinitions

section ArrowTheorem

/-- **Theorem 22.1, proof, Step 1** (Acemoglu, MS p. 979), corrected conclusion: a set `J`
strongly decisive between one pair `p₁ ≠ p₂` is strongly decisive between every pair of
distinct policies, and for every profile, a strict preference shared by all members of `J`
is a strict social preference (MWG, Steps 3 and 9). The book's conclusion "`J` is
dictatorial" in its weak sense of decisiveness fails for `|J| ≥ 2`
(`theorem_22_1_step_1_printed_false`); the book's last line "`p₄ ≻ᵢ p₃` for all `i ∈ J`" means
`p₄ ≻_S p₃`. -/
theorem theorem_22_1_step_1 (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {φ : Profile ι X → X → X → Prop} (hφ : arrow_IsSocialOrdering φ)
    (ht : arrow_Transitive φ) (hP : arrow_WeaklyParetian φ) (hI : arrow_IIA φ) {J : Set ι}
    {p₁ p₂ : X} (h12 : p₁ ≠ p₂) (hJ : arrow_StronglyDecisiveBetween φ J p₁ p₂) :
    (∀ p p', p ≠ p' → arrow_StronglyDecisiveBetween φ J p p') ∧
      ∀ ρ ∈ RationalProfiles ι X, ∀ p p', p ≠ p' → (∀ i ∈ J, Strict (ρ i) p p') →
        Strict (φ ρ) p p' := by
  have hF : IsSWF (RationalProfiles ι X) φ := (arrow_isSWF_iff φ).1 ⟨hφ, ht⟩
  have hI' := (arrow_IIA_iff hφ).1 hI
  have hA : StandardDomain (RationalProfiles ι X) := Or.inl rfl
  have hD := arrow_step_3 hX hA hF hP hI' h12 hJ
  refine ⟨fun p p' hpp' => hD p p' hpp', fun ρ hρ p p' hpp' hall => ?_⟩
  exact arrow_step_9 hX hA hF hP hI' hD hpp' ρ hρ hall

/-- **Theorem 22.1, proof, Step 2** (Acemoglu, MS pp. 979–980): with finitely many individuals,
some singleton `{h}` is strongly decisive between every pair of distinct policies (MWG, Steps
5–8: the minimal strongly decisive set is a singleton). -/
theorem theorem_22_1_step_2 [Finite ι] (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {φ : Profile ι X → X → X → Prop} (hφ : arrow_IsSocialOrdering φ)
    (ht : arrow_Transitive φ) (hP : arrow_WeaklyParetian φ) (hI : arrow_IIA φ) :
    ∃ h, ∀ p p', p ≠ p' → arrow_StronglyDecisiveBetween φ {h} p p' := by
  have hF : IsSWF (RationalProfiles ι X) φ := (arrow_isSWF_iff φ).1 ⟨hφ, ht⟩
  obtain ⟨h, hh⟩ := arrow_step_8 hX (Or.inl rfl) hF hP ((arrow_IIA_iff hφ).1 hI)
  exact ⟨h, fun p p' hpp' => hh p p' hpp'⟩

/-- **Theorem 22.1 (Arrow's (Im)Possibility Theorem)** (Acemoglu, MS p. 979), with the
hypotheses it needs: finitely many individuals (Section 22.6.1) and at least three policies
(missing in the book). A transitive, weakly Paretian social ordering satisfying independence
from irrelevant alternatives is dictatorial. Proof: MWG Proposition 21.C.1. -/
theorem theorem_22_1 [Finite ι] (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {φ : Profile ι X → X → X → Prop} (hφ : arrow_IsSocialOrdering φ)
    (ht : arrow_Transitive φ) (hP : arrow_WeaklyParetian φ) (hI : arrow_IIA φ) :
    arrow_Dictatorial φ := by
  have hF : IsSWF (RationalProfiles ι X) φ := (arrow_isSWF_iff φ).1 ⟨hφ, ht⟩
  exact (arrow_dictatorial_iff φ).2
    (proposition_21_C_1 hX (Or.inl rfl) hF hP ((arrow_IIA_iff hφ).1 hI))

/-- **Theorem 22.1**, the dictatorial ordering of p. 978 (`φ(ρ) = R_h`) satisfies all the
hypotheses (non-vacuity), here with two individuals and three policies. -/
theorem theorem_22_1_nonvacuous :
    arrow_IsSocialOrdering (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) ∧
      arrow_Transitive (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) ∧
      arrow_WeaklyParetian (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) ∧
      arrow_IIA (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) ∧
      arrow_Dictatorial (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := dictatorSWF_spec (ι := Fin 2) (X := Fin 3) (Or.inl rfl) 0
  have hS := (arrow_isSWF_iff _).2 h1
  exact ⟨hS.1, hS.2, h2, (arrow_IIA_iff hS.1).2 h3, (arrow_dictatorial_iff _).2 ⟨0, h4⟩⟩

/-- **Theorem 22.1** as printed (no lower bound on the number of policies) is false: with
three individuals and two policies, pairwise majority voting is a transitive, weakly Paretian
social ordering satisfying independence from irrelevant alternatives, and it is not
dictatorial (MWG Exercise 21.C.2(a)). -/
theorem theorem_22_1_printed_false :
    ¬∀ φ : Profile (Fin 3) (Fin 2) → Fin 2 → Fin 2 → Prop, arrow_IsSocialOrdering φ →
      arrow_Transitive φ → arrow_WeaklyParetian φ → arrow_IIA φ → arrow_Dictatorial φ := by
  intro h
  obtain ⟨-, hS, hP, hI, hnd⟩ := exercise_21_C_2a
  have hS' := (arrow_isSWF_iff _).2 hS
  exact hnd ((arrow_dictatorial_iff _).1 (h _ hS'.1 hS'.2 hP ((arrow_IIA_iff hS'.1).2 hI)))

/-- The ultrafilter social ordering: `p` is socially at least as good as `p'` when the set of
individuals with `p ≿ᵢ p'` belongs to a free ultrafilter (the hyperfilter) on `ℕ`. -/
def arrow_ultrafilterRule (ρ : Profile ℕ X) (p p' : X) : Prop :=
  {i | ρ i p p'} ∈ Filter.hyperfilter ℕ

/-- **Theorem 22.1** needs a finite society (assumed in Section 22.6.1, MS p. 976): with
infinitely many individuals and three policies, the ultrafilter rule is a transitive, weakly
Paretian social ordering satisfying independence from irrelevant alternatives, and it is not
dictatorial. -/
theorem theorem_22_1_infinite_society :
    arrow_IsSocialOrdering (arrow_ultrafilterRule (X := Fin 3)) ∧
      arrow_Transitive (arrow_ultrafilterRule (X := Fin 3)) ∧
      arrow_WeaklyParetian (arrow_ultrafilterRule (X := Fin 3)) ∧
      arrow_IIA (arrow_ultrafilterRule (X := Fin 3)) ∧
      ¬arrow_Dictatorial (arrow_ultrafilterRule (X := Fin 3)) := by
  have hcompl : ∀ ρ ∈ RationalProfiles ℕ (Fin 3), Complete (arrow_ultrafilterRule ρ) := by
    intro ρ hρ p p'
    rcases (Filter.hyperfilter ℕ).mem_or_compl_mem {i | ρ i p p'} with h | h
    · exact Or.inl h
    · refine Or.inr (Filter.mem_of_superset h fun i hi => ?_)
      rcases (hρ i).1 p p' with h' | h'
      · exact absurd h' hi
      · exact h'
  have htr : ∀ ρ ∈ RationalProfiles ℕ (Fin 3), TransitivePref (arrow_ultrafilterRule ρ) :=
    fun ρ hρ p q r hpq hqr =>
      Filter.mem_of_superset (Filter.inter_mem hpq hqr) fun i hi => (hρ i).2 p q r hi.1 hi.2
  have hS : IsSWF (RationalProfiles ℕ (Fin 3)) arrow_ultrafilterRule :=
    fun ρ hρ => ⟨hcompl ρ hρ, htr ρ hρ⟩
  have hS' := (arrow_isSWF_iff _).2 hS
  refine ⟨hS'.1, hS'.2, ?_, ?_, ?_⟩
  · intro ρ _ p p' hall
    refine ⟨Filter.univ_mem' fun i => (hall i).1, fun h => ?_⟩
    have : {i | ρ i p' p} = (∅ : Set ℕ) := Set.eq_empty_of_forall_notMem fun i hi => (hall i).2 hi
    rw [arrow_ultrafilterRule, this] at h
    exact (Filter.hyperfilter ℕ).neBot.ne (Filter.empty_mem_iff_bot.1 h)
  · refine (arrow_IIA_iff hS'.1).2 fun ρ _ ρ' _ p p' hag => ?_
    have e1 : {i | ρ i p p'} = {i | ρ' i p p'} := Set.ext fun i => (hag i).1
    have e2 : {i | ρ i p' p} = {i | ρ' i p' p} := Set.ext fun i => (hag i).2
    exact ⟨by rw [arrow_ultrafilterRule, arrow_ultrafilterRule, e1],
      by rw [arrow_ultrafilterRule, arrow_ultrafilterRule, e2]⟩
  · rintro ⟨h, hh⟩
    classical
    let ρ : Profile ℕ (Fin 3) := fun i => natPref (if i = h then ![1, 0, 0] else ![0, 1, 0])
    have hρ : ρ ∈ RationalProfiles ℕ (Fin 3) := fun i => natPref_rational _
    have hs : Strict (ρ h) 0 1 := by simp [ρ, natPref_strict_iff]
    have hsoc := hh 0 1 ρ hρ (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; exact hs.1)
      ⟨h, rfl, hs⟩
    have hset : {i | ρ i 0 1} = {h} := by
      ext i
      by_cases hi : i = h
      · subst hi
        simp [ρ, natPref]
      · simp [ρ, natPref, hi]
    have hmem : {i | ρ i 0 1} ∈ Filter.hyperfilter ℕ := hsoc.1
    rw [hset] at hmem
    exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton h) hmem

/-- **Theorem 22.1, proof, Step 1** (Acemoglu, MS p. 979) as printed is false: the book
concludes that a strongly decisive set `J` is "dictatorial", i.e. decisive between every pair
for every profile in the weak sense of p. 978 (all of `J` weakly prefer, one strictly). For
the dictatorship of individual `0` among two individuals, `J = H` is strongly decisive
between every pair (it is the whole society and `φ` is Paretian), but not dictatorial between
policies `0` and `1`: if individual `0` is indifferent and individual `1` strictly prefers
`0`, society is indifferent. -/
theorem theorem_22_1_step_1_printed_false :
    arrow_StronglyDecisiveBetween (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) Set.univ 0 1 ∧
      ¬arrow_DictatorialBetween (dictatorSWF (ι := Fin 2) (X := Fin 3) 0) Set.univ 0 1 := by
  refine ⟨fun ρ _ hJ _ => hJ 0 (Set.mem_univ 0), fun h => ?_⟩
  let ρ : Profile (Fin 2) (Fin 3) := fun i => natPref (![![0, 0, 0], ![1, 0, 0]] i)
  have hρ : ρ ∈ RationalProfiles (Fin 2) (Fin 3) := fun i => natPref_rational _
  have hs := h ρ hρ (fun i _ => by fin_cases i <;> simp [ρ, natPref])
    ⟨1, Set.mem_univ 1, by simp [ρ, natPref_strict_iff]⟩
  exact hs.2 (by simp [ρ, dictatorSWF, natPref])

end ArrowTheorem

end Acemoglu.PoliticalEconomy
