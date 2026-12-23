/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicGames.RepeatedFolk

/-!
# Repeated games: Markov perfect equilibria and the prisoners' dilemma (Acemoglu, §C.3)

In a repeated game there is no payoff-relevant state: the state space `K` is a singleton
(`Unit`; the book's "`K = ∅`" is a misprint), so a Markov strategy is a map `Unit → Aᵢ`, i.e. a
history-independent action. An MPE is a Markov profile from which no player gains by any
(possibly history-dependent) deviation after any history (Definition C.2).

* `repeatedGame_markov_iff_const`: a strategy profile is Markov iff it ignores the history.
* `theorem_C_8_iff`: a Markov profile is an MPE iff its action profile is a stage Nash
  equilibrium; `theorem_C_8` (Theorem C.8): if the stage game has a unique Nash equilibrium `a*`,
  the unique MPE plays `a*` at every date.
* Example C.1, the prisoners' dilemma (`true` = cooperate; `(D, D) ↦ (0, 0)`, `(D, C) ↦ (4, −1)`,
  `(C, C) ↦ (2, 2)`): `(D, D)` is the unique stage equilibrium (`example_C_1_stage_nash`) and the
  unique MPE plays it forever (`example_C_1_mpe`); the minmax payoffs are `0`
  (`example_C_1_minmax`); the grim strategy (cooperate iff the history contains only
  `(C, C)`, `example_C_1_grim_apply`) is an SPE iff `β ≥ 1/2` (`example_C_1`); `β ≥ 1/2` is
  necessary for any SPE starting with `(C, C)` and paying `2/(1 − β)` (`example_C_1_necessary`);
  the grim profile is not Markov (`example_C_1_grim_not_markov`); `(C, C)` forever is an SPE
  outcome for `β` close to `1` by the corrected folk theorem (`example_C_1_folk`).
-/

namespace Acemoglu.DynamicGames

open MWG.MarketPower MWG.DynamicGames Function

section RepeatedMarkov

variable {I : Type*} [DecidableEq I] {A : I → Type*}

/-- A Markov strategy profile of the repeated game: the payoff-relevant state is the single
point of `Unit`, and each player's strategy `sᵢ : Unit → Aᵢ` is extended to histories. -/
def repeatedGame_markovProfile (s : (i : I) → Unit → A i) : OSProfile A := fun i _ => s i ()

/-- A Markov perfect equilibrium of the repeated game (Acemoglu, Definition C.2, MS p. 1182): a
Markov profile with no profitable deviation (Markov or not) after any history. -/
def repeatedGame_IsMPE (g : I → ((i : I) → A i) → ℝ) (δ : ℝ) (s : (i : I) → Unit → A i) :
    Prop :=
  IsRepeatedSPNE g δ (repeatedGame_markovProfile s)

omit [DecidableEq I] in
/-- **Markov strategies in a repeated game are the history-independent ones** (Acemoglu, MS
p. 1188): the state space is a singleton, not empty. -/
theorem repeatedGame_markov_iff_const (σ : OSProfile A) :
    (∃ s : (i : I) → Unit → A i, σ = repeatedGame_markovProfile s) ↔
      ∀ i (h h' : OSHist A), σ i h = σ i h' := by
  constructor
  · rintro ⟨s, rfl⟩ i h h'
    rfl
  · intro H
    refine ⟨fun i _ => σ i [], ?_⟩
    funext i h
    exact H i h []

omit [DecidableEq I] in
/-- The constant profile has continuation value `uᵢ(x)/(1 − β)` after every history. -/
theorem repeatedGame_markov_value {g : I → ((i : I) → A i) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hg : ∀ i x, |g i x| ≤ M) (s : (i : I) → Unit → A i) (h : OSHist A) (i : I) :
    osValue (stageU g) δ (repeatedGame_markovProfile s) h i = g i (fun j => s j ()) / (1 - δ) := by
  have h1 : (1 - δ) ≠ 0 := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg i (fun j => s j ()))
  refine osValue_eq_of_rec hδ0 hδ1 (stageU_bound hg) _ i
    (fun _ => g i (fun j => s j ()) / (1 - δ)) (B := M / (1 - δ)) (fun _ => ?_) (fun _ => ?_) h
  · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - δ)]
    exact div_le_div_of_nonneg_right (hg i _) (by linarith)
  · have e : osPlay (repeatedGame_markovProfile s) ‹OSHist A› = fun j => s j () := rfl
    simp only [stageU, e]
    field_simp
    ring

/-- **Theorem C.8, characterisation** (Acemoglu, MS p. 1188): a Markov profile of the repeated
game is an MPE iff the action profile it plays is a Nash equilibrium of the stage game. -/
theorem theorem_C_8_iff {g : I → ((i : I) → A i) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hg : ∀ i x, |g i x| ≤ M) (s : (i : I) → Unit → A i) :
    repeatedGame_IsMPE g δ s ↔ IsStageNash g (fun j => s j ()) := by
  have h1 : (0 : ℝ) < 1 - δ := by linarith
  constructor
  · intro H i c
    have := (oneShot_deviation_principle_discounted_iff hδ0 hδ1 (stageU_bound hg) _).1 H i [] c
    rw [repeatedGame_markov_value hδ0 hδ1 hg, repeatedGame_markov_value hδ0 hδ1 hg] at this
    simp only [stageU] at this
    have e : g i (fun j => s j ()) / (1 - δ) =
        g i (fun j => s j ()) + δ * (g i (fun j => s j ()) / (1 - δ)) := by
      field_simp; ring
    have hx : update (osPlay (repeatedGame_markovProfile s) []) i c =
        update (fun j => s j ()) i c := rfl
    rw [hx] at this
    linarith
  · intro H
    have := stage_nash_spne hδ0 hδ1 hg H
    have e : nashReversion (fun _ => fun j => s j ()) (fun j => s j ()) =
        repeatedGame_markovProfile s := by
      funext i h
      simp only [nashReversion, repeatedGame_markovProfile]
      split_ifs <;> rfl
    rw [e] at this
    exact this

/-- **Theorem C.8** (Unique MPE in repeated games; Acemoglu, MS p. 1188). If `a*` is the unique
Nash equilibrium of the stage game, then playing `a*` at every date is an MPE and every MPE does
so. -/
theorem theorem_C_8 {g : I → ((i : I) → A i) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hg : ∀ i x, |g i x| ≤ M) {aStar : (i : I) → A i} (hNE : IsStageNash g aStar)
    (huniq : ∀ x, IsStageNash g x → x = aStar) :
    repeatedGame_IsMPE g δ (fun i _ => aStar i) ∧
      ∀ s, repeatedGame_IsMPE g δ s → ∀ i, s i () = aStar i := by
  refine ⟨(theorem_C_8_iff hδ0 hδ1 hg _).2 hNE, fun s hs i => ?_⟩
  have := huniq _ ((theorem_C_8_iff hδ0 hδ1 hg s).1 hs)
  exact congrFun this i

end RepeatedMarkov

section PrisonersDilemma

/-- The prisoners' dilemma payoff of a player choosing `own` against `other` (`true` = C):
`(D, D) ↦ 0`, `(D, C) ↦ 4`, `(C, D) ↦ −1`, `(C, C) ↦ 2` (Acemoglu, Example C.1, MS p. 1188). -/
def prisonersDilemma_pay (own other : Bool) : ℝ :=
  if own then (if other then 2 else -1) else (if other then 4 else 0)

/-- The prisoners' dilemma stage game. -/
def prisonersDilemma_stage (i : Fin 2) (x : Fin 2 → Bool) : ℝ :=
  prisonersDilemma_pay (x i) (x (1 - i))

theorem prisonersDilemma_bound (i : Fin 2) (x : Fin 2 → Bool) :
    |prisonersDilemma_stage i x| ≤ 4 := by
  unfold prisonersDilemma_stage prisonersDilemma_pay
  split_ifs <;> norm_num

/-- Mutual cooperation and mutual defection. -/
def prisonersDilemma_CC : Fin 2 → Bool := fun _ => true

def prisonersDilemma_DD : Fin 2 → Bool := fun _ => false

theorem prisonersDilemma_update (i : Fin 2) (x : Fin 2 → Bool) (c : Bool) :
    prisonersDilemma_stage i (update x i c) = prisonersDilemma_pay c (x (1 - i)) := by
  have h : (1 - i) ≠ i := by fin_cases i <;> decide
  simp [prisonersDilemma_stage, update_of_ne h]

/-- Defection is strictly dominant. -/
theorem prisonersDilemma_dominant (c other : Bool) (hc : c = true) :
    prisonersDilemma_pay c other < prisonersDilemma_pay false other := by
  subst hc; cases other <;> norm_num [prisonersDilemma_pay]

/-- **Example C.1: the stage game has the unique equilibrium `(D, D)`** (Acemoglu, MS p. 1188). -/
theorem example_C_1_stage_nash (x : Fin 2 → Bool) :
    IsStageNash prisonersDilemma_stage x ↔ x = prisonersDilemma_DD := by
  constructor
  · intro H
    funext i
    by_contra hx
    have hxi : x i = true := by simpa [prisonersDilemma_DD] using hx
    have h1 := H i false
    rw [prisonersDilemma_update] at h1
    have h2 := prisonersDilemma_dominant (x i) (x (1 - i)) hxi
    have : prisonersDilemma_stage i x = prisonersDilemma_pay (x i) (x (1 - i)) := rfl
    linarith
  · rintro rfl i c
    rw [prisonersDilemma_update]
    cases c <;> norm_num [prisonersDilemma_pay, prisonersDilemma_stage, prisonersDilemma_DD]

/-- **Example C.1: the unique MPE is `(D, D)` at every date** (Acemoglu, MS p. 1188;
Theorem C.8). -/
theorem example_C_1_mpe {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    repeatedGame_IsMPE prisonersDilemma_stage δ (fun i _ => prisonersDilemma_DD i) ∧
      ∀ s, repeatedGame_IsMPE prisonersDilemma_stage δ s → ∀ i, s i () = false :=
  theorem_C_8 hδ0 hδ1 prisonersDilemma_bound ((example_C_1_stage_nash _).2 rfl)
    (fun x hx => (example_C_1_stage_nash x).1 hx)

/-- **Example C.1: the minmax payoffs are `0`** (Acemoglu, MS p. 1188): a defecting rival holds a
player to `max(0, −1) = 0`, and no rival action holds her below `0`. -/
theorem example_C_1_minmax (i : Fin 2) : minimaxValue prisonersDilemma_stage i = 0 := by
  apply le_antisymm
  · have hbdd : BddBelow (Set.range fun x : Fin 2 → Bool =>
        bestReplyValue prisonersDilemma_stage i x) :=
      ⟨-4, fun _ ⟨x, hx⟩ => hx ▸ bestReplyValue_ge prisonersDilemma_bound i x⟩
    refine (ciInf_le hbdd prisonersDilemma_DD).trans (ciSup_le fun c => ?_)
    rw [prisonersDilemma_update]
    cases c <;> norm_num [prisonersDilemma_pay, prisonersDilemma_DD]
  · refine le_ciInf fun x => ?_
    have := le_bestReplyValue prisonersDilemma_bound i x false
    rw [prisonersDilemma_update] at this
    refine le_trans ?_ this
    cases x (1 - i) <;> norm_num [prisonersDilemma_pay]

/-- The grim strategy profile: cooperate as long as only `(C, C)` has been played, defect
forever after anything else (MWG's Nash reversion to `(D, D)`). -/
noncomputable def prisonersDilemma_grim : OSProfile fun _ : Fin 2 => Bool :=
  nashReversion (fun _ => prisonersDilemma_CC) prisonersDilemma_DD

theorem prisonersDilemma_pathHist_const (n : ℕ) :
    pathHist (fun _ => prisonersDilemma_CC) n = List.replicate n prisonersDilemma_CC := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pathHist, ih, List.replicate_succ]

/-- **The grim strategy of Example C.1** (Acemoglu, MS p. 1189): play C iff the history contains
only `(C, C)`. -/
theorem example_C_1_grim_apply (i : Fin 2) (h : OSHist fun _ : Fin 2 => Bool) :
    prisonersDilemma_grim i h = true ↔ ∀ y ∈ h, y = prisonersDilemma_CC := by
  classical
  unfold prisonersDilemma_grim nashReversion
  rw [prisonersDilemma_pathHist_const]
  split_ifs with hh
  · simp only [prisonersDilemma_CC, true_iff]
    exact (List.eq_replicate_iff.1 hh).2
  · simp only [prisonersDilemma_DD, Bool.false_eq_true, false_iff]
    intro H
    exact hh (List.eq_replicate_iff.2 ⟨rfl, H⟩)

theorem prisonersDilemma_deviate (i : Fin 2) :
    prisonersDilemma_stage i (update prisonersDilemma_CC i false) = 4 := by
  rw [prisonersDilemma_update]; norm_num [prisonersDilemma_pay, prisonersDilemma_CC]

/-- **Example C.1: grim trigger supports cooperation iff `β ≥ 1/2`** (Acemoglu, MS
pp. 1188-1189). Cooperation pays `2/(1 − β)`, the best deviation `4` now and `0` forever
after; the grim profile is a subgame perfect equilibrium iff `4 ≤ 2/(1 − β)`, i.e. `β ≥ 1/2`. -/
theorem example_C_1 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedSPNE prisonersDilemma_stage δ prisonersDilemma_grim ↔ 1 / 2 ≤ δ := by
  have h1 : (0 : ℝ) < 1 - δ := by linarith
  unfold prisonersDilemma_grim
  rw [nashReversion_spne_iff hδ0 hδ1 prisonersDilemma_bound _
    ((example_C_1_stage_nash _).2 rfl)]
  have hDD : ∀ i, prisonersDilemma_stage i prisonersDilemma_DD = 0 := by
    intro i; simp [prisonersDilemma_stage, prisonersDilemma_DD, prisonersDilemma_pay]
  have hCC : ∀ i, prisonersDilemma_stage i prisonersDilemma_CC = 2 := by
    intro i; simp [prisonersDilemma_stage, prisonersDilemma_CC, prisonersDilemma_pay]
  simp only [pathValue_const _ hδ0 hδ1, hDD, hCC, zero_div, mul_zero, add_zero]
  constructor
  · intro H
    have := H 0 0 false (by simp [prisonersDilemma_CC])
    rw [prisonersDilemma_deviate, le_div_iff₀ h1] at this
    linarith
  · intro hδ t i c hc
    have hcf : c = false := by simpa [prisonersDilemma_CC] using hc
    subst hcf
    rw [prisonersDilemma_deviate, le_div_iff₀ h1]
    linarith

/-- **Example C.1: `β ≥ 1/2` is necessary** (Acemoglu, MS p. 1188): in any SPE that starts with
`(C, C)` and gives player `0` the payoff `2/(1 − β)` of cooperating forever, `β ≥ 1/2`, since a
deviation earns `4` today and a continuation of at least the minmax value `0`. -/
theorem example_C_1_necessary {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : OSProfile fun _ : Fin 2 => Bool} (hσ : IsRepeatedSPNE prisonersDilemma_stage δ σ)
    (hstart : osPlay σ [] = prisonersDilemma_CC)
    (hval : (1 - δ) * osValue (stageU prisonersDilemma_stage) δ σ [] 0 = 2) : 1 / 2 ≤ δ := by
  have h1 : (0 : ℝ) < 1 - δ := by linarith
  have hos := (oneShot_deviation_principle_discounted_iff hδ0 hδ1
    (stageU_bound prisonersDilemma_bound) σ).1 hσ 0 [] false
  rw [hstart] at hos
  simp only [stageU, prisonersDilemma_deviate] at hos
  have hmin := minimax_le_spne_value hδ0 hδ1 prisonersDilemma_bound hσ 0
    [update prisonersDilemma_CC 0 false]
  rw [example_C_1_minmax] at hmin
  have hcont : 0 ≤ osValue (stageU prisonersDilemma_stage) δ σ
      [update prisonersDilemma_CC 0 false] 0 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have : 4 * (1 - δ) ≤ 2 := by nlinarith
  linarith

/-- **Example C.1: the grim profile is not Markov** (Acemoglu, MS p. 1189): it conditions on
whether anyone has defected, which is not payoff relevant. -/
theorem example_C_1_grim_not_markov (s : (i : Fin 2) → Unit → Bool) :
    prisonersDilemma_grim ≠ repeatedGame_markovProfile s := by
  intro H
  have h1 : prisonersDilemma_grim 0 [] = true := (example_C_1_grim_apply 0 []).2 (by simp)
  have h2 : prisonersDilemma_grim 0 [prisonersDilemma_DD] = false := by
    have := (example_C_1_grim_apply 0 [prisonersDilemma_DD]).not.2 (by
      intro H'
      have := congrFun (H' prisonersDilemma_DD (by simp)) 0
      simp [prisonersDilemma_DD, prisonersDilemma_CC] at this)
    simpa using this
  rw [H] at h1 h2
  simp only [repeatedGame_markovProfile] at h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- **Example C.1 and the corrected folk theorem** (Acemoglu, MS p. 1188): since `(C, C)` pays
`2 > 0 = mᵢ` to both players, `theorem_C_7` gives an SPE with `(C, C)` forever for all `β`
close to `1` (a non-vacuous instance of the two-player folk theorem). -/
theorem example_C_1_folk :
    ∃ (b : Fin 2 → Bool) (L : ℕ), ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 →
      IsRepeatedSPNE prisonersDilemma_stage δ (folk_fmProfile L prisonersDilemma_CC b) ∧
      ∀ i, (1 - δ) * osValue (stageU prisonersDilemma_stage) δ
        (folk_fmProfile L prisonersDilemma_CC b) [] i = 2 := by
  have hatt : ∀ i, ∃ y : Fin 2 → Bool, bestReplyValue prisonersDilemma_stage i y =
      minimaxValue prisonersDilemma_stage i := by
    intro i
    refine ⟨prisonersDilemma_DD, ?_⟩
    rw [example_C_1_minmax]
    apply le_antisymm
    · refine ciSup_le fun c => ?_
      rw [prisonersDilemma_update]
      cases c <;> norm_num [prisonersDilemma_pay, prisonersDilemma_DD]
    · have := le_bestReplyValue prisonersDilemma_bound i prisonersDilemma_DD false
      rw [prisonersDilemma_update] at this
      simpa [prisonersDilemma_pay, prisonersDilemma_DD] using this
  have hCC : ∀ i, prisonersDilemma_stage i prisonersDilemma_CC = 2 := by
    intro i; simp [prisonersDilemma_stage, prisonersDilemma_CC, prisonersDilemma_pay]
  obtain ⟨b, L, δ₀, hδ₀, H⟩ := theorem_C_7 prisonersDilemma_bound hatt
    (a := prisonersDilemma_CC) (fun i => by rw [example_C_1_minmax, hCC]; norm_num)
  refine ⟨b, L, δ₀, hδ₀, fun δ hδ hδ1 => ⟨(H δ hδ hδ1).1, fun i => ?_⟩⟩
  rw [(H δ hδ hδ1).2 i, hCC]

/-- **Example C.1 and Nash reversion** (Acemoglu, MS p. 1188): `(C, C)` pays `2 > 0`, the
payoff of the stage equilibrium `(D, D)`, so `theorem_C_7_nash_reversion` applies: the grim
profile supports `(C, C)` forever for all `β` close to `1` (an instance of the Nash-reversion
folk theorem; `example_C_1` gives the exact threshold `1/2`). -/
theorem example_C_1_nash_reversion :
    ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → δ < 1 →
      IsRepeatedSPNE prisonersDilemma_stage δ prisonersDilemma_grim ∧
      ∀ i, (1 - δ) * osValue (stageU prisonersDilemma_stage) δ prisonersDilemma_grim [] i = 2 := by
  have hCC : ∀ i, prisonersDilemma_stage i prisonersDilemma_CC = 2 := by
    intro i; simp [prisonersDilemma_stage, prisonersDilemma_CC, prisonersDilemma_pay]
  have hDD : ∀ i, prisonersDilemma_stage i prisonersDilemma_DD = 0 := by
    intro i; simp [prisonersDilemma_stage, prisonersDilemma_DD, prisonersDilemma_pay]
  obtain ⟨δ₀, hδ₀, H⟩ := theorem_C_7_nash_reversion prisonersDilemma_bound
    ((example_C_1_stage_nash _).2 rfl) (a := prisonersDilemma_CC)
    (fun i => by rw [hCC, hDD]; norm_num)
  refine ⟨δ₀, hδ₀, fun δ hδ hδ1 => ⟨(H δ hδ hδ1).1, fun i => ?_⟩⟩
  rw [prisonersDilemma_grim, (H δ hδ hδ1).2 i, hCC]

end PrisonersDilemma

end Acemoglu.DynamicGames
