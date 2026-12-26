/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicGames.C2Punishment

/-!
# Theorem C.6 is false as printed; instances of the attainment hypotheses (Acemoglu, §C.2)

Acemoglu, *Introduction to Modern Economic Growth*, Theorems C.5 and C.6, MS pp. 1186–1187.

* `dynGame_cexGame`: two players, actions `Bool`, one state, both players' payoff is `1` if
  player `1` (the second player) plays `true` and `0` otherwise. Player `1` can always secure
  the maximal payoff `1/(1 − β)`, so in every SPE both players get `1/(1 − β)` after every
  history (`dynGame_cexGame_spe_ge`), while player `0`'s minmax payoff is `0` (player `1` playing
  `false` forever; `dynGame_cexGame_UM_nonpos`).
* `dynGame_cexGame_spe`: "always `true`" is a pure SPE for every `β`.
* `dynGame_cexGame_not_minmaxPunishment`, `theorem_C_6_printed_false`: for no `β` is there an
  SPE that punishes a deviation by player `0` with the minmax payoff, so no threshold `β̄ < 1`
  works. The game's payoff set is the diagonal, which is not full-dimensional.
* `dynGame_cexGame_UN_attained`: in this game the minimum SPE payoff `U_i^N(k)` of (C.3) is
  attained, so Theorem C.5 applies (`dynGame_cexGame_theorem_C_5`).
* `dynGame_zeroGame_UM_attained`: in a game with zero payoffs the minmax payoff is attained by an
  SPE, so the corrected Theorem C.6 applies (`dynGame_zeroGame_theorem_C_6`).
-/

namespace Acemoglu.DynamicGames

open Finset

section Marginal

variable {ι : Type} {A : ι → Type} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-- The expectation of a function of player `j`'s action is its average under `j`'s mixed
action. -/
theorem dynGame_sum_prob_marginal {x : ∀ i, A i → ℝ} (hx : ∀ i, dynGame_IsDist (x i)) (j : ι)
    (f : A j → ℝ) : ∑ a, dynGame_prob x a * f (a j) = ∑ b, x j b * f b := by
  set F : ∀ i, A i → ℝ := Function.update x j fun b => x j b * f b
  have hF : ∀ a, dynGame_prob F a = dynGame_prob x a * f (a j) := by
    intro a
    have h1 := dynGame_prob_update x j (fun b => x j b * f b) a
    have h2 := dynGame_prob_update x j (x j) a
    rw [Function.update_eq_self] at h2
    rw [h1, h2]
    ring
  simp only [← hF]
  unfold dynGame_prob
  rw [← Fintype.prod_sum F, Fintype.prod_eq_mul_prod_compl j]
  have h3 : ∏ i ∈ {j}ᶜ, ∑ b, F i b = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hij : i ≠ j := by simpa using hi
    simp only [F, Function.update_of_ne hij]
    exact (hx i).2
  rw [h3, mul_one]
  simp [F]

end Marginal

/-! ### The counterexample game -/

/-- Two players with actions `Bool` and one state; both players' payoff is `1` if player `1`
plays `true`, else `0`. -/
def dynGame_cexGame (β : ℝ) (h0 : 0 < β) (h1 : β < 1) :
    DynGame (Fin 2) (fun _ => Bool) Unit where
  u := fun _ a _ => if a 1 = true then 1 else 0
  q := fun _ _ _ => 1
  q_nonneg := fun _ _ _ => zero_le_one
  q_sum := fun _ _ => by simp
  β := β
  β_pos := h0
  β_lt_one := h1

section CexGame

variable (β : ℝ) (h0 : 0 < β) (h1 : β < 1)

/-- "Always `true`" for both players. -/
def dynGame_cexTrue : Fin 2 → dynGame_Hist (fun _ : Fin 2 => Bool) Unit → Unit → Bool :=
  fun _ _ _ => true

/-- "Always `false`" for both players. -/
def dynGame_cexFalse : Fin 2 → dynGame_Hist (fun _ : Fin 2 => Bool) Unit → Unit → Bool :=
  fun _ _ _ => false

theorem dynGame_cexGame_ex_zero {σ : dynGame_Prof (fun _ : Fin 2 => Bool) Unit}
    (hσ : dynGame_ValidProf σ) (i : Fin 2) (l : dynGame_Hist (fun _ : Fin 2 => Bool) Unit)
    (k : Unit) : dynGame_ex (dynGame_cexGame β h0 h1) σ i 0 l k = σ 1 l k true := by
  simp only [dynGame_ex, dynGame_cexGame]
  rw [dynGame_sum_prob_marginal (fun j => hσ j l k) (1 : Fin 2)
    (fun b : Bool => if b = true then (1 : ℝ) else 0)]
  simp

theorem dynGame_cexGame_ex_succ (σ : dynGame_Prof (fun _ : Fin 2 => Bool) Unit) (i : Fin 2)
    (t : ℕ) (l : dynGame_Hist (fun _ : Fin 2 => Bool) Unit) (k : Unit) :
    dynGame_ex (dynGame_cexGame β h0 h1) σ i (t + 1) l k =
      ∑ a, dynGame_prob (fun j => σ j l k) a *
        dynGame_ex (dynGame_cexGame β h0 h1) σ i t ((a, k) :: l) () := by
  simp [dynGame_ex, dynGame_cexGame]

/-- Both players have the same payoffs. -/
theorem dynGame_cexGame_U_players (σ : dynGame_Prof (fun _ : Fin 2 => Bool) Unit)
    (l : dynGame_Hist (fun _ : Fin 2 => Bool) Unit) (k : Unit) :
    dynGame_U (dynGame_cexGame β h0 h1) σ 0 l k = dynGame_U (dynGame_cexGame β h0 h1) σ 1 l k := by
  have : ∀ t l k, dynGame_ex (dynGame_cexGame β h0 h1) σ 0 t l k =
      dynGame_ex (dynGame_cexGame β h0 h1) σ 1 t l k := by
    intro t
    induction t with
    | zero => intro l k; rfl
    | succ t ih =>
        intro l k
        rw [dynGame_cexGame_ex_succ, dynGame_cexGame_ex_succ]
        simp only [ih]
  unfold dynGame_U
  simp only [this]

/-- The expected payoffs are at most `1`. -/
theorem dynGame_cexGame_ex_le_one {σ : dynGame_Prof (fun _ : Fin 2 => Bool) Unit}
    (hσ : dynGame_ValidProf σ) (i : Fin 2) (t : ℕ) :
    ∀ l k, dynGame_ex (dynGame_cexGame β h0 h1) σ i t l k ≤ 1 := by
  induction t with
  | zero =>
      intro l k
      rw [dynGame_cexGame_ex_zero β h0 h1 hσ]
      calc σ 1 l k true ≤ ∑ b, σ 1 l k b :=
            Finset.single_le_sum (fun b _ => (hσ 1 l k).1 b) (Finset.mem_univ true)
        _ = 1 := (hσ 1 l k).2
  | succ t ih =>
      intro l k
      rw [dynGame_cexGame_ex_succ]
      calc ∑ a, dynGame_prob (fun j => σ j l k) a *
            dynGame_ex (dynGame_cexGame β h0 h1) σ i t ((a, k) :: l) () ≤
            ∑ a, dynGame_prob (fun j => σ j l k) a * 1 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _ _)
              (dynGame_prob_nonneg (fun j => hσ j l k) a)
        _ = 1 := by rw [← Finset.sum_mul, dynGame_sum_prob fun j => hσ j l k, one_mul]

/-- If player `1` always plays `true` the expected payoffs are `1`; if always `false`, `0`. -/
theorem dynGame_cexGame_ex_const {σ : dynGame_Prof (fun _ : Fin 2 => Bool) Unit}
    (hσ : dynGame_ValidProf σ) (c : Bool) (hc : ∀ l k, σ 1 l k = dynGame_dirac c) (i : Fin 2)
    (t : ℕ) :
    ∀ l k, dynGame_ex (dynGame_cexGame β h0 h1) σ i t l k = if c = true then 1 else 0 := by
  induction t with
  | zero =>
      intro l k
      rw [dynGame_cexGame_ex_zero β h0 h1 hσ, hc]
      cases c <;> simp [dynGame_dirac]
  | succ t ih =>
      intro l k
      rw [dynGame_cexGame_ex_succ]
      simp only [ih]
      rw [← Finset.sum_mul, dynGame_sum_prob fun j => hσ j l k, one_mul]

theorem dynGame_cexGame_U_const {σ : dynGame_Prof (fun _ : Fin 2 => Bool) Unit}
    (hσ : dynGame_ValidProf σ) (c : Bool) (hc : ∀ l k, σ 1 l k = dynGame_dirac c) (i : Fin 2)
    (l : dynGame_Hist (fun _ : Fin 2 => Bool) Unit) (k : Unit) :
    dynGame_U (dynGame_cexGame β h0 h1) σ i l k = if c = true then (1 - β)⁻¹ else 0 := by
  unfold dynGame_U
  simp only [dynGame_cexGame_ex_const β h0 h1 hσ c hc i]
  cases c
  · simp
  · simp only [ite_true, mul_one]
    exact tsum_geometric_of_lt_one h0.le h1

theorem dynGame_cexGame_U_le {σ : dynGame_Prof (fun _ : Fin 2 => Bool) Unit}
    (hσ : dynGame_ValidProf σ) (i : Fin 2) (l : dynGame_Hist (fun _ : Fin 2 => Bool) Unit)
    (k : Unit) : dynGame_U (dynGame_cexGame β h0 h1) σ i l k ≤ (1 - β)⁻¹ := by
  unfold dynGame_U
  rw [← tsum_geometric_of_lt_one h0.le h1]
  refine (dynGame_summable (dynGame_cexGame β h0 h1) hσ i l k).tsum_le_tsum (fun t => ?_)
    (summable_geometric_of_lt_one h0.le h1)
  calc β ^ t * dynGame_ex (dynGame_cexGame β h0 h1) σ i t l k ≤ β ^ t * 1 :=
        mul_le_mul_of_nonneg_left (dynGame_cexGame_ex_le_one β h0 h1 hσ i t l k)
          (pow_nonneg h0.le t)
    _ = β ^ t := mul_one _

/-- "Always `true`" is a pure SPE, for every `β`. -/
theorem dynGame_cexGame_spe :
    definition_C_1 (dynGame_cexGame β h0 h1) (dynGame_pure dynGame_cexTrue) := by
  refine ⟨dynGame_valid_pure _, fun i l k => ⟨dynGame_valid_pure _ i, fun τ hτ => ?_⟩⟩
  rw [Function.update_eq_self, dynGame_cexGame_U_const β h0 h1 (dynGame_valid_pure _) true
    (fun _ _ => rfl)]
  exact dynGame_cexGame_U_le β h0 h1 (dynGame_validProf_update (dynGame_valid_pure _) i hτ) i l k

/-- In every SPE both players get at least `1/(1 − β)` after every history: player `1` can
always play `true`. -/
theorem dynGame_cexGame_spe_ge {σ : dynGame_Prof (fun _ : Fin 2 => Bool) Unit}
    (hσ : definition_C_1 (dynGame_cexGame β h0 h1) σ) (i : Fin 2)
    (l : dynGame_Hist (fun _ : Fin 2 => Bool) Unit) (k : Unit) :
    (1 - β)⁻¹ ≤ dynGame_U (dynGame_cexGame β h0 h1) σ i l k := by
  set τ : dynGame_Strat (fun _ : Fin 2 => Bool) Unit 1 := fun _ _ => dynGame_dirac true
  have hτ : dynGame_Valid τ := fun _ _ => dynGame_isDist_dirac true
  have h1' := dynGame_spe_le (dynGame_cexGame β h0 h1) hσ 1 l k hτ
  rw [dynGame_cexGame_U_const β h0 h1 (dynGame_validProf_update hσ.1 1 hτ) true
    (fun _ _ => by simp [τ])] at h1'
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, dynGame_cexGame_U_players]
    simpa using h1'
  · simpa using h1'

/-- Player `0`'s minmax payoff is at most `0`: player `1` plays `false` forever. -/
theorem dynGame_cexGame_UM_nonpos (k : Unit) : dynGame_UM (dynGame_cexGame β h0 h1) 0 k ≤ 0 := by
  have hv := dynGame_valid_pure (A := fun _ : Fin 2 => Bool) (K := Unit) dynGame_cexFalse
  have : Nonempty {τ : dynGame_Strat (fun _ : Fin 2 => Bool) Unit 0 // dynGame_Valid τ} :=
    ⟨⟨_, hv 0⟩⟩
  refine (dynGame_UM_le_iSup (dynGame_cexGame β h0 h1) hv 0 [] k).trans (ciSup_le fun τ => ?_)
  rw [dynGame_cexGame_U_const β h0 h1 (dynGame_validProf_update hv 0 τ.2) false
    (fun _ _ => by simp [dynGame_pure, dynGame_cexFalse])]
  simp

/-- For no `β` can the pure SPE "always `true`" be supported with minmax punishments. -/
theorem dynGame_cexGame_not_minmaxPunishment :
    ¬ dynGame_MinmaxPunishment (dynGame_cexGame β h0 h1) dynGame_cexTrue := by
  rintro ⟨σ₂, hσ₂, -, hpun⟩
  have hdev := hpun 0 [] () ![false, true] () rfl (by simp [dynGame_cexTrue])
    (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · rfl)
  have hge := dynGame_cexGame_spe_ge β h0 h1 hσ₂ 0 [(![false, true], ())] ()
  have hle := dynGame_cexGame_UM_nonpos β h0 h1 ()
  have hpos : 0 < (1 - β)⁻¹ := inv_pos.mpr (by linarith)
  linarith

/-- In this game the minimum SPE payoff `U_i^N(k) = 1/(1 − β)` of (C.3) is attained. -/
theorem dynGame_cexGame_UN_attained (i : Fin 2) (k : Unit) :
    ∃ σ h, definition_C_1 (dynGame_cexGame β h0 h1) σ ∧
      dynGame_U (dynGame_cexGame β h0 h1) σ i h k = dynGame_UN (dynGame_cexGame β h0 h1) i k := by
  refine ⟨_, [], dynGame_cexGame_spe β h0 h1, le_antisymm ?_
    (dynGame_UN_le _ (dynGame_cexGame_spe β h0 h1) i [] k)⟩
  rw [dynGame_cexGame_U_const β h0 h1 (dynGame_valid_pure _) true (fun _ _ => rfl)]
  simp only [↓reduceIte]
  refine le_csInf ⟨_, _, [], dynGame_cexGame_spe β h0 h1, rfl⟩ ?_
  rintro _ ⟨σ, h, hσ, rfl⟩
  exact dynGame_cexGame_spe_ge β h0 h1 hσ i h k

/-- Theorem C.5 applies to this game (its attainment hypothesis holds). -/
theorem dynGame_cexGame_theorem_C_5 :
    ∃ σ₂ : dynGame_Prof (fun _ : Fin 2 => Bool) Unit,
      definition_C_1 (dynGame_cexGame β h0 h1) σ₂ ∧
      ∀ i h k₀ (a : Fin 2 → Bool) k', dynGame_dev dynGame_cexTrue h = none →
        a i ≠ dynGame_cexTrue i h k₀ → (∀ j, j ≠ i → a j = dynGame_cexTrue j h k₀) →
        dynGame_U (dynGame_cexGame β h0 h1) σ₂ i ((a, k₀) :: h) k' =
          dynGame_UN (dynGame_cexGame β h0 h1) i k' := by
  obtain ⟨σ₂, h1', -, h3⟩ := theorem_C_5 (dynGame_cexGame β h0 h1) (dynGame_cexGame_spe β h0 h1)
    (dynGame_cexGame_UN_attained β h0 h1)
  exact ⟨σ₂, h1', h3⟩

end CexGame

/-- **Theorem C.6 is false as printed** (Acemoglu, MS p. 1187). In `dynGame_cexGame` the profile
"always `true`" is a pure SPE for every `β ∈ (0, 1)`, but there is no `β̄ ∈ (0, 1)` such that for
all `β ≥ β̄` it can be supported by an SPE giving a first deviator its minmax payoff `U_i^M(k)`. -/
theorem theorem_C_6_printed_false :
    (∀ β (h0 : 0 < β) (h1 : β < 1),
      definition_C_1 (dynGame_cexGame β h0 h1) (dynGame_pure dynGame_cexTrue)) ∧
    ¬ ∃ βbar ∈ Set.Ioo (0 : ℝ) 1, ∀ β (h0 : 0 < β) (h1 : β < 1), βbar ≤ β →
      dynGame_MinmaxPunishment (dynGame_cexGame β h0 h1) dynGame_cexTrue := by
  refine ⟨fun β h0 h1 => dynGame_cexGame_spe β h0 h1, ?_⟩
  rintro ⟨βbar, ⟨hb0, hb1⟩, H⟩
  have h0 : 0 < (βbar + 1) / 2 := by linarith
  have h1 : (βbar + 1) / 2 < 1 := by linarith
  exact dynGame_cexGame_not_minmaxPunishment _ h0 h1 (H _ h0 h1 (by linarith))

/-! ### A game with zero payoffs -/

/-- One player, one action, one state, zero payoffs, `β = 1/2`. -/
noncomputable def dynGame_zeroGame : DynGame Unit (fun _ => Unit) Unit where
  u := fun _ _ _ => 0
  q := fun _ _ _ => 1
  q_nonneg := fun _ _ _ => zero_le_one
  q_sum := fun _ _ => by simp
  β := 1 / 2
  β_pos := by norm_num
  β_lt_one := by norm_num

theorem dynGame_zeroGame_U (σ : dynGame_Prof (fun _ : Unit => Unit) Unit) (i : Unit)
    (l : dynGame_Hist (fun _ : Unit => Unit) Unit) (k : Unit) :
    dynGame_U dynGame_zeroGame σ i l k = 0 := by
  have : ∀ t l k, dynGame_ex dynGame_zeroGame σ i t l k = 0 := by
    intro t
    induction t with
    | zero => intro l k; simp [dynGame_ex, dynGame_zeroGame]
    | succ t ih => intro l k; simp [dynGame_ex, ih]
  simp [dynGame_U, this]

/-- The trivial pure profile of the zero game. -/
def dynGame_zeroPure : Unit → dynGame_Hist (fun _ : Unit => Unit) Unit → Unit → Unit :=
  fun _ _ _ => ()

theorem dynGame_zeroGame_spe : definition_C_1 dynGame_zeroGame (dynGame_pure dynGame_zeroPure) :=
  ⟨dynGame_valid_pure _, fun i l k => ⟨dynGame_valid_pure _ i, fun τ _ => by
    rw [dynGame_zeroGame_U, dynGame_zeroGame_U]⟩⟩

/-- In the zero game the minmax payoff is attained by an SPE (the hypothesis of the corrected
Theorem C.6 holds). -/
theorem dynGame_zeroGame_UM_attained (i : Unit) (k : Unit) :
    ∃ σ h, definition_C_1 dynGame_zeroGame σ ∧
      dynGame_U dynGame_zeroGame σ i h k = dynGame_UM dynGame_zeroGame i k := by
  refine ⟨_, [], dynGame_zeroGame_spe, ?_⟩
  have : Nonempty {τ : dynGame_Strat (fun _ : Unit => Unit) Unit i // dynGame_Valid τ} :=
    ⟨⟨_, dynGame_valid_pure dynGame_zeroPure i⟩⟩
  have : Nonempty ({σ : dynGame_Prof (fun _ : Unit => Unit) Unit // dynGame_ValidProf σ} ×
      dynGame_Hist (fun _ : Unit => Unit) Unit) :=
    ⟨(⟨_, dynGame_valid_pure dynGame_zeroPure⟩, [])⟩
  simp [dynGame_UM, dynGame_zeroGame_U]

/-- The corrected Theorem C.6 applies to the zero game. -/
theorem dynGame_zeroGame_theorem_C_6 :
    dynGame_MinmaxPunishment dynGame_zeroGame dynGame_zeroPure :=
  theorem_C_6 dynGame_zeroGame dynGame_zeroGame_spe dynGame_zeroGame_UM_attained

end Acemoglu.DynamicGames
