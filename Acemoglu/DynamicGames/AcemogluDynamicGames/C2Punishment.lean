/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicGames.C2OneStage

/-!
# Punishments with the worst equilibrium and with minmax payoffs (Acemoglu, §C.2)

Acemoglu, *Introduction to Modern Economic Growth*, Theorems C.5 and C.6, MS pp. 1186–1187.

* `dynGame_dev`: the first deviation from a pure profile `s` along a history; `dynGame_punish`:
  the profile `σ**` that follows `s` until the first deviation and then plays a given SPE
  `π_{i,k}` (re-rooted), where `i` is the deviator and `k` the state after the deviation.
* `dynGame_punish_spe`: if `s` is a pure SPE, each `π_{i,k}` is an SPE giving `i` the payoff
  `w_i(k)`, and `w_i(k)` is at most `i`'s continuation payoff under `s` from any history at `k`,
  then `σ**` is an SPE that agrees with `s` (and has the same payoffs) on the equilibrium path and
  gives a first deviator `i` the continuation payoff `w_i(k)`.
* `dynGame_UN`, `equation_C_3`: the minimum SPE payoff `U_i^N(k)` of (C.3); `theorem_C_5`:
  Abreu's punishment with the worst equilibrium, under the hypothesis that `U_i^N(k)` is attained.
* `dynGame_UM`: the minmax payoff `U_i^M(k)`; `theorem_C_6_printed_false`: Theorem C.6 is false
  as printed (a two-player game in which no SPE ever gives a player its minmax payoff, for any
  `β`); `theorem_C_6`: the corrected statement, under the hypothesis that the minmax payoff is
  an SPE continuation payoff.
* `dynGame_zeroGame_UN_attained`, `dynGame_zeroGame_UM_attained`, `dynGame_cexGame_UN_attained`:
  instances in which the attainment hypotheses hold.

Missing hypotheses in the book. Theorem C.5 uses `min` in (C.3) and the attained value
`U_i^N(k(t+1))`; we assume the minimum is attained (true for finite games by the compactness of
the SPE payoff set, Abreu 1988, which is not formalised here). In Theorem C.6 the minmax payoff
need not be an SPE payoff at all: in the counterexample both players' payoffs are the indicator
that player 2 plays `R`, so the payoff set is not full-dimensional.
-/

namespace Acemoglu.DynamicGames

open Finset

variable {ι : Type} {A : ι → Type} {K : Type} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] [Fintype K] [DecidableEq K]

/-! ### First deviations -/

/-- The first deviation from the pure profile `s` along a history: `some (g, e, h)` when the
history is `g ++ e :: h`, `h` follows `s`, and the action profile in `e` differs from what `s`
prescribes after `h`; `none` when the history follows `s`. -/
def dynGame_dev (s : ∀ i, dynGame_Hist A K → K → A i) :
    dynGame_Hist A K → Option (dynGame_Hist A K × ((∀ i, A i) × K) × dynGame_Hist A K)
  | [] => none
  | e :: h =>
      match dynGame_dev s h with
      | some (g, e', h') => some (e :: g, e', h')
      | none => if e.1 = (fun j => s j h e.2) then none else some ([], e, h)

omit [DecidableEq ι] [(i : ι) → Fintype (A i)] [Fintype K] [DecidableEq K] in
theorem dynGame_dev_cons_none (s : ∀ i, dynGame_Hist A K → K → A i) {h : dynGame_Hist A K}
    (hh : dynGame_dev s h = none) (k : K) :
    dynGame_dev s (((fun j => s j h k), k) :: h) = none := by
  simp [dynGame_dev, hh]

omit [DecidableEq ι] [(i : ι) → Fintype (A i)] [Fintype K] [DecidableEq K] in
theorem dynGame_dev_cons_some (s : ∀ i, dynGame_Hist A K → K → A i) {h : dynGame_Hist A K}
    (hh : dynGame_dev s h = none) {e : (∀ i, A i) × K} (he : e.1 ≠ fun j => s j h e.2) :
    dynGame_dev s (e :: h) = some ([], e, h) := by
  simp [dynGame_dev, hh, he]

omit [DecidableEq ι] [(i : ι) → Fintype (A i)] [Fintype K] [DecidableEq K] in
theorem dynGame_dev_append (s : ∀ i, dynGame_Hist A K → K → A i) {l g h : dynGame_Hist A K}
    {e : (∀ i, A i) × K} (hl : dynGame_dev s l = some (g, e, h)) (g' : dynGame_Hist A K) :
    dynGame_dev s (g' ++ l) = some (g' ++ g, e, h) := by
  induction g' with
  | nil => simpa using hl
  | cons x g' ih => simp [dynGame_dev, ih]

omit [DecidableEq ι] [(i : ι) → Fintype (A i)] [Fintype K] [DecidableEq K] in
theorem dynGame_dev_spec (s : ∀ i, dynGame_Hist A K → K → A i) :
    ∀ {l g h : dynGame_Hist A K} {e : (∀ i, A i) × K}, dynGame_dev s l = some (g, e, h) →
      l = g ++ e :: h ∧ dynGame_dev s h = none ∧ e.1 ≠ fun j => s j h e.2 := by
  intro l
  induction l with
  | nil => intro g h e hl; simp [dynGame_dev] at hl
  | cons x l ih =>
      intro g h e hl
      rcases hd : dynGame_dev s l with _ | ⟨g₀, e₀, h₀⟩
      · simp only [dynGame_dev, hd] at hl
        split_ifs at hl with hx
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl, rfl⟩ := hl
        exact ⟨rfl, hd, hx⟩
      · simp only [dynGame_dev, hd, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl, rfl⟩ := hl
        obtain ⟨h1, h2, h3⟩ := ih hd
        exact ⟨by rw [h1]; rfl, h2, h3⟩

/-- The state right after the first deviation: the state of the oldest entry of the
continuation `g`, or the current state when `g` is empty. -/
def dynGame_oldest (g : dynGame_Hist A K) (kk : K) : K := (g.getLast?.map Prod.snd).getD kk

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [Fintype K]
  [DecidableEq K] in
theorem dynGame_oldest_cons (g : dynGame_Hist A K) (a : ∀ i, A i) (kk kk' : K) :
    dynGame_oldest ((a, kk) :: g) kk' = dynGame_oldest g kk := by
  cases g with
  | nil => simp [dynGame_oldest]
  | cons x g =>
      simp only [dynGame_oldest, List.getLast?_cons_cons]
      rcases hx : (x :: g).getLast? with _ | y
      · simp at hx
      · simp

/-! ### The punishment profile -/

/-- The profile `σ**`: follow the pure profile `s` until the first deviation; after the first
deviation by player `i` (the deviator chosen if several deviate), with state `k` right after it,
play the profile `π i k` re-rooted at the history `r i k`. -/
noncomputable def dynGame_punish (s : ∀ i, dynGame_Hist A K → K → A i)
    (π : ι → K → dynGame_Prof A K) (r : ι → K → dynGame_Hist A K) : dynGame_Prof A K :=
  fun j l kk =>
    match dynGame_dev s l with
    | none => dynGame_dirac (s j l kk)
    | some (g, e, h) =>
        if hex : ∃ i, e.1 i ≠ s i h e.2 then
          π hex.choose (dynGame_oldest g kk) j (g ++ r hex.choose (dynGame_oldest g kk)) kk
        else dynGame_dirac (s j l kk)

omit [DecidableEq ι] [(i : ι) → Fintype (A i)] [Fintype K] [DecidableEq K] in
theorem dynGame_punish_onPath (s : ∀ i, dynGame_Hist A K → K → A i)
    (π : ι → K → dynGame_Prof A K) (r : ι → K → dynGame_Hist A K) {l : dynGame_Hist A K}
    (hl : dynGame_dev s l = none) (j : ι) (kk : K) :
    dynGame_punish s π r j l kk = dynGame_pure s j l kk := by
  simp [dynGame_punish, hl, dynGame_pure]

omit [DecidableEq ι] [(i : ι) → Fintype (A i)] [Fintype K] [DecidableEq K] in
theorem dynGame_punish_phase (s : ∀ i, dynGame_Hist A K → K → A i)
    (π : ι → K → dynGame_Prof A K) (r : ι → K → dynGame_Hist A K) {e : (∀ i, A i) × K}
    {h : dynGame_Hist A K} (hh : dynGame_dev s h = none) (he : e.1 ≠ fun j => s j h e.2)
    (hex : ∃ i, e.1 i ≠ s i h e.2) (g : dynGame_Hist A K) (j : ι) (kk : K) :
    dynGame_punish s π r j (g ++ e :: h) kk =
      π hex.choose (dynGame_oldest g kk) j (g ++ r hex.choose (dynGame_oldest g kk)) kk := by
  have hd := dynGame_dev_append s (dynGame_dev_cons_some s hh he) g
  simp only [List.append_nil] at hd
  simp [dynGame_punish, hd, hex]

omit [DecidableEq K] in
/-- After a deviation the continuation payoffs are those of the punishing SPE. -/
theorem dynGame_punish_U_phase (G : DynGame ι A K) (s : ∀ i, dynGame_Hist A K → K → A i)
    (π : ι → K → dynGame_Prof A K) (r : ι → K → dynGame_Hist A K) {e : (∀ i, A i) × K}
    {h : dynGame_Hist A K} (hh : dynGame_dev s h = none) (he : e.1 ≠ fun j => s j h e.2)
    (hex : ∃ i, e.1 i ≠ s i h e.2) (i' : ι) (k₁ : K) (g : dynGame_Hist A K) (kk : K)
    (hg : dynGame_oldest g kk = k₁) :
    dynGame_U G (dynGame_punish s π r) i' (g ++ e :: h) kk =
      dynGame_U G (π hex.choose k₁) i' (g ++ r hex.choose k₁) kk := by
  refine dynGame_U_reroot G i' (e :: h) (r hex.choose k₁) (fun g kk => dynGame_oldest g kk = k₁)
    (fun g kk a kk' hg => by rw [dynGame_oldest_cons]; exact hg) (fun j g kk hg => ?_) g kk hg
  rw [dynGame_punish_phase s π r hh he hex g j kk, hg]

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
theorem dynGame_valid_punish {s : ∀ i, dynGame_Hist A K → K → A i}
    {π : ι → K → dynGame_Prof A K} (hπ : ∀ i k, dynGame_ValidProf (π i k))
    (r : ι → K → dynGame_Hist A K) : dynGame_ValidProf (dynGame_punish s π r) := by
  intro j l kk
  unfold dynGame_punish
  rcases dynGame_dev s l with _ | ⟨g, e, h⟩
  · exact dynGame_isDist_dirac _
  · dsimp only
    split_ifs with hex
    · exact hπ _ _ j _ _
    · exact dynGame_isDist_dirac _

omit [DecidableEq K] in
/-- On the equilibrium path `σ**` gives the same expected payoffs as `s`. -/
theorem dynGame_punish_ex_onPath (G : DynGame ι A K) (s : ∀ i, dynGame_Hist A K → K → A i)
    (π : ι → K → dynGame_Prof A K) (r : ι → K → dynGame_Hist A K) (j : ι) (t : ℕ) :
    ∀ l kk, dynGame_dev s l = none →
      dynGame_ex G (dynGame_punish s π r) j t l kk = dynGame_ex G (dynGame_pure s) j t l kk := by
  induction t with
  | zero =>
      intro l kk hl
      have hx : (fun i => dynGame_punish s π r i l kk) = fun i => dynGame_pure s i l kk :=
        funext fun i => dynGame_punish_onPath s π r hl i kk
      simp only [dynGame_ex, hx]
  | succ t ih =>
      intro l kk hl
      have hx : (fun i => dynGame_punish s π r i l kk) = fun i => dynGame_pure s i l kk :=
        funext fun i => dynGame_punish_onPath s π r hl i kk
      simp only [dynGame_ex, hx]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = fun i => s i l kk
      · subst ha
        congr 1
        exact Finset.sum_congr rfl fun k' _ => by rw [ih _ k' (dynGame_dev_cons_none s hl kk)]
      · have h0 : dynGame_prob (fun i => dynGame_pure s i l kk) a = 0 := by
          simp only [dynGame_pure]
          rw [dynGame_prob_dirac (fun i => s i l kk) a]
          simp [ha]
        rw [h0, zero_mul, zero_mul]

omit [DecidableEq K] in
theorem dynGame_punish_U_onPath (G : DynGame ι A K) (s : ∀ i, dynGame_Hist A K → K → A i)
    (π : ι → K → dynGame_Prof A K) (r : ι → K → dynGame_Hist A K) (j : ι) {l : dynGame_Hist A K}
    (hl : dynGame_dev s l = none) (kk : K) :
    dynGame_U G (dynGame_punish s π r) j l kk = dynGame_U G (dynGame_pure s) j l kk := by
  unfold dynGame_U
  exact tsum_congr fun t => by rw [dynGame_punish_ex_onPath G s π r j t l kk hl]

omit [DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (A i)] [(i : ι) → DecidableEq (A i)]
  [Fintype K] [DecidableEq K] in
/-- A unilateral deviation by `i` has deviator `i`. -/
theorem dynGame_choose_unilateral (s : ∀ i, dynGame_Hist A K → K → A i) {h : dynGame_Hist A K}
    {k₀ : K} {a : ∀ i, A i} {i : ι} (ho : ∀ j, j ≠ i → a j = s j h k₀)
    (hex : ∃ i', (a, k₀).1 i' ≠ s i' h (a, k₀).2) : hex.choose = i := by
  classical
  by_contra hc
  exact hex.choose_spec (ho _ hc)

omit [DecidableEq K] in
/-- The one-stage value at a point mass profile is the value at the deviation profile. -/
theorem dynGame_Qval_pure (G : DynGame ι A K) (σ : dynGame_Prof A K) (i : ι)
    (l : dynGame_Hist A K) (kk : K) (c : ∀ j, A j) (hc : ∀ j, σ j l kk = dynGame_dirac (c j))
    (b : A i) :
    dynGame_Qval G σ i l kk b = G.u i (Function.update c i b) kk +
      G.β * ∑ k', G.q k' (Function.update c i b) kk *
        dynGame_U G σ i ((Function.update c i b, kk) :: l) k' := by
  unfold dynGame_Qval
  have e : Function.update (fun j => σ j l kk) i (dynGame_dirac b) =
      fun j => dynGame_dirac (Function.update c i b j) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, hc j]
  rw [e]
  simp only [dynGame_prob_dirac, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

omit [DecidableEq K] in
/-- **The punishment construction** behind Theorems C.5 and C.6 (Acemoglu, MS pp. 1186–1187). -/
theorem dynGame_punish_spe (G : DynGame ι A K) {s : ∀ i, dynGame_Hist A K → K → A i}
    (hs : definition_C_1 G (dynGame_pure s)) (w : ι → K → ℝ) {π : ι → K → dynGame_Prof A K}
    (r : ι → K → dynGame_Hist A K) (hπ : ∀ i k, definition_C_1 G (π i k))
    (hπw : ∀ i k, dynGame_U G (π i k) i (r i k) k = w i k)
    (hw : ∀ i h k, w i k ≤ dynGame_U G (dynGame_pure s) i h k) :
    definition_C_1 G (dynGame_punish s π r) ∧
      (∀ l kk, dynGame_dev s l = none → ∀ j,
        dynGame_punish s π r j l kk = dynGame_pure s j l kk ∧
        dynGame_U G (dynGame_punish s π r) j l kk = dynGame_U G (dynGame_pure s) j l kk) ∧
      ∀ i h k₀ (a : ∀ j, A j) k', dynGame_dev s h = none → a i ≠ s i h k₀ →
        (∀ j, j ≠ i → a j = s j h k₀) →
        dynGame_U G (dynGame_punish s π r) i ((a, k₀) :: h) k' = w i k' := by
  classical
  set σ₂ := dynGame_punish s π r
  have hσ₂ : dynGame_ValidProf σ₂ := dynGame_valid_punish (fun i k => (hπ i k).1) r
  -- the deviator's continuation payoff
  have hdevpay : ∀ i h k₀ (a : ∀ j, A j) k', dynGame_dev s h = none → a i ≠ s i h k₀ →
      (∀ j, j ≠ i → a j = s j h k₀) → dynGame_U G σ₂ i ((a, k₀) :: h) k' = w i k' := by
    intro i h k₀ a k' hh hi ho
    have he : (a, k₀).1 ≠ fun j => s j h (a, k₀).2 := fun hc => hi (congrFun hc i)
    have hex : ∃ i', (a, k₀).1 i' ≠ s i' h (a, k₀).2 := ⟨i, hi⟩
    have := dynGame_punish_U_phase G s π r hh he hex i k' [] k' rfl
    simp only [List.nil_append] at this
    rw [this, dynGame_choose_unilateral s ho hex, hπw]
  refine ⟨(theorem_C_1 G hσ₂).2 fun i' l kk b => ?_,
    fun l kk hl j => ⟨dynGame_punish_onPath s π r hl j kk,
      dynGame_punish_U_onPath G s π r j hl kk⟩, hdevpay⟩
  rw [dynGame_U_osd G hσ₂]
  rcases hd : dynGame_dev s l with _ | ⟨g, e, h⟩
  · -- on the equilibrium path
    set c : ∀ j, A j := fun j => s j l kk
    have hc : ∀ j, σ₂ j l kk = dynGame_dirac (c j) := fun j => dynGame_punish_onPath s π r hd j kk
    by_cases hb : b = c i'
    · -- not a deviation
      have e : Function.update σ₂ i' (dynGame_osd σ₂ i' l kk b) = σ₂ := by
        funext j l' kk'
        by_cases hj : j = i'
        · subst hj
          simp only [Function.update_self, dynGame_osd]
          split_ifs with hl'
          · obtain ⟨rfl, rfl⟩ := hl'; rw [hc, hb]
          · rfl
        · rw [Function.update_of_ne hj]
      rw [← dynGame_U_osd G hσ₂, e]
    · have hdev : dynGame_dev s ((Function.update c i' b, kk) :: l) =
          some ([], (Function.update c i' b, kk), l) := by
        refine dynGame_dev_cons_some s hd fun hcon => hb ?_
        have := congrFun hcon i'
        simpa using this
      have hcont : ∀ k', dynGame_U G σ₂ i' ((Function.update c i' b, kk) :: l) k' = w i' k' :=
        fun k' => hdevpay i' l kk _ k' hd (by simpa using hb)
          (fun j hj => by simp [Function.update_of_ne hj, c])
      rw [dynGame_Qval_pure G σ₂ i' l kk c hc b]
      simp only [hcont]
      have hpure := dynGame_Qval_pure G (dynGame_pure s) i' l kk c (fun j => rfl) b
      have hos := (theorem_C_1 G (dynGame_valid_pure s)).1 hs i' l kk b
      rw [dynGame_U_osd G (dynGame_valid_pure s), hpure] at hos
      rw [dynGame_punish_U_onPath G s π r i' hd kk]
      refine le_trans ?_ hos
      have hq : ∑ k', G.q k' (Function.update c i' b) kk * w i' k' ≤
          ∑ k', G.q k' (Function.update c i' b) kk *
            dynGame_U G (dynGame_pure s) i' ((Function.update c i' b, kk) :: l) k' :=
        Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left (hw _ _ _) (G.q_nonneg _ _ _)
      nlinarith [G.β_pos]
  · -- in the punishment phase started by the deviation `e` after `h`
    obtain ⟨hl, hh, he⟩ := dynGame_dev_spec s hd
    have hex : ∃ i, e.1 i ≠ s i h e.2 := by
      by_contra hc
      exact he (funext fun j => not_not.mp fun hj => hc ⟨j, hj⟩)
    set k₁ := dynGame_oldest g kk
    set Pk := π hex.choose k₁
    set ρ := g ++ r hex.choose k₁
    have hPk := hπ hex.choose k₁
    have hprof : (fun j => σ₂ j l kk) = fun j => Pk j ρ kk := by
      funext j
      rw [hl]
      exact dynGame_punish_phase s π r hh he hex g j kk
    have hQ : dynGame_Qval G σ₂ i' l kk b = dynGame_Qval G Pk i' ρ kk b := by
      unfold dynGame_Qval
      rw [hprof]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 3
      refine Finset.sum_congr rfl fun k' _ => ?_
      congr 1
      rw [hl]
      exact dynGame_punish_U_phase G s π r hh he hex i' k₁ ((a, kk) :: g) k'
        (by rw [dynGame_oldest_cons])
    have hV : dynGame_U G σ₂ i' l kk = dynGame_U G Pk i' ρ kk := by
      rw [hl]
      exact dynGame_punish_U_phase G s π r hh he hex i' k₁ g kk rfl
    rw [hQ, hV, ← dynGame_U_osd G hPk.1]
    exact (theorem_C_1 G hPk.1).1 hPk i' ρ kk b

/-! ### Theorem C.5: punishment with the worst equilibrium -/

/-- Acemoglu, (C.3), MS p. 1186: the minimum SPE payoff `U_i^N(k)` of player `i` from state
`k`, as the infimum of the continuation payoffs of SPEs after histories with current state `k`
(every such subgame is the game started at `k`, `dynGame_U_reroot_nil`). -/
noncomputable def dynGame_UN (G : DynGame ι A K) (i : ι) (k : K) : ℝ :=
  sInf {v | ∃ σ h, definition_C_1 G σ ∧ dynGame_U G σ i h k = v}

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- Acemoglu, (C.3), MS p. 1186: `U_i^N(k)` is the smallest SPE continuation payoff of `i` at
state `k` (as an infimum; it is a minimum when attained). -/
theorem equation_C_3 (G : DynGame ι A K) (i : ι) (k : K) :
    dynGame_UN G i k = sInf {v | ∃ σ h, definition_C_1 G σ ∧ dynGame_U G σ i h k = v} := rfl

omit [∀ i, DecidableEq (A i)] [DecidableEq K] in
theorem dynGame_UN_le (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : definition_C_1 G σ)
    (i : ι) (h : dynGame_Hist A K) (k : K) : dynGame_UN G i k ≤ dynGame_U G σ i h k :=
  csInf_le ⟨-(dynGame_bound G i * (1 - G.β)⁻¹), by
    rintro _ ⟨σ', h', hσ', rfl⟩
    exact (abs_le.mp (dynGame_abs_U_le G hσ'.1 i h' k)).1⟩ ⟨σ, h, hσ, rfl⟩

omit [DecidableEq K] in
/-- **Theorem C.5** (punishment with the worst equilibrium; Acemoglu, MS p. 1186), with the
missing hypothesis that the minimum `U_i^N(k)` in (C.3) is attained. If `σ*` is a pure SPE, there
is an SPE `σ**` that coincides with `σ*` (with the same payoffs) on the equilibrium path and gives
a player `i` who is the first to deviate, after the history `h` at state `k₀`, the continuation
payoff `U_i^N(k)` when the next state is `k`. -/
theorem theorem_C_5 (G : DynGame ι A K) {s : ∀ i, dynGame_Hist A K → K → A i}
    (hs : definition_C_1 G (dynGame_pure s))
    (hatt : ∀ i k, ∃ σ h, definition_C_1 G σ ∧ dynGame_U G σ i h k = dynGame_UN G i k) :
    ∃ σ₂ : dynGame_Prof A K, definition_C_1 G σ₂ ∧
      (∀ l kk, dynGame_dev s l = none → ∀ j,
        σ₂ j l kk = dynGame_pure s j l kk ∧
        dynGame_U G σ₂ j l kk = dynGame_U G (dynGame_pure s) j l kk) ∧
      ∀ i h k₀ (a : ∀ j, A j) k', dynGame_dev s h = none → a i ≠ s i h k₀ →
        (∀ j, j ≠ i → a j = s j h k₀) → dynGame_U G σ₂ i ((a, k₀) :: h) k' = dynGame_UN G i k' := by
  classical
  choose π r hπ hπw using hatt
  exact ⟨_, dynGame_punish_spe G hs (dynGame_UN G) r hπ hπw fun i h k => dynGame_UN_le G hs i h k⟩

/-! ### Theorem C.6: punishment with minmax payoffs -/

/-- Acemoglu, MS p. 1186: the minmax payoff `U_i^M(k) = min_{σ₋ᵢ} max_{σᵢ} U_i` of player `i`
from state `k` (infimum over the others' strategies, and over histories with current state `k`,
of the supremum over `i`'s strategies). -/
noncomputable def dynGame_UM (G : DynGame ι A K) (i : ι) (k : K) : ℝ :=
  ⨅ p : {σ : dynGame_Prof A K // dynGame_ValidProf σ} × dynGame_Hist A K,
    ⨆ τ : {τ : dynGame_Strat A K i // dynGame_Valid τ},
      dynGame_U G (Function.update p.1.1 i τ.1) i p.2 k

omit [∀ i, DecidableEq (A i)] [DecidableEq K] in
theorem dynGame_bddAbove_dev (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ)
    (i : ι) (h : dynGame_Hist A K) (k : K) :
    BddAbove (Set.range fun τ : {τ : dynGame_Strat A K i // dynGame_Valid τ} =>
      dynGame_U G (Function.update σ i τ.1) i h k) := by
  refine ⟨dynGame_bound G i * (1 - G.β)⁻¹, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact (abs_le.mp (dynGame_abs_U_le G (dynGame_validProf_update hσ i τ.2) i h k)).2

omit [∀ i, DecidableEq (A i)] [DecidableEq K] in
theorem dynGame_UM_le_iSup (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ)
    (i : ι) (h : dynGame_Hist A K) (k : K) :
    dynGame_UM G i k ≤ ⨆ τ : {τ : dynGame_Strat A K i // dynGame_Valid τ},
      dynGame_U G (Function.update σ i τ.1) i h k := by
  refine ciInf_le ⟨-(dynGame_bound G i * (1 - G.β)⁻¹), ?_⟩
    ((⟨σ, hσ⟩ : {σ : dynGame_Prof A K // dynGame_ValidProf σ}), h)
  rintro _ ⟨p, rfl⟩
  refine le_trans ?_ (le_ciSup (dynGame_bddAbove_dev G p.1.2 i p.2 k) ⟨p.1.1 i, p.1.2 i⟩)
  exact (abs_le.mp (dynGame_abs_U_le G (dynGame_validProf_update p.1.2 i (p.1.2 i)) i p.2 k)).1

omit [∀ i, DecidableEq (A i)] [DecidableEq K] in
/-- An SPE gives every player at least the minmax payoff after every history. -/
theorem dynGame_UM_le_spe (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : definition_C_1 G σ)
    (i : ι) (h : dynGame_Hist A K) (k : K) : dynGame_UM G i k ≤ dynGame_U G σ i h k := by
  have : Nonempty {τ : dynGame_Strat A K i // dynGame_Valid τ} := ⟨⟨σ i, hσ.1 i⟩⟩
  exact (dynGame_UM_le_iSup G hσ.1 i h k).trans (ciSup_le fun τ => dynGame_spe_le G hσ i h k τ.2)

/-- The conclusion of Theorem C.6 for the pure profile `s`: an SPE `σ**` that coincides with `s`
on the equilibrium path and gives a first deviator `i` the minmax continuation payoff
`U_i^M(k)`, `k` being the state after the deviation. -/
def dynGame_MinmaxPunishment (G : DynGame ι A K) (s : ∀ i, dynGame_Hist A K → K → A i) : Prop :=
  ∃ σ₂ : dynGame_Prof A K, definition_C_1 G σ₂ ∧
    (∀ l kk, dynGame_dev s l = none → ∀ j, σ₂ j l kk = dynGame_pure s j l kk) ∧
    ∀ i h k₀ (a : ∀ j, A j) k', dynGame_dev s h = none → a i ≠ s i h k₀ →
      (∀ j, j ≠ i → a j = s j h k₀) → dynGame_U G σ₂ i ((a, k₀) :: h) k' = dynGame_UM G i k'

omit [DecidableEq K] in
/-- **Theorem C.6** (punishment with minmax payoffs; Acemoglu, MS p. 1187), corrected: if each
minmax payoff `U_i^M(k)` is the continuation payoff of `i` in some SPE (the hypothesis that the
printed statement lacks; see `theorem_C_6_printed_false`), then every pure SPE `σ*` can be
supported with minmax punishments. -/
theorem theorem_C_6 (G : DynGame ι A K) {s : ∀ i, dynGame_Hist A K → K → A i}
    (hs : definition_C_1 G (dynGame_pure s))
    (hatt : ∀ i k, ∃ σ h, definition_C_1 G σ ∧ dynGame_U G σ i h k = dynGame_UM G i k) :
    dynGame_MinmaxPunishment G s := by
  classical
  choose π r hπ hπw using hatt
  obtain ⟨h1, h2, h3⟩ :=
    dynGame_punish_spe G hs (dynGame_UM G) r hπ hπw fun i h k => dynGame_UM_le_spe G hs i h k
  exact ⟨_, h1, fun l kk hl j => (h2 l kk hl j).1, h3⟩

end Acemoglu.DynamicGames
