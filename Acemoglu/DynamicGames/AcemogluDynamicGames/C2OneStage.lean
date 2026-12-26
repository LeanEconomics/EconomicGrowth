/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicGames.C1Definitions
import MarkovDecisionProcesses.Bellman

/-!
# The one-stage deviation principle and Markovian best responses (Acemoglu, §C.2)

Acemoglu, *Introduction to Modern Economic Growth*, §C.2, MS pp. 1183–1184.

* `dynGame_osd`: the one-stage deviation `σ_i(t) = (a_i(t), σ*_i(t + 1))` of player `i` after
  `(h^{t−1}, k(t))`; `dynGame_U_osd`: its payoff `dynGame_Qval`.
* `dynGame_oneStage_player`: player `i` best-responds after every history iff no one-stage
  deviation of `i` is profitable.
* `theorem_C_1` (one-stage deviation principle) for SPE, `theorem_C_1_mpe` for MPE, and
  `markovGame_mpe_iff_bellman`: a Markovian profile is an MPE iff the players' values
  `V_i(k)` satisfy the coupled Bellman inequalities at every state.
* `lemma_C_1`: against Markovian opponents a player has a Markovian (indeed pure) best response,
  at every history; via the optimal stationary policy of the player's Markov decision problem
  (Sargent–Stachurski `MDP.isOptimal_greedy_vstar`). `dynGame_BR_nonempty`: best responses
  to Markovian opponents exist.

Departures. With finitely many states and actions the payoffs are bounded, so the bound
`sup |u_i| < B_i` of Theorem C.1 holds automatically (the printed bound `sup u_i < B_i` is
one-sided; boundedness of `|u_i|` is what the proof uses). Lemma C.1 is proved without its
hypothesis `BR ≠ ∅`, which always holds here, and the printed proof's "repeating this argument
for all instances" (infinitely many histories) is replaced by the stationary-MDP argument.
-/

namespace Acemoglu.DynamicGames

open Finset

variable {ι : Type} {A : ι → Type} {K : Type} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] [Fintype K] [DecidableEq K]

omit [Fintype ι] [(i : ι) → DecidableEq (A i)] [Fintype K] [DecidableEq K] in
theorem dynGame_validProf_update {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ) (i : ι)
    {τ : dynGame_Strat A K i} (hτ : dynGame_Valid τ) :
    dynGame_ValidProf (Function.update σ i τ) := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hτ
  · rw [Function.update_of_ne hj]; exact hσ j

omit [Fintype ι] [(i : ι) → Fintype (A i)] [(i : ι) → DecidableEq (A i)] [Fintype K]
  [DecidableEq K] in
/-- The mixed actions at `(h, k)` of the profile in which `i` switches to `τ`. -/
theorem dynGame_update_apply_hist (σ : dynGame_Prof A K) (i : ι) (τ : dynGame_Strat A K i)
    (h : dynGame_Hist A K) (k : K) :
    (fun j => Function.update σ i τ j h k) = Function.update (fun j => σ j h k) i (τ h k) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- Acemoglu, MS p. 1183: the one-stage deviation `σ_i(t) = (a_i(t), σ*_i(t + 1))`: player `i`
plays the action `b` after the history `h` in state `k` and follows `σ_i` everywhere else. -/
def dynGame_osd (σ : dynGame_Prof A K) (i : ι) (h : dynGame_Hist A K) (k : K) (b : A i) :
    dynGame_Strat A K i :=
  fun l kk => if l = h ∧ kk = k then dynGame_dirac b else σ i l kk

omit [DecidableEq ι] [Fintype K] in
theorem dynGame_valid_osd {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ) (i : ι)
    (h : dynGame_Hist A K) (k : K) (b : A i) : dynGame_Valid (dynGame_osd σ i h k b) := by
  intro l kk
  unfold dynGame_osd
  split_ifs
  · exact dynGame_isDist_dirac b
  · exact hσ i l kk

/-- The payoff of the one-stage deviation to `b`: the current payoff when `i` plays `b` plus the
discounted continuation payoff under `σ`. -/
noncomputable def dynGame_Qval (G : DynGame ι A K) (σ : dynGame_Prof A K) (i : ι)
    (h : dynGame_Hist A K) (k : K) (b : A i) : ℝ :=
  ∑ a, dynGame_prob (Function.update (fun j => σ j h k) i (dynGame_dirac b)) a *
    (G.u i a k + G.β * ∑ k', G.q k' a k * dynGame_U G σ i ((a, k) :: h) k')

/-- After the one-stage deviation the continuation payoffs are those of `σ`. -/
theorem dynGame_U_osd_cont (G : DynGame ι A K) (σ : dynGame_Prof A K) (i i' : ι)
    (h : dynGame_Hist A K) (k : K) (b : A i) (a : ∀ j, A j) (k' : K) :
    dynGame_U G (Function.update σ i (dynGame_osd σ i h k b)) i' ((a, k) :: h) k' =
      dynGame_U G σ i' ((a, k) :: h) k' := by
  have := dynGame_U_reroot G (σ := Function.update σ i (dynGame_osd σ i h k b)) (π := σ) i'
    ((a, k) :: h) ((a, k) :: h) (fun _ _ => True) (fun _ _ _ _ _ => trivial) (fun j g kk _ => by
      by_cases hj : j = i
      · subst hj
        have hne : ¬ (g ++ (a, k) :: h = h ∧ kk = k) := by
          rintro ⟨he, -⟩
          have := congrArg List.length he
          simp at this
          omega
        simp [dynGame_osd, hne]
      · simp [Function.update_of_ne hj]) [] k' trivial
  simpa using this

/-- The payoff of the one-stage deviation is `dynGame_Qval`. -/
theorem dynGame_U_osd (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ)
    (i : ι) (h : dynGame_Hist A K) (k : K) (b : A i) :
    dynGame_U G (Function.update σ i (dynGame_osd σ i h k b)) i h k = dynGame_Qval G σ i h k b := by
  rw [dynGame_U_rec G (dynGame_validProf_update hσ i (dynGame_valid_osd hσ i h k b)),
    dynGame_update_apply_hist]
  unfold dynGame_Qval
  refine Finset.sum_congr ?_ fun a _ => ?_
  · rfl
  · simp only [dynGame_U_osd_cont]
    simp [dynGame_osd]

/-- Averaging over a player's own mixed action: the expectation under `x_i = α` is the
`α`-average of the expectations under the point masses. -/
theorem dynGame_sum_prob_update_mul (x : ∀ i, A i → ℝ) (i : ι) (α : A i → ℝ)
    (W : (∀ j, A j) → ℝ) :
    ∑ a, dynGame_prob (Function.update x i α) a * W a =
      ∑ b, α b * ∑ a, dynGame_prob (Function.update x i (dynGame_dirac b)) a * W a := by
  have e : ∀ a, dynGame_prob (Function.update x i α) a * W a =
      ∑ b, α b * (dynGame_prob (Function.update x i (dynGame_dirac b)) a * W a) := fun a => by
    rw [dynGame_prob_update_eq_sum x i α a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- The one-stage deviation principle for one player: `σ_i` is a best response to `σ₋ᵢ` after
every history iff no one-stage deviation of player `i` is profitable. -/
theorem dynGame_oneStage_player (G : DynGame ι A K) {σ : dynGame_Prof A K}
    (hσ : dynGame_ValidProf σ) (i : ι) :
    (∀ h k, σ i ∈ dynGame_BR G σ i h k) ↔
      ∀ h k b, dynGame_U G (Function.update σ i (dynGame_osd σ i h k b)) i h k ≤
        dynGame_U G σ i h k := by
  constructor
  · intro H h k b
    have := (H h k).2 _ (dynGame_valid_osd hσ i h k b)
    rwa [Function.update_eq_self] at this
  · intro H h k
    refine ⟨hσ i, fun τ hτ => ?_⟩
    rw [Function.update_eq_self]
    set σ' := Function.update σ i τ with hσ'def
    have hσ' : dynGame_ValidProf σ' := dynGame_validProf_update hσ i hτ
    let g : dynGame_Hist A K × K → ℝ := fun x => dynGame_U G σ' i x.1 x.2 - dynGame_U G σ i x.1 x.2
    have hb : BddAbove (Set.range g) := by
      refine ⟨2 * (dynGame_bound G i * (1 - G.β)⁻¹), ?_⟩
      rintro _ ⟨x, rfl⟩
      have h1 := abs_le.mp (dynGame_abs_U_le G hσ' i x.1 x.2)
      have h2 := abs_le.mp (dynGame_abs_U_le G hσ i x.1 x.2)
      simp only [g]
      linarith [h1.2, h2.1]
    have hg : ∀ x, g x ≤ G.β * ⨆ z, g z := by
      rintro ⟨l, kk⟩
      set S := ⨆ z, g z
      have hp := dynGame_isDist_update (fun j => hσ j l kk) i (hτ l kk)
      have hrec := dynGame_U_rec G hσ' i l kk
      rw [hσ'def, dynGame_update_apply_hist, ← hσ'def] at hrec
      set p := dynGame_prob (Function.update (fun j => σ j l kk) i (τ l kk)) with hpdef
      -- continuation values under `σ'` exceed those under `σ` by at most `S`
      have hcont : ∀ a, ∑ k', G.q k' a kk * dynGame_U G σ' i ((a, kk) :: l) k' ≤
          ∑ k', G.q k' a kk * dynGame_U G σ i ((a, kk) :: l) k' + S := by
        intro a
        have havg := Miao.DynamicGames.dg_avg_le_iSup g hb (fun k' => G.q k' a kk)
          (fun k' => G.q_nonneg k' a kk) (G.q_sum a kk) (fun k' => ((a, kk) :: l, k'))
        have hsplit : ∑ k', G.q k' a kk * dynGame_U G σ' i ((a, kk) :: l) k' =
            ∑ k', G.q k' a kk * dynGame_U G σ i ((a, kk) :: l) k' +
              ∑ k', G.q k' a kk * g ((a, kk) :: l, k') := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k' _ => by simp only [g]; ring
        rw [hsplit]
        linarith
      have hle : dynGame_U G σ' i l kk ≤
          ∑ a, p a * (G.u i a kk + G.β * ∑ k', G.q k' a kk * dynGame_U G σ i ((a, kk) :: l) k') +
            G.β * S := by
        rw [hrec]
        have hp1 : ∑ a, p a = 1 := dynGame_sum_prob hp
        have : ∑ a, p a *
            (G.u i a kk + G.β * ∑ k', G.q k' a kk * dynGame_U G σ' i ((a, kk) :: l) k')
            ≤ ∑ a, p a * (G.u i a kk +
              G.β * (∑ k', G.q k' a kk * dynGame_U G σ i ((a, kk) :: l) k' + S)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (by nlinarith [hcont a, G.β_pos]) (dynGame_prob_nonneg hp a)
        refine this.trans (le_of_eq ?_)
        have e : ∀ a, p a * (G.u i a kk +
            G.β * (∑ k', G.q k' a kk * dynGame_U G σ i ((a, kk) :: l) k' + S)) =
            p a * (G.u i a kk + G.β * ∑ k', G.q k' a kk * dynGame_U G σ i ((a, kk) :: l) k') +
              p a * (G.β * S) := fun a => by ring
        rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, ← Finset.sum_mul, hp1,
          one_mul]
      have hlin : ∑ a, p a * (G.u i a kk +
          G.β * ∑ k', G.q k' a kk * dynGame_U G σ i ((a, kk) :: l) k') =
          ∑ b, τ l kk b * dynGame_Qval G σ i l kk b := by
        rw [hpdef, dynGame_sum_prob_update_mul]
        rfl
      have hQ : ∑ b, τ l kk b * dynGame_Qval G σ i l kk b ≤ dynGame_U G σ i l kk := by
        calc ∑ b, τ l kk b * dynGame_Qval G σ i l kk b ≤ ∑ b, τ l kk b * dynGame_U G σ i l kk :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                (by rw [← dynGame_U_osd G hσ]; exact H l kk b) ((hτ l kk).1 b)
          _ = dynGame_U G σ i l kk := by rw [← Finset.sum_mul, (hτ l kk).2, one_mul]
      simp only [g]
      linarith
    exact sub_nonpos.mp (Miao.DynamicGames.dg_nonpos_of_le_mul_iSup g hb G.β_lt_one hg (h, k))

/-- **Theorem C.1** (one-stage deviation principle; Acemoglu, MS p. 1183), SPE form. A feasible
profile `σ*` is an SPE iff for every player `i`, history `h^{t−1}`, state `k(t)` and action
`a_i(t)`, the one-stage deviation `(a_i(t), σ*_i(t + 1))` gives `i` no higher payoff than
`σ*_i(t)`. (Payoffs are bounded since `K` and the `A_i` are finite.) -/
theorem theorem_C_1 (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ) :
    definition_C_1 G σ ↔ ∀ i h k b,
      dynGame_U G (Function.update σ i (dynGame_osd σ i h k b)) i h k ≤ dynGame_U G σ i h k := by
  constructor
  · intro H i
    exact (dynGame_oneStage_player G hσ i).1 fun h k => H.2 i h k
  · intro H
    exact ⟨hσ, fun i => (dynGame_oneStage_player G hσ i).2 (H i)⟩

/-- **Theorem C.1** (Acemoglu, MS p. 1183), MPE form: a feasible Markovian profile `σ̂*` is an
MPE iff no one-stage deviation `(a_i(t), σ̂'*_i(t + 1))` from its extension is profitable. -/
theorem theorem_C_1_mpe (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ} (hx : markovGame_Valid x) :
    definition_C_2 G x ↔ ∀ i h k b,
      dynGame_U G (Function.update (markovGame_ext x) i (dynGame_osd (markovGame_ext x) i h k b))
        i h k ≤ dynGame_U G (markovGame_ext x) i h k := by
  rw [← theorem_C_1 G (markovGame_valid_ext hx)]
  exact ⟨dynGame_mpe_isSPE G, fun H => ⟨hx, H.2⟩⟩

/-- The value `V_i(k)` of a Markovian profile from state `k`. -/
noncomputable def markovGame_V (G : DynGame ι A K) (x : ∀ i, K → A i → ℝ) (i : ι) (k : K) : ℝ :=
  dynGame_U G (markovGame_ext x) i [] k

/-- The one-stage value at state `k` when `i` plays `b` and values continue as `V_i`. -/
noncomputable def markovGame_Q (G : DynGame ι A K) (x : ∀ i, K → A i → ℝ) (i : ι) (k : K)
    (b : A i) : ℝ :=
  ∑ a, dynGame_prob (Function.update (fun j => x j k) i (dynGame_dirac b)) a *
    (G.u i a k + G.β * ∑ k', G.q k' a k * markovGame_V G x i k')

omit [DecidableEq K] in
theorem markovGame_Qval_eq (G : DynGame ι A K) (x : ∀ i, K → A i → ℝ) (i : ι)
    (h : dynGame_Hist A K) (k : K) (b : A i) :
    dynGame_Qval G (markovGame_ext x) i h k b = markovGame_Q G x i k b := by
  unfold dynGame_Qval markovGame_Q markovGame_V
  simp only [markovGame_U_hist G x i ((_, k) :: h)]
  rfl

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- The Bellman equation of a Markovian profile:
`V_i(k) = ∑_a p(a) [u_i(a, k) + β ∑_{k'} q(k' | a, k) V_i(k')]`. -/
theorem markovGame_V_rec (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ} (hx : markovGame_Valid x)
    (i : ι) (k : K) :
    markovGame_V G x i k = ∑ a, dynGame_prob (fun j => x j k) a *
      (G.u i a k + G.β * ∑ k', G.q k' a k * markovGame_V G x i k') := by
  unfold markovGame_V
  rw [dynGame_U_rec G (markovGame_valid_ext hx)]
  simp only [markovGame_U_hist G x i ((_, k) :: [])]
  rfl

omit [DecidableEq K] in
/-- The one-stage principle for one player against a Markovian profile, in Bellman form. -/
theorem markovGame_br_iff_bellman (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ}
    (hx : markovGame_Valid x) (i : ι) :
    (∀ h k, markovGame_ext x i ∈ dynGame_BR G (markovGame_ext x) i h k) ↔
      ∀ k b, markovGame_Q G x i k b ≤ markovGame_V G x i k := by
  classical
  rw [dynGame_oneStage_player G (markovGame_valid_ext hx) i]
  simp only [dynGame_U_osd G (markovGame_valid_ext hx), markovGame_Qval_eq]
  constructor
  · intro H k b
    exact H [] k b
  · intro H h k b
    rw [markovGame_U_hist]
    exact H k b

omit [DecidableEq K] in
/-- Acemoglu, MS pp. 1183–1184: a feasible Markovian profile is an MPE iff the values `V_i(k)`
satisfy the coupled Bellman inequalities `Q_i(k, b) ≤ V_i(k)` for all `i`, `k` and `b`. -/
theorem markovGame_mpe_iff_bellman (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ}
    (hx : markovGame_Valid x) :
    definition_C_2 G x ↔ ∀ i k b, markovGame_Q G x i k b ≤ markovGame_V G x i k := by
  classical
  constructor
  · intro H i
    exact (markovGame_br_iff_bellman G hx i).1 (H.2 i)
  · intro H
    exact ⟨hx, fun i => (markovGame_br_iff_bellman G hx i).2 (H i)⟩

/-! ### Lemma C.1: Markovian best responses to Markovian opponents -/

/-- The Markov decision problem of player `i` when the others play the Markovian profile `x`:
states `K`, actions `A i`, rewards and transitions averaged over the others' mixed actions. -/
noncomputable def markovGame_MDP (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ}
    (hx : markovGame_Valid x) (i : ι) [Nonempty (A i)] :
    SargentStachurski.MarkovDecisionProcesses.MDP K (A i) where
  Γ := fun _ => Finset.univ
  Γ_nonempty := fun _ => Finset.univ_nonempty
  β := G.β
  β_pos := G.β_pos
  β_lt_one := G.β_lt_one
  r := fun k b => ∑ a, dynGame_prob (Function.update (fun j => x j k) i (dynGame_dirac b)) a *
    G.u i a k
  P := fun k b k' => ∑ a, dynGame_prob (Function.update (fun j => x j k) i (dynGame_dirac b)) a *
    G.q k' a k
  P_nonneg := fun k b k' => Finset.sum_nonneg fun a _ => mul_nonneg
    (dynGame_prob_nonneg (dynGame_isDist_update (fun j => hx j k) i (dynGame_isDist_dirac b)) a)
    (G.q_nonneg k' a k)
  P_rowsum := fun k b => by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, G.q_sum, mul_one]
    exact dynGame_sum_prob (dynGame_isDist_update (fun j => hx j k) i (dynGame_isDist_dirac b))

omit [DecidableEq K] in
/-- The MDP action value: `B v k b = ∑_a p_b(a) [u_i(a, k) + β ∑_{k'} q(k' | a, k) v(k')]`. -/
theorem markovGame_MDP_B (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ} (hx : markovGame_Valid x)
    (i : ι) [Nonempty (A i)] (v : K → ℝ) (k : K) (b : A i) :
    (markovGame_MDP G hx i).B v k b =
      ∑ a, dynGame_prob (Function.update (fun j => x j k) i (dynGame_dirac b)) a *
        (G.u i a k + G.β * ∑ k', G.q k' a k * v k') := by
  simp only [SargentStachurski.MarkovDecisionProcesses.MDP.B, markovGame_MDP]
  set p := dynGame_prob (Function.update (fun j => x j k) i (dynGame_dirac b))
  have e : ∑ k', v k' * ∑ a, p a * G.q k' a k = ∑ a, p a * ∑ k', G.q k' a k * v k' := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k' _ => by ring
  rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The Markovian profile in which player `i` plays the pure Markovian strategy `y` and the
others follow `x`. -/
def markovGame_updPure (x : ∀ i, K → A i → ℝ) (i : ι) (y : K → A i) : ∀ i, K → A i → ℝ :=
  Function.update x i fun k => dynGame_dirac (y k)

omit [Fintype ι] [Fintype K] [DecidableEq K] in
theorem markovGame_valid_updPure {x : ∀ i, K → A i → ℝ} (hx : markovGame_Valid x) (i : ι)
    (y : K → A i) : markovGame_Valid (markovGame_updPure x i y) := by
  intro j k
  by_cases hj : j = i
  · subst hj; simpa [markovGame_updPure] using dynGame_isDist_dirac (y k)
  · simp only [markovGame_updPure, Function.update_of_ne hj]; exact hx j k

omit [Fintype ι] [(i : ι) → Fintype (A i)] [Fintype K] [DecidableEq K] in
theorem markovGame_updPure_apply (x : ∀ i, K → A i → ℝ) (i : ι) (y : K → A i) (k : K) :
    (fun j => markovGame_updPure x i y j k) =
      Function.update (fun j => x j k) i (dynGame_dirac (y k)) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [markovGame_updPure]
  · simp [markovGame_updPure, Function.update_of_ne hj]

omit [DecidableEq K] in
/-- Policy evaluation: the value of player `i` under `markovGame_updPure x i y` is the value of
the stationary policy `y` in player `i`'s Markov decision problem. -/
theorem markovGame_V_updPure (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ}
    (hx : markovGame_Valid x) (i : ι) [Nonempty (A i)] (y : K → A i) :
    markovGame_V G (markovGame_updPure x i y) i = (markovGame_MDP G hx i).vσ y := by
  refine (markovGame_MDP G hx i).eq_vσ_of_isFixedPt y ?_
  funext k
  rw [SargentStachurski.MarkovDecisionProcesses.MDP.Tσ, markovGame_MDP_B,
    markovGame_V_rec G (markovGame_valid_updPure hx i y) i k, markovGame_updPure_apply]

omit [DecidableEq K] in
/-- **Lemma C.1** (Acemoglu, MS p. 1184). If the other players use Markovian strategies `σ̂'₋ᵢ`,
player `i` has a best response that is Markovian (indeed a pure Markovian strategy), and it is a
best response after every history `h^{t−1}` and state `k(t)` simultaneously. -/
theorem lemma_C_1 (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ} (hx : markovGame_Valid x) (i : ι)
    [Nonempty (A i)] :
    ∃ y : K → A i, ∀ h k,
      (fun (_ : dynGame_Hist A K) kk => dynGame_dirac (y kk)) ∈
        dynGame_BR G (markovGame_ext x) i h k := by
  classical
  set M := markovGame_MDP G hx i
  set y := M.greedy M.vstar
  have hopt := M.isOptimal_greedy_vstar
  have hgr := M.isGreedy_greedy M.vstar
  set z := markovGame_updPure x i y
  have hz := markovGame_valid_updPure hx i y
  have hV : markovGame_V G z i = M.vstar := by
    rw [markovGame_V_updPure G hx i y]; exact hopt.2
  have hbell : ∀ k b, markovGame_Q G z i k b ≤ markovGame_V G z i k := by
    intro k b
    have hQ : markovGame_Q G z i k b = M.B M.vstar k b := by
      rw [markovGame_MDP_B, ← hV]
      unfold markovGame_Q
      rw [markovGame_updPure_apply, Function.update_idem]
    rw [hQ, hV]
    calc M.B M.vstar k b ≤ M.B M.vstar k (y k) := hgr.2 k b (Finset.mem_univ b)
      _ = M.Tσ y M.vstar k := rfl
      _ = M.vstar k := by
        rw [← hopt.2]
        exact congrFun (M.isFixedPt_vσ y) k
  refine ⟨y, fun h k => ?_⟩
  have hext : markovGame_ext z =
      Function.update (markovGame_ext x) i
        fun (_ : dynGame_Hist A K) kk => dynGame_dirac (y kk) := by
    funext j l kk
    by_cases hj : j = i
    · subst hj; simp [markovGame_ext, z, markovGame_updPure]
    · simp [markovGame_ext, z, markovGame_updPure, Function.update_of_ne hj]
  have hbr := (markovGame_br_iff_bellman G hz i).2 hbell h k
  rw [hext, dynGame_BR_update] at hbr
  simpa using hbr

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- Best responses to Markovian opponents exist (the hypothesis `BR ≠ ∅` of Lemma C.1 always
holds with finitely many states and actions). -/
theorem dynGame_BR_nonempty (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ} (hx : markovGame_Valid x)
    (i : ι) [Nonempty (A i)] (h : dynGame_Hist A K) (k : K) :
    (dynGame_BR G (markovGame_ext x) i h k).Nonempty := by
  classical
  obtain ⟨y, hy⟩ := lemma_C_1 G hx i
  exact ⟨_, hy h k⟩

end Acemoglu.DynamicGames
