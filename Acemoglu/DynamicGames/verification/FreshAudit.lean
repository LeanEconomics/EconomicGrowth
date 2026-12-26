import Mathlib
import DynamicGames.DGPublicMonitoring
import MarkovDecisionProcesses.Bellman
import LeanEconomics.FixedPoint.Kakutani
import TIODynamicPriceCompetition.FolkTheorems
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Infinite-horizon dynamic games: basic definitions (Acemoglu, Appendix C, §C.1)

Acemoglu, *Introduction to Modern Economic Growth*, §C.1, MS pp. 1179–1183. A dynamic game with
a finite set of players `ι`, finite action sets `A i`, a finite set `K` of payoff-relevant states
`k(t)`, instantaneous payoffs `u_i(a, k)`, a Markovian transition `q(k' | a, k)` and a discount
factor `β ∈ (0, 1)`. Players observe all past action profiles and states (perfect monitoring).

* `DynGame`: the game; `dynGame_Hist`: public histories; `dynGame_Strat`: mixed strategies
  `σ_i : H^{t-1} × K → Δ(A_i)`, one map for all dates; `dynGame_pure`: pure strategies.
* `dynGame_ex`, `dynGame_U`: the expected payoff at each date and the discounted payoff (C.1)
  from a history and the current state (`equation_C_1`); `equation_C_2`: the transition (C.2)
  is a probability distribution; `dynGame_U_rec`: its recursive form; `dynGame_abs_U_le`:
  the bound `|U_i| ≤ M_i / (1 − β)`.
* `dynGame_BR`: the best-response set; `definition_C_1`: subgame perfect equilibrium (SPE).
* `markovGame_ext`: the extension `σ̂'` of a Markovian strategy to histories; `definition_C_2`:
  Markov perfect equilibrium (MPE), with deviations to arbitrary history-dependent strategies.
* `dynGame_mpe_isSPE` (MS p. 1183): an MPE is an SPE; `theorem_C_4`: `Σ̂' ⊂ Σ*` (MS p. 1185).
* Payoff relevance (MS p. 1182): the subgame after `(h^{t−1}, k(t))` is the game started at
  `k(t)` (`dynGame_U_reroot_nil`), and the payoff of a Markov profile depends on the history only
  through the current state (`markovGame_U_hist`).
* `dynGame_ex_reroot`, `dynGame_U_reroot`: two profiles that agree on the continuations of two
  histories give the same continuation payoffs (used in §C.2).

Setting and departures.
* `K` and `A i` are finite (the book allows subsets of Euclidean spaces with a transition
  density). Payoffs are then automatically bounded, by `dynGame_bound`.
* The action sets do not depend on the state: `A_i(k) = A_i` for all `k`.
* Mixed actions are probability vectors on the finite set `A i` (`dynGame_IsDist`).
* Histories are lists with the most recent pair `(a(t), k(t))` first.
-/

namespace Acemoglu.DynamicGames

open Finset

/-- Acemoglu, §C.1, MS pp. 1179–1180: an infinite-horizon dynamic game with players `ι`, action
sets `A i`, states `K`, payoffs `u_i(a, k)`, a Markovian transition `q(k' | a, k)` and a discount
factor `β ∈ (0, 1)`. -/
structure DynGame (ι : Type) (A : ι → Type) (K : Type) [Fintype K] where
  /-- Instantaneous payoffs `u_i(a, k)`. -/
  u : ι → (∀ i, A i) → K → ℝ
  /-- The transition `q(k' | a, k)`. -/
  q : K → (∀ i, A i) → K → ℝ
  /-- Transition probabilities are nonnegative. -/
  q_nonneg : ∀ k' a k, 0 ≤ q k' a k
  /-- Transition probabilities sum to one. -/
  q_sum : ∀ a k, ∑ k', q k' a k = 1
  /-- The discount factor. -/
  β : ℝ
  /-- `0 < β`. -/
  β_pos : 0 < β
  /-- `β < 1`. -/
  β_lt_one : β < 1

variable {ι : Type} {A : ι → Type} {K : Type} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
  [Fintype K]

/-- A public history `h^t = (a(0), k(0), …, a(t), k(t))`, stored with the most recent pair first
(MS p. 1180). -/
abbrev dynGame_Hist (A : ι → Type) (K : Type) : Type := List ((∀ i, A i) × K)

/-- A mixed strategy of player `i`: a mixed action for every history `h^{t−1}` and current state
`k(t)` (MS p. 1181). -/
abbrev dynGame_Strat (A : ι → Type) (K : Type) (i : ι) : Type :=
  dynGame_Hist A K → K → A i → ℝ

/-- A strategy profile `σ = (σ_1, …, σ_N)`. -/
abbrev dynGame_Prof (A : ι → Type) (K : Type) : Type := ∀ i, dynGame_Strat A K i

/-- A probability distribution on a finite set. -/
def dynGame_IsDist {B : Type} [Fintype B] (α : B → ℝ) : Prop := (∀ b, 0 ≤ α b) ∧ ∑ b, α b = 1

/-- A strategy is feasible: it prescribes a probability distribution at every history and state
(the set `S_i`, MS p. 1181). -/
def dynGame_Valid {i : ι} (τ : dynGame_Strat A K i) : Prop := ∀ h k, dynGame_IsDist (τ h k)

/-- A feasible strategy profile, `σ ∈ S`. -/
def dynGame_ValidProf (σ : dynGame_Prof A K) : Prop := ∀ i, dynGame_Valid (σ i)

/-- The point mass at `b`. -/
def dynGame_dirac {B : Type} [DecidableEq B] (b : B) : B → ℝ := fun b' => if b' = b then 1 else 0

theorem dynGame_isDist_dirac {B : Type} [Fintype B] [DecidableEq B] (b : B) :
    dynGame_IsDist (dynGame_dirac b) := by
  refine ⟨fun b' => ?_, ?_⟩
  · unfold dynGame_dirac; split_ifs <;> norm_num
  · unfold dynGame_dirac; simp

/-- The mixed strategy profile of a pure strategy profile `σ_i : H^{t−1} × K → A_i`
(MS p. 1181). -/
def dynGame_pure [∀ i, DecidableEq (A i)] (s : ∀ i, dynGame_Hist A K → K → A i) :
    dynGame_Prof A K :=
  fun i h k => dynGame_dirac (s i h k)

omit [Fintype ι] [DecidableEq ι] [Fintype K] in
theorem dynGame_valid_pure [∀ i, DecidableEq (A i)] (s : ∀ i, dynGame_Hist A K → K → A i) :
    dynGame_ValidProf (dynGame_pure s) := fun i h k => dynGame_isDist_dirac (s i h k)

/-- The probability of the action profile `a` when each player `j` mixes with `x j`
independently. -/
def dynGame_prob (x : ∀ i, A i → ℝ) (a : ∀ i, A i) : ℝ := ∏ i, x i (a i)

omit [DecidableEq ι] in
theorem dynGame_prob_nonneg {x : ∀ i, A i → ℝ} (hx : ∀ i, dynGame_IsDist (x i)) (a : ∀ i, A i) :
    0 ≤ dynGame_prob x a :=
  Finset.prod_nonneg fun i _ => (hx i).1 (a i)

theorem dynGame_sum_prob {x : ∀ i, A i → ℝ} (hx : ∀ i, dynGame_IsDist (x i)) :
    ∑ a, dynGame_prob x a = 1 := by
  unfold dynGame_prob
  rw [← Fintype.prod_sum x]
  exact Finset.prod_eq_one fun i _ => (hx i).2

omit [(i : ι) → Fintype (A i)] in
/-- The probability of a profile in which player `i` uses the point mass at `b`:
`x_i` is replaced by `δ_b`. -/
theorem dynGame_prob_update (x : ∀ i, A i → ℝ) (i : ι) (α : A i → ℝ) (a : ∀ i, A i) :
    dynGame_prob (Function.update x i α) a = α (a i) * ∏ j ∈ {i}ᶜ, x j (a j) := by
  unfold dynGame_prob
  rw [Fintype.prod_eq_mul_prod_compl i]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    rw [Function.update_of_ne hji]

/-- Linearity in a player's own mixed action: the profile probability with `x_i = α` is the
`α`-average of the probabilities with `x_i = δ_b`. -/
theorem dynGame_prob_update_eq_sum [∀ i, DecidableEq (A i)] (x : ∀ i, A i → ℝ) (i : ι)
    (α : A i → ℝ) (a : ∀ i, A i) :
    dynGame_prob (Function.update x i α) a =
      ∑ b, α b * dynGame_prob (Function.update x i (dynGame_dirac b)) a := by
  simp only [dynGame_prob_update, dynGame_dirac]
  simp [ite_mul]

omit [DecidableEq ι] [(i : ι) → Fintype (A i)] in
/-- The probability of a profile under point masses is the indicator of that profile. -/
theorem dynGame_prob_dirac [∀ i, DecidableEq (A i)] (c : ∀ i, A i) (a : ∀ i, A i) :
    dynGame_prob (fun j => dynGame_dirac (c j)) a = if a = c then 1 else 0 := by
  unfold dynGame_prob dynGame_dirac
  by_cases h : a = c
  · subst h; simp
  · simp only [h, ite_false]
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ c j := by
      by_contra hc
      exact h (funext fun j => not_not.mp fun hj => hc ⟨j, hj⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

omit [Fintype ι] in
/-- A Markov profile is valid when it prescribes distributions. -/
theorem dynGame_isDist_update {x : ∀ i, A i → ℝ} (hx : ∀ i, dynGame_IsDist (x i)) (i : ι)
    {α : A i → ℝ} (hα : dynGame_IsDist α) : ∀ j, dynGame_IsDist (Function.update x i α j) := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hα
  · rw [Function.update_of_ne hj]; exact hx j

/-- A bound on the payoffs of player `i` (finitely many actions and states). -/
def dynGame_bound (G : DynGame ι A K) (i : ι) : ℝ := ∑ a, ∑ k, |G.u i a k|

theorem dynGame_abs_u_le (G : DynGame ι A K) (i : ι) (a : ∀ i, A i) (k : K) :
    |G.u i a k| ≤ dynGame_bound G i := by
  unfold dynGame_bound
  calc |G.u i a k| ≤ ∑ k', |G.u i a k'| :=
        Finset.single_le_sum (f := fun k' => |G.u i a k'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ ≤ ∑ a', ∑ k', |G.u i a' k'| :=
        Finset.single_le_sum (f := fun a' => ∑ k', |G.u i a' k'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)

theorem dynGame_bound_nonneg (G : DynGame ι A K) (i : ι) : 0 ≤ dynGame_bound G i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The expected payoff `E_t u_i(a(t + s), k(t + s))` of player `i`, `s` periods after the
history `h` with current state `k`, under the profile `σ`. -/
def dynGame_ex (G : DynGame ι A K) (σ : dynGame_Prof A K) (i : ι) :
    ℕ → dynGame_Hist A K → K → ℝ
  | 0, h, k => ∑ a, dynGame_prob (fun j => σ j h k) a * G.u i a k
  | s + 1, h, k => ∑ a, dynGame_prob (fun j => σ j h k) a *
      ∑ k', G.q k' a k * dynGame_ex G σ i s ((a, k) :: h) k'

/-- Acemoglu, (C.1), MS p. 1180: the discounted payoff `U_i^t = E_t ∑_s β^s u_i(a(t+s), k(t+s))`
of player `i` after the history `h^{t−1}` with current state `k(t) = k`, under `σ`. -/
noncomputable def dynGame_U (G : DynGame ι A K) (σ : dynGame_Prof A K) (i : ι)
    (h : dynGame_Hist A K) (k : K) : ℝ :=
  ∑' s : ℕ, G.β ^ s * dynGame_ex G σ i s h k

/-- Acemoglu, (C.1), MS p. 1180, as a definition: the discounted payoff is the series of
discounted expected period payoffs. -/
theorem equation_C_1 (G : DynGame ι A K) (σ : dynGame_Prof A K) (i : ι) (h : dynGame_Hist A K)
    (k : K) : dynGame_U G σ i h k = ∑' s : ℕ, G.β ^ s * dynGame_ex G σ i s h k := rfl

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- Acemoglu, (C.2), MS p. 1180: the Markovian transition `q(k(t+1) | a(t), k(t))` is a
probability distribution over next period's state. -/
theorem equation_C_2 (G : DynGame ι A K) (a : ∀ i, A i) (k : K) : ∑ k', G.q k' a k = 1 :=
  G.q_sum a k

theorem dynGame_abs_ex_le (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ)
    (i : ι) (s : ℕ) : ∀ h k, |dynGame_ex G σ i s h k| ≤ dynGame_bound G i := by
  induction s with
  | zero =>
      intro h k
      exact Miao.DynamicGames.dg_abs_avg_le _ (dynGame_prob_nonneg fun j => hσ j h k)
        (dynGame_sum_prob fun j => hσ j h k) _ _ fun a => dynGame_abs_u_le G i a k
  | succ s ih =>
      intro h k
      refine Miao.DynamicGames.dg_abs_avg_le _ (dynGame_prob_nonneg fun j => hσ j h k)
        (dynGame_sum_prob fun j => hσ j h k) _ _ fun a => ?_
      exact Miao.DynamicGames.dg_abs_avg_le _ (fun k' => G.q_nonneg k' a k) (G.q_sum a k) _ _
        fun k' => ih _ _

theorem dynGame_summable (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ)
    (i : ι) (h : dynGame_Hist A K) (k : K) :
    Summable fun s : ℕ => G.β ^ s * dynGame_ex G σ i s h k := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one G.β_pos.le G.β_lt_one).mul_left (dynGame_bound G i))
    fun s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos G.β_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (dynGame_abs_ex_le G hσ i s h k) (pow_nonneg G.β_pos.le s)

/-- `|U_i| ≤ M_i / (1 − β)`, with `M_i = dynGame_bound G i`. -/
theorem dynGame_abs_U_le (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ)
    (i : ι) (h : dynGame_Hist A K) (k : K) :
    |dynGame_U G σ i h k| ≤ dynGame_bound G i * (1 - G.β)⁻¹ := by
  have hβ0 := G.β_pos.le
  have hβ1 := G.β_lt_one
  have hg := (summable_geometric_of_lt_one hβ0 hβ1).mul_left (dynGame_bound G i)
  have hs := dynGame_summable G hσ i h k
  have hgeo : ∑' s : ℕ, dynGame_bound G i * G.β ^ s = dynGame_bound G i * (1 - G.β)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1]
  have hb : ∀ s : ℕ, |G.β ^ s * dynGame_ex G σ i s h k| ≤ dynGame_bound G i * G.β ^ s :=
    fun s => by
      rw [abs_mul, abs_pow, abs_of_nonneg hβ0, mul_comm]
      exact mul_le_mul_of_nonneg_right (dynGame_abs_ex_le G hσ i s h k) (pow_nonneg hβ0 s)
  unfold dynGame_U
  rw [abs_le]
  constructor
  · have := hg.neg.tsum_le_tsum (fun s => (abs_le.mp (hb s)).1) hs
    rwa [tsum_neg, hgeo] at this
  · exact hgeo ▸ hs.tsum_le_tsum (fun s => (abs_le.mp (hb s)).2) hg

/-- The recursive form of (C.1): the payoff is the expected current payoff plus `β` times the
expected continuation payoff,
`U_i(h, k) = ∑_a p(a) [u_i(a, k) + β ∑_{k'} q(k' | a, k) U_i((a, k) :: h, k')]`. -/
theorem dynGame_U_rec (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ)
    (i : ι) (h : dynGame_Hist A K) (k : K) :
    dynGame_U G σ i h k = ∑ a, dynGame_prob (fun j => σ j h k) a *
      (G.u i a k + G.β * ∑ k', G.q k' a k * dynGame_U G σ i ((a, k) :: h) k') := by
  have hs := dynGame_summable G hσ i h k
  set p := dynGame_prob (fun j => σ j h k) with hp
  have h1 : ∀ s : ℕ, G.β ^ (s + 1) * dynGame_ex G σ i (s + 1) h k =
      G.β * ∑ a, p a * ∑ k', G.q k' a k *
        (G.β ^ s * dynGame_ex G σ i s ((a, k) :: h) k') := by
    intro s
    simp only [dynGame_ex, Finset.mul_sum, pow_succ, hp]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  have hF : ∀ a k', Summable fun s : ℕ => G.β ^ s * dynGame_ex G σ i s ((a, k) :: h) k' :=
    fun a k' => dynGame_summable G hσ i _ _
  have hinner : ∀ a, ∑' s : ℕ, ∑ k', G.q k' a k * (G.β ^ s * dynGame_ex G σ i s ((a, k) :: h) k')
      = ∑ k', G.q k' a k * dynGame_U G σ i ((a, k) :: h) k' := by
    intro a
    rw [Summable.tsum_finsetSum fun k' _ => (hF a k').mul_left _]
    exact Finset.sum_congr rfl fun k' _ => tsum_mul_left
  have key : ∑' s : ℕ, G.β ^ (s + 1) * dynGame_ex G σ i (s + 1) h k =
      G.β * ∑ a, p a * ∑ k', G.q k' a k * dynGame_U G σ i ((a, k) :: h) k' := by
    rw [tsum_congr h1, tsum_mul_left]
    congr 1
    rw [Summable.tsum_finsetSum fun a _ =>
      (summable_sum fun k' _ => (hF a k').mul_left _).mul_left _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_mul_left, hinner a]
  rw [dynGame_U, hs.tsum_eq_zero_add, key]
  simp only [pow_zero, one_mul, dynGame_ex]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### Continuation payoffs depend only on play after the history -/

/-- Two profiles that agree on all continuations `g ++ l` and `g ++ l₀` (for `g` in a set `P`
of continuation histories closed under extension) give the same expected payoffs from `l` and
`l₀`. -/
theorem dynGame_ex_reroot (G : DynGame ι A K) {σ π : dynGame_Prof A K} (i : ι)
    (l l₀ : dynGame_Hist A K) (P : dynGame_Hist A K → K → Prop)
    (hP : ∀ g kk a kk', P g kk → P ((a, kk) :: g) kk')
    (hag : ∀ j g kk, P g kk → σ j (g ++ l) kk = π j (g ++ l₀) kk) (s : ℕ) :
    ∀ g kk, P g kk → dynGame_ex G σ i s (g ++ l) kk = dynGame_ex G π i s (g ++ l₀) kk := by
  induction s with
  | zero =>
      intro g kk hg
      have hx : (fun j => σ j (g ++ l) kk) = fun j => π j (g ++ l₀) kk :=
        funext fun j => hag j g kk hg
      simp only [dynGame_ex, hx]
  | succ s ih =>
      intro g kk hg
      have hx : (fun j => σ j (g ++ l) kk) = fun j => π j (g ++ l₀) kk :=
        funext fun j => hag j g kk hg
      simp only [dynGame_ex, hx]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun k' _ => ?_
      congr 1
      exact ih ((a, kk) :: g) k' (hP g kk a k' hg)

/-- The continuation-payoff form of `dynGame_ex_reroot`. -/
theorem dynGame_U_reroot (G : DynGame ι A K) {σ π : dynGame_Prof A K} (i : ι)
    (l l₀ : dynGame_Hist A K) (P : dynGame_Hist A K → K → Prop)
    (hP : ∀ g kk a kk', P g kk → P ((a, kk) :: g) kk')
    (hag : ∀ j g kk, P g kk → σ j (g ++ l) kk = π j (g ++ l₀) kk) (g : dynGame_Hist A K) (kk : K)
    (hg : P g kk) : dynGame_U G σ i (g ++ l) kk = dynGame_U G π i (g ++ l₀) kk := by
  unfold dynGame_U
  exact tsum_congr fun s => by rw [dynGame_ex_reroot G i l l₀ P hP hag s g kk hg]

/-- The profile `σ` re-rooted at the history `h`: play after a continuation `g` is what `σ`
plays after `g ++ h`. -/
def dynGame_reroot (σ : dynGame_Prof A K) (h : dynGame_Hist A K) : dynGame_Prof A K :=
  fun j g kk => σ j (g ++ h) kk

omit [Fintype ι] [DecidableEq ι] [Fintype K] in
theorem dynGame_valid_reroot {σ : dynGame_Prof A K} (hσ : dynGame_ValidProf σ)
    (h : dynGame_Hist A K) : dynGame_ValidProf (dynGame_reroot σ h) :=
  fun j g kk => hσ j (g ++ h) kk

/-- Acemoglu, MS p. 1181: every history `(h^{t−1}, k(t))` starts a subgame, and that subgame
is the game started at the state `k(t)`: the continuation payoffs of `σ` after `h` are those of
the re-rooted profile from the empty history. Histories enter payoffs only through the state,
which is why `k(t)` is the payoff-relevant state (MS p. 1182). -/
theorem dynGame_U_reroot_nil (G : DynGame ι A K) (σ : dynGame_Prof A K) (i : ι)
    (h : dynGame_Hist A K) (k : K) :
    dynGame_U G σ i h k = dynGame_U G (dynGame_reroot σ h) i [] k := by
  have := dynGame_U_reroot G (σ := σ) (π := dynGame_reroot σ h) i h [] (fun _ _ => True)
    (fun _ _ _ _ _ => trivial) (fun j g kk _ => by simp [dynGame_reroot]) [] k trivial
  simpa using this

/-! ### Best responses and subgame perfect equilibrium -/

/-- Acemoglu, MS p. 1181: the best-response set `BR(σ₋ᵢ | h^{t−1}, k(t))` of player `i` after the
history `h` with current state `k`: the feasible strategies `τ` of player `i` that maximise the
continuation payoff (C.1) against `σ₋ᵢ`. -/
def dynGame_BR (G : DynGame ι A K) (σ : dynGame_Prof A K) (i : ι) (h : dynGame_Hist A K)
    (k : K) : Set (dynGame_Strat A K i) :=
  {τ | dynGame_Valid τ ∧ ∀ τ', dynGame_Valid τ' →
    dynGame_U G (Function.update σ i τ') i h k ≤ dynGame_U G (Function.update σ i τ) i h k}

/-- The best-response set depends on `σ` only through the strategies `σ₋ᵢ` of the others. -/
theorem dynGame_BR_update (G : DynGame ι A K) (σ : dynGame_Prof A K) (i : ι)
    (τ : dynGame_Strat A K i) (h : dynGame_Hist A K) (k : K) :
    dynGame_BR G (Function.update σ i τ) i h k = dynGame_BR G σ i h k := by
  simp only [dynGame_BR, Function.update_idem]

/-- **Definition C.1** (Acemoglu, MS p. 1181). A subgame perfect equilibrium: a feasible profile
`σ*` such that `σ*_i ∈ BR(σ*₋ᵢ | h^{t−1}, k(t))` for every player `i`, every history `h^{t−1}`
and every state `k(t)`. -/
def definition_C_1 (G : DynGame ι A K) (σ : dynGame_Prof A K) : Prop :=
  dynGame_ValidProf σ ∧ ∀ i h k, σ i ∈ dynGame_BR G σ i h k

/-- In an SPE no feasible strategy gives player `i` a higher continuation payoff. -/
theorem dynGame_spe_le (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : definition_C_1 G σ)
    (i : ι) (h : dynGame_Hist A K) (k : K) {τ : dynGame_Strat A K i} (hτ : dynGame_Valid τ) :
    dynGame_U G (Function.update σ i τ) i h k ≤ dynGame_U G σ i h k := by
  have := (hσ.2 i h k).2 τ hτ
  rwa [Function.update_eq_self] at this

/-! ### Markov strategies and Markov perfect equilibrium -/

/-- A mixed Markovian strategy profile `σ̂_i : K → Δ(A_i)` (MS p. 1182) is feasible. -/
def markovGame_Valid (x : ∀ i, K → A i → ℝ) : Prop := ∀ i k, dynGame_IsDist (x i k)

/-- Acemoglu, MS p. 1182: the extension `σ̂'` of a Markovian profile to histories,
`σ̂'_i(k, h^{t−1}) = σ̂_i(k)`. -/
def markovGame_ext (x : ∀ i, K → A i → ℝ) : dynGame_Prof A K := fun i _ k => x i k

omit [Fintype ι] [DecidableEq ι] [Fintype K] in
theorem markovGame_valid_ext {x : ∀ i, K → A i → ℝ} (hx : markovGame_Valid x) :
    dynGame_ValidProf (markovGame_ext x) := fun i _ k => hx i k

/-- Acemoglu, MS p. 1182: under a Markovian profile the continuation payoff depends on the
history only through the current (payoff-relevant) state. -/
theorem markovGame_U_hist (G : DynGame ι A K) (x : ∀ i, K → A i → ℝ) (i : ι)
    (h : dynGame_Hist A K) (k : K) :
    dynGame_U G (markovGame_ext x) i h k = dynGame_U G (markovGame_ext x) i [] k := by
  have := dynGame_U_reroot G (σ := markovGame_ext x) (π := markovGame_ext x) i h []
    (fun _ _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => rfl) [] k trivial
  simpa using this

/-- **Definition C.2** (Acemoglu, MS p. 1183). A Markov perfect equilibrium: a feasible Markovian
profile `σ̂*` whose extension satisfies `σ̂'*_i ∈ BR(σ̂'*₋ᵢ | h^{t−1}, k(t))` for all `i`,
`h^{t−1}` and `k(t)`. Deviations range over all (history-dependent) strategies. -/
def definition_C_2 (G : DynGame ι A K) (x : ∀ i, K → A i → ℝ) : Prop :=
  markovGame_Valid x ∧ ∀ i h k, markovGame_ext x i ∈ dynGame_BR G (markovGame_ext x) i h k

/-- Acemoglu, MS p. 1183: a Markov perfect equilibrium is a subgame perfect equilibrium (its
extension to histories is an SPE). -/
theorem dynGame_mpe_isSPE (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ} (hx : definition_C_2 G x) :
    definition_C_1 G (markovGame_ext x) :=
  ⟨markovGame_valid_ext hx.1, hx.2⟩

/-- The set `Σ*` of SPE profiles (MS p. 1185). -/
def dynGame_SigmaStar (G : DynGame ι A K) : Set (dynGame_Prof A K) := {σ | definition_C_1 G σ}

/-- The set `Σ̂` of MPE (Markovian) profiles (MS p. 1185). -/
def dynGame_SigmaHat (G : DynGame ι A K) : Set (∀ i, K → A i → ℝ) := {x | definition_C_2 G x}

/-- The set `Σ̂'` of extensions of MPE profiles to histories (MS p. 1185). -/
def dynGame_SigmaHatExt (G : DynGame ι A K) : Set (dynGame_Prof A K) :=
  {σ | ∃ x ∈ dynGame_SigmaHat G, σ = markovGame_ext x}

/-- **Theorem C.4** (Markov versus subgame perfect equilibria; Acemoglu, MS p. 1185):
`Σ̂' ⊂ Σ*`. -/
theorem theorem_C_4 (G : DynGame ι A K) : dynGame_SigmaHatExt G ⊆ dynGame_SigmaStar G := by
  rintro σ ⟨x, hx, rfl⟩
  exact dynGame_mpe_isSPE G hx

end Acemoglu.DynamicGames

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Existence of Markov perfect and subgame perfect equilibria (Acemoglu, §C.2)

Acemoglu, *Introduction to Modern Economic Growth*, Theorems C.2 and C.3, MS pp. 1184–1185.

* `theorem_C_2`: with finitely many states and (nonempty) finite action sets a Markov perfect
  equilibrium in mixed Markovian strategies exists.
* `theorem_C_3`: a subgame perfect equilibrium exists.

The proof follows Fink (1964) and Takahashi (1964), not the book's sketch. For a Markovian
profile `x` let `V^x_i` be its values (`markovGame_V`) and `Q^x_i(k, b)` the one-stage values
(`markovGame_Q`). The correspondence `F(x)` collects the profiles `y` with `y_i(k)` maximising
`α ↦ ∑_b α(b) Q^x_i(k, b)` over mixed actions, for every `i` and `k`. Its values are nonempty
and convex, and its graph is closed because `x ↦ V^x` is continuous on the set of Markovian
profiles (`markovGame_continuousOn_V`, from the contraction estimate `markovGame_abs_V_sub_le`).
Kakutani's theorem (`LeanEconomics.FixedPoint.kakutani`) gives a fixed point `x ∈ F(x)`, whose
values satisfy the coupled Bellman inequalities, so `x` is an MPE by the one-stage deviation
principle (`markovGame_mpe_iff_bellman`).

The book's sketch applies the finite-game Nash theorem to an "extended game" with players
`(i, k)` whose payoffs are `i`'s discounted payoffs from `k`; these payoffs are not linear in
the player's own mixed action (the action at `k` is used at every later visit to `k`), so the
finite-game theorem does not apply as written.
-/

namespace Acemoglu.DynamicGames

open Finset Set

variable {ι : Type} {A : ι → Type} {K : Type} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] [Fintype K] [DecidableEq K]

/-- The policy-evaluation operator of a Markovian profile `x` for player `i`. -/
noncomputable def markovGame_T (G : DynGame ι A K) (x : ∀ i, K → A i → ℝ) (i : ι) (W : K → ℝ)
    (k : K) : ℝ :=
  ∑ a, dynGame_prob (fun j => x j k) a * (G.u i a k + G.β * ∑ k', G.q k' a k * W k')

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
theorem markovGame_V_eq_T (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ} (hx : markovGame_Valid x)
    (i : ι) (k : K) : markovGame_V G x i k = markovGame_T G x i (markovGame_V G x i) k :=
  markovGame_V_rec G hx i k

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- `T_x` is a `β`-contraction: `|T_x W k − T_x W' k| ≤ β d` if `|W − W'| ≤ d`. -/
theorem markovGame_abs_T_sub_le (G : DynGame ι A K) {x : ∀ i, K → A i → ℝ}
    (hx : markovGame_Valid x) (i : ι) (W W' : K → ℝ) (d : ℝ) (hd : ∀ k, |W k - W' k| ≤ d)
    (k : K) : |markovGame_T G x i W k - markovGame_T G x i W' k| ≤ G.β * d := by
  have e : markovGame_T G x i W k - markovGame_T G x i W' k =
      ∑ a, dynGame_prob (fun j => x j k) a *
        (G.β * ∑ k', G.q k' a k * (W k' - W' k')) := by
    unfold markovGame_T
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine Miao.DynamicGames.dg_abs_avg_le _ (dynGame_prob_nonneg fun j => hx j k)
    (dynGame_sum_prob fun j => hx j k) _ _ fun a => ?_
  rw [abs_mul, abs_of_pos G.β_pos]
  exact mul_le_mul_of_nonneg_left (Miao.DynamicGames.dg_abs_avg_le _ (fun k' => G.q_nonneg k' a k)
    (G.q_sum a k) _ _ fun k' => hd k') G.β_pos.le

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- The contraction estimate `‖V^x − V^y‖ ≤ (1 − β)⁻¹ ∑_k |T_x V^y k − T_y V^y k|`. -/
theorem markovGame_abs_V_sub_le (G : DynGame ι A K) {x y : ∀ i, K → A i → ℝ}
    (hx : markovGame_Valid x) (hy : markovGame_Valid y) (i : ι) (k : K) :
    |markovGame_V G x i k - markovGame_V G y i k| ≤
      (1 - G.β)⁻¹ * ∑ k', |markovGame_T G x i (markovGame_V G y i) k' -
        markovGame_T G y i (markovGame_V G y i) k'| := by
  have : Nonempty K := ⟨k⟩
  set d : K → ℝ := fun k => |markovGame_V G x i k - markovGame_V G y i k|
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max d
  set E := ∑ k', |markovGame_T G x i (markovGame_V G y i) k' -
    markovGame_T G y i (markovGame_V G y i) k'|
  have h1 : d k₀ ≤ G.β * d k₀ + E := by
    have hsplit : markovGame_V G x i k₀ - markovGame_V G y i k₀ =
        (markovGame_T G x i (markovGame_V G x i) k₀ - markovGame_T G x i (markovGame_V G y i) k₀)
        + (markovGame_T G x i (markovGame_V G y i) k₀ -
          markovGame_T G y i (markovGame_V G y i) k₀) := by
      rw [← markovGame_V_eq_T G hx, ← markovGame_V_eq_T G hy]
      ring
    have ha := markovGame_abs_T_sub_le G hx i (markovGame_V G x i) (markovGame_V G y i) (d k₀)
      hk₀ k₀
    have hb : |markovGame_T G x i (markovGame_V G y i) k₀ -
        markovGame_T G y i (markovGame_V G y i) k₀| ≤ E :=
      Finset.single_le_sum (f := fun k' => |markovGame_T G x i (markovGame_V G y i) k' -
        markovGame_T G y i (markovGame_V G y i) k'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k₀)
    calc d k₀ = |_| := rfl
      _ = _ := by rw [hsplit]
      _ ≤ _ := abs_add_le _ _
      _ ≤ G.β * d k₀ + E := add_le_add ha hb
  have hβ : 0 < 1 - G.β := by linarith [G.β_lt_one]
  have h2 : d k₀ ≤ (1 - G.β)⁻¹ * E := by
    rw [inv_mul_eq_div, le_div_iff₀ hβ]
    linarith
  exact (hk₀ k).trans h2

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- For a fixed continuation value `W`, `x ↦ T_x W k` is continuous. -/
theorem markovGame_continuous_T (G : DynGame ι A K) (i : ι) (W : K → ℝ) (k : K) :
    Continuous fun x : (∀ i, K → A i → ℝ) => markovGame_T G x i W k := by
  unfold markovGame_T dynGame_prob
  fun_prop

/-- The set of feasible Markovian profiles. -/
def markovGame_Profiles (ι : Type) (A : ι → Type) (K : Type) [∀ i, Fintype (A i)] :
    Set (∀ i, K → A i → ℝ) :=
  {x | markovGame_Valid x}

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- `x ↦ V^x_i(k)` is continuous on the feasible Markovian profiles. -/
theorem markovGame_continuousOn_V (G : DynGame ι A K) (i : ι) (k : K) :
    ContinuousOn (fun x => markovGame_V G x i k) (markovGame_Profiles ι A K) := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hβ : 0 < 1 - G.β := by linarith [G.β_lt_one]
  set E : (∀ i, K → A i → ℝ) → ℝ := fun x => ∑ k', |markovGame_T G x i (markovGame_V G y i) k' -
    markovGame_T G y i (markovGame_V G y i) k'|
  have hE : Continuous E := by
    refine continuous_finsetSum _ fun k' _ => ?_
    exact ((markovGame_continuous_T G i _ k').sub continuous_const).abs
  have hEy : E y = 0 := by simp [E]
  obtain ⟨δ, hδ, hδE⟩ := Metric.continuous_iff.1 hE y ((1 - G.β) * ε) (mul_pos hβ hε)
  refine ⟨δ, hδ, fun x hx hxy => ?_⟩
  have h1 := hδE x hxy
  rw [hEy, Real.dist_eq, sub_zero] at h1
  have h2 := markovGame_abs_V_sub_le G hx hy i k
  rw [Real.dist_eq]
  have hE0 : 0 ≤ E x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_of_nonneg hE0] at h1
  calc |markovGame_V G x i k - markovGame_V G y i k| ≤ (1 - G.β)⁻¹ * E x := h2
    _ < (1 - G.β)⁻¹ * ((1 - G.β) * ε) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hβ)
    _ = ε := by field_simp

omit [DecidableEq K] in
/-- `x ↦ Q^x_i(k, b)` is continuous on the feasible Markovian profiles. -/
theorem markovGame_continuousOn_Q (G : DynGame ι A K) (i : ι) (k : K) (b : A i) :
    ContinuousOn (fun x => markovGame_Q G x i k b) (markovGame_Profiles ι A K) := by
  unfold markovGame_Q
  refine continuousOn_finsetSum _ fun a _ => ContinuousOn.mul ?_ ?_
  · refine Continuous.continuousOn ?_
    simp only [dynGame_prob_update]
    fun_prop
  · refine continuousOn_const.add (continuousOn_const.mul ?_)
    exact continuousOn_finsetSum _ fun k' _ =>
      continuousOn_const.mul (markovGame_continuousOn_V G i k')

theorem markovGame_isCompact_dist (B : Type) [Fintype B] :
    IsCompact {α : B → ℝ | dynGame_IsDist α} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : {α : B → ℝ | dynGame_IsDist α} =
        (⋂ b, {α : B → ℝ | 0 ≤ α b}) ∩ {α | ∑ b, α b = 1} := by
      ext α; simp [dynGame_IsDist]
    rw [this]
    exact (isClosed_iInter fun b => isClosed_le continuous_const (continuous_apply b)).inter
      (isClosed_eq (continuous_finsetSum _ fun b _ => continuous_apply b) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : B → ℝ)) (r := 1)).subset fun α hα => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hα.1 b)]
    calc α b ≤ ∑ b', α b' := Finset.single_le_sum (fun b' _ => hα.1 b') (Finset.mem_univ b)
      _ = 1 := hα.2

omit [Fintype ι] [DecidableEq ι] [(i : ι) → DecidableEq (A i)] [Fintype K] [DecidableEq K] in
theorem markovGame_isCompact_profiles :
    IsCompact (markovGame_Profiles ι A K) := by
  have : markovGame_Profiles ι A K =
      Set.univ.pi fun i => Set.univ.pi fun (_ : K) => {α : A i → ℝ | dynGame_IsDist α} := by
    ext x; simp [markovGame_Profiles, markovGame_Valid]
  rw [this]
  exact isCompact_univ_pi fun i => isCompact_univ_pi fun _ => markovGame_isCompact_dist (A i)

/-- Mixtures of probability distributions are probability distributions. -/
theorem markovGame_isDist_combo {B : Type} [Fintype B] {α β : B → ℝ} (hα : dynGame_IsDist α)
    (hβ : dynGame_IsDist β) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    dynGame_IsDist (s • α + t • β) := by
  refine ⟨fun b => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hα.1 b)) (mul_nonneg ht (hβ.1 b))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hα.2, hβ.2]
    linarith

omit [Fintype ι] [DecidableEq ι] [(i : ι) → DecidableEq (A i)] [Fintype K] [DecidableEq K] in
theorem markovGame_convex_profiles : Convex ℝ (markovGame_Profiles ι A K) := by
  intro x hx y hy s t hs ht hst i k
  simpa using markovGame_isDist_combo (hx i k) (hy i k) hs ht hst

/-- The best-response correspondence on Markovian profiles: `y ∈ F(x)` iff `y` is feasible and
every `y_i(k)` maximises `∑_b α(b) Q^x_i(k, b)` over mixed actions `α`. -/
def markovGame_F (G : DynGame ι A K) (x : ∀ i, K → A i → ℝ) : Set (∀ i, K → A i → ℝ) :=
  {y | markovGame_Valid y ∧
    ∀ i k b, markovGame_Q G x i k b ≤ ∑ b', y i k b' * markovGame_Q G x i k b'}

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- **Theorem C.2** (existence of Markov perfect equilibria; Acemoglu, MS p. 1184). If the set of
states `K` and the (nonempty) action sets `A_i` are finite, a Markov perfect equilibrium in mixed
Markovian strategies exists. -/
theorem theorem_C_2 (G : DynGame ι A K) [∀ i, Nonempty (A i)] :
    ∃ x : ∀ i, K → A i → ℝ, definition_C_2 G x := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · refine ⟨fun _ _ _ => 0, fun i k => isEmptyElim k, fun i h k => isEmptyElim k⟩
  set X := markovGame_Profiles ι A K
  have hne : X.Nonempty := ⟨fun i _ => dynGame_dirac (Classical.arbitrary (A i)),
    fun i _ => dynGame_isDist_dirac _⟩
  have hFne : ∀ x ∈ X, (markovGame_F G x).Nonempty := by
    intro x _
    choose bs hbs using fun i k => Finite.exists_max fun b => markovGame_Q G x i k b
    refine ⟨fun i k => dynGame_dirac (bs i k), fun i k => dynGame_isDist_dirac _,
      fun i k b => ?_⟩
    simp only [dynGame_dirac, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact hbs i k b
  have hFconv : ∀ x ∈ X, Convex ℝ (markovGame_F G x) := by
    intro x _ y₁ hy₁ y₂ hy₂ s t hs ht hst
    refine ⟨fun i k => by simpa using markovGame_isDist_combo (hy₁.1 i k) (hy₂.1 i k) hs ht hst,
      fun i k b => ?_⟩
    have h1 := hy₁.2 i k b
    have h2 := hy₂.2 i k b
    have e : ∑ b', (s • y₁ + t • y₂) i k b' * markovGame_Q G x i k b' =
        s * ∑ b', y₁ i k b' * markovGame_Q G x i k b' +
          t * ∑ b', y₂ i k b' * markovGame_Q G x i k b' := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b' _ => by ring
    rw [e]
    have hQ : s * markovGame_Q G x i k b + t * markovGame_Q G x i k b = markovGame_Q G x i k b := by
      rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]
  have hFK : ∀ x ∈ X, markovGame_F G x ⊆ X := fun _ _ _ hy => hy.1
  have hXX : IsClosed (X ×ˢ X) :=
    markovGame_isCompact_profiles.isClosed.prod markovGame_isCompact_profiles.isClosed
  have hgraph : IsClosed (LeanEconomics.FixedPoint.graphOn X (markovGame_F G)) := by
    have e : LeanEconomics.FixedPoint.graphOn X (markovGame_F G) = (X ×ˢ X) ∩
        ⋂ i, ⋂ k, ⋂ b, ((X ×ˢ X) ∩ (fun p : (∀ i, K → A i → ℝ) × (∀ i, K → A i → ℝ) =>
          ∑ b', p.2 i k b' * markovGame_Q G p.1 i k b' - markovGame_Q G p.1 i k b) ⁻¹'
            Set.Ici 0) := by
      ext p
      simp only [LeanEconomics.FixedPoint.graphOn, markovGame_F, Set.mem_ofPred_eq,
        Set.mem_inter_iff, Set.mem_prod, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici,
        sub_nonneg]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, fun i k b => ⟨⟨h1, h2⟩, h3 i k b⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, fun i k b => (h3 i k b).2⟩
    rw [e]
    refine hXX.inter (isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun b =>
      ContinuousOn.preimage_isClosed_of_isClosed ?_ hXX isClosed_Ici)
    have hQ : ∀ b', ContinuousOn
        (fun p : (∀ i, K → A i → ℝ) × (∀ i, K → A i → ℝ) => markovGame_Q G p.1 i k b')
        (X ×ˢ X) := fun b' =>
      (markovGame_continuousOn_Q G i k b').comp continuousOn_fst fun p hp => hp.1
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun b' _ => ContinuousOn.mul ?_ (hQ b'))
      (hQ b)
    exact (Continuous.continuousOn (by fun_prop))
  obtain ⟨x, hxX, hxF⟩ := LeanEconomics.FixedPoint.kakutani markovGame_isCompact_profiles
    markovGame_convex_profiles hne hFne hFconv hFK hgraph
  refine ⟨x, (markovGame_mpe_iff_bellman G hxX).2 fun i k b => ?_⟩
  have h1 := hxF.2 i k b
  have h2 : ∑ b', x i k b' * markovGame_Q G x i k b' = markovGame_V G x i k := by
    unfold markovGame_Q
    rw [← dynGame_sum_prob_update_mul, Function.update_eq_self, markovGame_V_rec G hxX]
  linarith

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- **Theorem C.3** (existence of subgame perfect equilibria; Acemoglu, MS p. 1185): with finite
`K` and finite nonempty `A_i` an SPE exists, namely the extension of an MPE (Theorems C.2 and
C.4). -/
theorem theorem_C_3 (G : DynGame ι A K) [∀ i, Nonempty (A i)] :
    ∃ σ : dynGame_Prof A K, definition_C_1 G σ := by
  classical
  obtain ⟨x, hx⟩ := theorem_C_2 G
  exact ⟨markovGame_ext x, dynGame_mpe_isSPE G hx⟩

end Acemoglu.DynamicGames

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Repeated games: the folk theorem (Acemoglu, §C.3, Theorem C.7)

The repeated game is MWG's (Chapter 12, Appendix A, as used in Tirole §6.7.3): pure strategies
map histories (lists of past action profiles, most recent first) to actions, `osValue` is the
discounted payoff from a history, `IsRepeatedSPNE` is subgame perfection and `minimaxValue` is
the pure minmax `mᵢ = min_{a₋ᵢ} max_{aᵢ} uᵢ(a)` of the book (p. 1187).

* `folk_state`, `folk_profile`: strategies generated by an automaton (a state updated by the
  realised action profile); `folk_automaton_spe`: if a bounded state value satisfies the
  recursion and no one-shot deviation is profitable in any reachable state, the automaton
  profile is a subgame perfect equilibrium with that value.
* `theorem_C_7_mutual_minmax` (Fudenberg–Maskin 1986, the two-player construction): if a
  profile `b` holds every player `i` to at most `μᵢ` whatever `i` does, and the pure profile `a`
  gives `uᵢ(a) > μᵢ`, then for `β` close to `1` playing `a` forever is the outcome of an SPE that
  punishes any deviation with `L` periods of `b` (deviations during the punishment restart it).
* `theorem_C_7` (corrected Theorem C.7, two players): with two players and the minmax attained
  (for instance finite action sets), every pure profile `a` with `uᵢ(a) > mᵢ` is the outcome of
  an SPE for all `β` close to `1`; `theorem_C_7_nash_reversion` is the Nash-reversion version for
  any number of players (Friedman 1971; Tirole's `claim_6_7_p`).
* `theorem_C_7_proof_threshold`: the inequality `vᵢ/(1 − β) ≥ dᵢ + βmᵢ/(1 − β)` of the printed
  proof holds for `β` close to `1`.
* `theorem_C_7_printed_false`: Theorem C.7 as printed (any number of players, `V` the convex hull
  of stage payoffs) is false: in the three-player game of Fudenberg and Maskin (1986) (payoff `1`
  to everyone when all three actions agree, `0` otherwise) the minmax is `0`
  (`folk_fmGame_minmax`), yet every pure SPE gives every player the average payoff `1` after
  every history (`folk_fmGame_spe_value`), so `(1/2, 1/2, 1/2) ∈ V` is never an SPE payoff; in
  particular the minmax punishment of the printed proof is not an SPE
  (`theorem_C_7_proof_minmax_unsupportable`).
-/

namespace Acemoglu.DynamicGames

open MWG.MarketPower MWG.DynamicGames Function

section FolkAutomaton

variable {I : Type*} [DecidableEq I] {A : I → Type*}

/-- The state of an automaton after the history `h` (most recent profile first): start in `ω₀`
and update by `tr` with each realised profile. -/
def folk_state {Ω : Type*} (ω₀ : Ω) (tr : Ω → ((i : I) → A i) → Ω) : OSHist A → Ω
  | [] => ω₀
  | x :: h => tr (folk_state ω₀ tr h) x

/-- The pure strategy profile generated by an automaton: play `out ω` in state `ω`. -/
def folk_profile {Ω : Type*} (ω₀ : Ω) (tr : Ω → ((i : I) → A i) → Ω)
    (out : Ω → (i : I) → A i) : OSProfile A :=
  fun i h => out (folk_state ω₀ tr h) i

omit [DecidableEq I] in
theorem folk_state_mem {Ω : Type*} {ω₀ : Ω} {tr : Ω → ((i : I) → A i) → Ω} {S : Set Ω}
    (h0 : ω₀ ∈ S) (hS : ∀ ω ∈ S, ∀ x, tr ω x ∈ S) (h : OSHist A) :
    folk_state ω₀ tr h ∈ S := by
  induction h with
  | nil => exact h0
  | cons x h ih => exact hS _ ih x

/-- **Automaton equilibria.** Let `W ω i` be bounded on an invariant set `S` of states containing
the initial state, satisfy the recursion `W ω = u(out ω) + β W(tr ω (out ω))`, and let no
player gain by a one-shot deviation in any state of `S`. Then the automaton profile is a
subgame perfect equilibrium of the repeated game and `W` is its continuation value. -/
theorem folk_automaton_spe {g : I → ((i : I) → A i) → ℝ} {δ M B : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hg : ∀ i x, |g i x| ≤ M) {Ω : Type*} (ω₀ : Ω)
    (tr : Ω → ((i : I) → A i) → Ω) (out : Ω → (i : I) → A i) (S : Set Ω) (h0 : ω₀ ∈ S)
    (hS : ∀ ω ∈ S, ∀ x, tr ω x ∈ S) (W : Ω → I → ℝ) (hW : ∀ ω ∈ S, ∀ i, |W ω i| ≤ B)
    (hrec : ∀ ω ∈ S, ∀ i, W ω i = g i (out ω) + δ * W (tr ω (out ω)) i)
    (hos : ∀ ω ∈ S, ∀ i (a : A i),
      g i (update (out ω) i a) + δ * W (tr ω (update (out ω) i a)) i ≤ W ω i) :
    IsRepeatedSPNE g δ (folk_profile ω₀ tr out) ∧
      ∀ h i, osValue (stageU g) δ (folk_profile ω₀ tr out) h i = W (folk_state ω₀ tr h) i := by
  have hmem := folk_state_mem (A := A) h0 hS
  have hval : ∀ h i, osValue (stageU g) δ (folk_profile ω₀ tr out) h i =
      W (folk_state ω₀ tr h) i := by
    intro h i
    exact osValue_eq_of_rec hδ0 hδ1 (stageU_bound hg) _ i (fun h => W (folk_state ω₀ tr h) i)
      (fun h => hW _ (hmem h) i) (fun h => hrec _ (hmem h) i) h
  refine ⟨?_, hval⟩
  rw [IsRepeatedSPNE, oneShot_deviation_principle_discounted_iff hδ0 hδ1 (stageU_bound hg)]
  intro i h a
  rw [hval, hval]
  exact hos _ (hmem h) i a

end FolkAutomaton

section FolkMutualMinmax

variable {I : Type*} [DecidableEq I] {A : I → Type*}

open Classical in
/-- The Fudenberg–Maskin transition: states `0` (normal play) and `k ≥ 1` (`k` punishment periods
left). Conforming moves from `k` to `k − 1` (and keeps `0`); any deviation restarts a
punishment of length `L`. -/
noncomputable def folk_fmTrans (L : ℕ) (a b : (i : I) → A i) (ω : ℕ) (x : (i : I) → A i) : ℕ :=
  if x = (if ω = 0 then a else b) then ω - 1 else L

/-- The Fudenberg–Maskin output: the target profile `a` in the normal state, the punishment
profile `b` otherwise. -/
noncomputable def folk_fmOut (a b : (i : I) → A i) (ω : ℕ) : (i : I) → A i :=
  if ω = 0 then a else b

/-- The Fudenberg–Maskin strategy profile with punishment length `L`. -/
noncomputable def folk_fmProfile (L : ℕ) (a b : (i : I) → A i) : OSProfile A :=
  folk_profile 0 (folk_fmTrans L a b) (folk_fmOut a b)

/-- The value of state `ω` (`ω` punishment periods paying `wᵢ = uᵢ(b)`, then `vᵢ = uᵢ(a)`
forever): `(wᵢ(1 − βʷ) + βʷ vᵢ)/(1 − β)`. -/
noncomputable def folk_fmValue (g : I → ((i : I) → A i) → ℝ) (δ : ℝ) (a b : (i : I) → A i)
    (ω : ℕ) (i : I) : ℝ :=
  (g i b * (1 - δ ^ ω) + δ ^ ω * g i a) / (1 - δ)

omit [DecidableEq I] in
/-- `β(1 − βᴸ) ≥ Lβᴸ(1 − β)` for `β ∈ [0, 1]`. -/
theorem folk_pow_gap {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (L : ℕ) :
    (L : ℝ) * δ ^ L * (1 - δ) ≤ δ * (1 - δ ^ L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hp : 0 ≤ δ ^ L := pow_nonneg hδ0 L
    have hp1 : δ ^ (L + 1) ≤ δ ^ L := pow_le_pow_of_le_one hδ0 hδ1 (Nat.le_succ L)
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h1 : 0 ≤ 1 - δ := by linarith
    have e : δ * (1 - δ ^ (L + 1)) = δ * (1 - δ ^ L) + δ ^ (L + 1) * (1 - δ) := by ring
    rw [e]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp1 h1) hL]

omit [DecidableEq I] in
/-- `W ω i · (1 − β) = wᵢ(1 − βʷ) + βʷ vᵢ`. -/
theorem folk_fmValue_mul (g : I → ((i : I) → A i) → ℝ) {δ : ℝ} (hδ1 : δ < 1)
    (a b : (i : I) → A i) (ω : ℕ) (i : I) :
    folk_fmValue g δ a b ω i * (1 - δ) = g i b * (1 - δ ^ ω) + δ ^ ω * g i a := by
  unfold folk_fmValue
  exact div_mul_cancel₀ _ (by linarith)

omit [DecidableEq I] in
theorem folk_fmValue_succ (g : I → ((i : I) → A i) → ℝ) {δ : ℝ} (hδ1 : δ < 1)
    (a b : (i : I) → A i) (ω : ℕ) (i : I) :
    folk_fmValue g δ a b (ω + 1) i = g i b + δ * folk_fmValue g δ a b ω i := by
  have he : (1 - δ) ≠ 0 := by linarith
  refine mul_right_cancel₀ he ?_
  rw [add_mul, mul_assoc, folk_fmValue_mul g hδ1, folk_fmValue_mul g hδ1, pow_succ]
  ring

omit [DecidableEq I] in
theorem folk_fmValue_zero (g : I → ((i : I) → A i) → ℝ) {δ : ℝ} (hδ1 : δ < 1)
    (a b : (i : I) → A i) (i : I) :
    folk_fmValue g δ a b 0 i = g i a + δ * folk_fmValue g δ a b 0 i := by
  have he : (1 - δ) ≠ 0 := by linarith
  refine mul_right_cancel₀ he ?_
  rw [add_mul, mul_assoc, folk_fmValue_mul g hδ1]
  ring

/-- The normal-phase incentive inequality (multiplied by `1 − β`): with `e = 1 − β`,
`Lβᴸe ≤ β(1 − βᴸ)`, `d ≤ v − w` and `2M ≤ dLβᴸ`, a deviation gaining at most `M` today and
then punished is not profitable. -/
theorem folk_fm_normal_ineq {M v w δ p L d : ℝ} (he : 0 < 1 - δ) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (hgap : L * p * (1 - δ) ≤ δ * (1 - p)) (hvw : d ≤ v - w) (hd : 0 < d)
    (hLp : 2 * M ≤ d * L * p) (hvM : -M ≤ v) :
    M * (1 - δ) + δ * (w * (1 - p) + p * v) ≤ v := by
  have h1 : (v - w) * (L * p * (1 - δ)) ≤ (v - w) * (δ * (1 - p)) :=
    mul_le_mul_of_nonneg_left hgap (by linarith)
  have h2 : d * (L * p * (1 - δ)) ≤ (v - w) * (L * p * (1 - δ)) :=
    mul_le_mul_of_nonneg_right hvw (by positivity)
  have h3 : 2 * M * (1 - δ) ≤ d * L * p * (1 - δ) := mul_le_mul_of_nonneg_right hLp he.le
  have e : v - (M * (1 - δ) + δ * (w * (1 - p) + p * v)) =
      (1 - δ) * (v - M) + (v - w) * (δ * (1 - p)) := by ring
  nlinarith

/-- The punishment-phase incentive inequality (multiplied by `1 − β`): with `βᴸ ≤ q`
(`q = βʷ`, `ω ≤ L`), `w ≤ μ` and `(v − w)(1 − βᴸ) ≤ v − μ`, a deviation gaining at most `μ`
today and restarting the punishment is not profitable. -/
theorem folk_fm_punish_ineq {μ v w δ p q : ℝ} (he : 0 < 1 - δ) (hpq : p ≤ q)
    (hvw : 0 ≤ v - w) (hneed : (v - w) * (1 - p) ≤ v - μ) :
    μ * (1 - δ) + δ * (w * (1 - p) + p * v) ≤ w * (1 - q) + q * v := by
  have h1 : (v - w) * p * (1 - δ) ≤ (v - w) * (q - δ * p) := by
    have : p * (1 - δ) ≤ q - δ * p := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hvw]
  have e : w * (1 - q) + q * v - (μ * (1 - δ) + δ * (w * (1 - p) + p * v)) =
      (1 - δ) * (w - μ) + (v - w) * (q - δ * p) := by ring
  nlinarith

/-- **Theorem C.7 with a mutual punishment profile** (Fudenberg and Maskin 1986, the two-player
construction; Acemoglu, Theorem C.7, MS p. 1188). Finitely many players, payoffs bounded by `M`.
Let `b` be a profile against which player `i` gets at most `μᵢ` whatever she plays, and `a` a
pure profile with `uᵢ(a) > μᵢ` for all `i`. Then there are a punishment length `L` and
`β₀ < 1` such that for every `β ∈ (β₀, 1)` the profile "play `a`; after any deviation play `b`
for `L` periods, restarting after any deviation" is a subgame perfect equilibrium in which `a` is
played forever (average payoff `uᵢ(a)`). -/
theorem theorem_C_7_mutual_minmax [Finite I] [Nonempty I] {g : I → ((i : I) → A i) → ℝ}
    {M : ℝ} (hg : ∀ i x, |g i x| ≤ M) {a b : (i : I) → A i} {μ : I → ℝ}
    (hb : ∀ i (c : A i), g i (update b i c) ≤ μ i) (hv : ∀ i, μ i < g i a) :
    ∃ L : ℕ, ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 →
      IsRepeatedSPNE g δ (folk_fmProfile L a b) ∧
      ∀ i, (1 - δ) * osValue (stageU g) δ (folk_fmProfile L a b) [] i = g i a := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => g i a - μ i
  set d := g i₀ a - μ i₀ with hd
  have hd0 : 0 < d := by linarith [hv i₀]
  have hdi : ∀ i, d ≤ g i a - μ i := hi₀
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg i₀ a)
  set L : ℕ := ⌈4 * M / d⌉₊ + 1 with hL
  have hL1 : (1 : ℝ) ≤ L := by
    rw [hL]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈4 * M / d⌉₊]
  have hLd : 4 * M ≤ d * L := by
    have := Nat.le_ceil (4 * M / d)
    rw [div_le_iff₀ hd0] at this
    rw [hL]; push_cast; nlinarith
  set ε₀ := d / (2 * L * (2 * M + d)) with hε₀
  have hden : 0 < 2 * (L : ℝ) * (2 * M + d) := by positivity
  have hε0 : 0 < ε₀ := div_pos hd0 hden
  have hεL : ε₀ * (2 * L * (2 * M + d)) = d := by
    rw [hε₀]; exact div_mul_cancel₀ _ hden.ne'
  have hε1 : ε₀ * L ≤ 1 / 2 := by
    have : ε₀ * L * (2 * (2 * M + d)) ≤ 1 / 2 * (2 * (2 * M + d)) := by
      have e : ε₀ * L * (2 * (2 * M + d)) = ε₀ * (2 * L * (2 * M + d)) := by ring
      rw [e, hεL]; nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hεM : 2 * M * L * ε₀ ≤ d := by
    have e : 2 * M * L * ε₀ * (2 * M + d) = M * (ε₀ * (2 * L * (2 * M + d))) := by ring
    have : 2 * M * L * ε₀ * (2 * M + d) ≤ d * (2 * M + d) := by rw [e, hεL]; nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hε12 : ε₀ ≤ 1 / 2 := by nlinarith
  refine ⟨L, 1 - ε₀, by linarith, fun δ hδ hδ1 => ?_⟩
  have he0 : 0 < 1 - δ := by linarith
  have heε : 1 - δ < ε₀ := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1' : δ ≤ 1 := hδ1.le
  have heL : (L : ℝ) * (1 - δ) ≤ 1 / 2 := by nlinarith
  have heM : 2 * M * L * (1 - δ) ≤ d := by
    have : 2 * M * L * (1 - δ) ≤ 2 * M * L * ε₀ :=
      mul_le_mul_of_nonneg_left heε.le (by positivity)
    linarith
  have hp0 : 0 ≤ δ ^ L := pow_nonneg hδ0 L
  have hbern : 1 - L * (1 - δ) ≤ δ ^ L := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ - 1 by linarith) L
    have e2 : (1 : ℝ) + (δ - 1) = δ := by ring
    rw [e2] at this
    linarith
  have hgap := folk_pow_gap hδ0 hδ1' L
  have hMi : ∀ i x, g i x ≤ M := fun i x => (le_abs_self _).trans (hg i x)
  have hMi' : ∀ i x, -M ≤ g i x := fun i x => neg_le_of_abs_le (hg i x)
  have hwμ : ∀ i, g i b ≤ μ i := fun i => by simpa using hb i (b i)
  have hLp : 2 * M ≤ d * L * δ ^ L := by
    have : d * L * (1 / 2) ≤ d * L * δ ^ L :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hout0 : folk_fmOut a b 0 = a := by simp [folk_fmOut]
  have houtk : ∀ ω, ω ≠ 0 → folk_fmOut a b ω = b := fun ω hω => by simp [folk_fmOut, hω]
  have htr_conf : ∀ ω, folk_fmTrans L a b ω (folk_fmOut a b ω) = ω - 1 := by
    intro ω; simp [folk_fmTrans, folk_fmOut]
  have htr_dev : ∀ ω x, x ≠ folk_fmOut a b ω → folk_fmTrans L a b ω x = L := by
    intro ω x hx
    have hx' : ¬ x = (if ω = 0 then a else b) := by simpa [folk_fmOut] using hx
    simp only [folk_fmTrans, hx', ite_false]
  have hN : ∀ i, M + δ * folk_fmValue g δ a b L i ≤ folk_fmValue g δ a b 0 i := by
    intro i
    have key := folk_fm_normal_ineq (w := g i b) he0 hp0 (Nat.cast_nonneg L) hgap
      (by linarith [hdi i, hwμ i] : d ≤ g i a - g i b) hd0 hLp (hMi' i a)
    have h0 := folk_fmValue_mul g hδ1 a b 0 i
    have hL' := folk_fmValue_mul g hδ1 a b L i
    rw [pow_zero] at h0
    have : (M + δ * folk_fmValue g δ a b L i) * (1 - δ) ≤ folk_fmValue g δ a b 0 i * (1 - δ) := by
      rw [add_mul, mul_assoc, hL', h0]; linarith
    exact le_of_mul_le_mul_right this he0
  have hP : ∀ ω, ω ≤ L → ∀ i, μ i + δ * folk_fmValue g δ a b L i ≤ folk_fmValue g δ a b ω i := by
    intro ω hωL i
    have hq : δ ^ L ≤ δ ^ ω := pow_le_pow_of_le_one hδ0 hδ1' hωL
    have hvw0 : 0 ≤ g i a - g i b := by linarith [hdi i, hwμ i]
    have hvw2 : g i a - g i b ≤ 2 * M := by linarith [hMi i a, hMi' i b]
    have hneed : (g i a - g i b) * (1 - δ ^ L) ≤ g i a - μ i := by
      have : (g i a - g i b) * (1 - δ ^ L) ≤ 2 * M * (L * (1 - δ)) :=
        mul_le_mul hvw2 (by linarith) (by linarith [pow_le_one₀ hδ0 hδ1' (n := L)])
          (by linarith)
      linarith [hdi i]
    have key := folk_fm_punish_ineq he0 hq hvw0 hneed
    have hω := folk_fmValue_mul g hδ1 a b ω i
    have hL' := folk_fmValue_mul g hδ1 a b L i
    have : (μ i + δ * folk_fmValue g δ a b L i) * (1 - δ) ≤
        folk_fmValue g δ a b ω i * (1 - δ) := by
      rw [add_mul, mul_assoc, hL', hω]; linarith
    exact le_of_mul_le_mul_right this he0
  have hspe := folk_automaton_spe (B := 2 * M / (1 - δ)) hδ0 hδ1 hg 0 (folk_fmTrans L a b)
    (folk_fmOut a b) {ω | ω ≤ L} (Nat.zero_le L) ?_ (folk_fmValue g δ a b) ?_ ?_ ?_
  · refine ⟨hspe.1, fun i => ?_⟩
    unfold folk_fmProfile
    rw [hspe.2]
    have := folk_fmValue_mul g hδ1 a b 0 i
    simp only [pow_zero] at this
    simp only [folk_state]
    linarith
  · intro ω hω x
    simp only [Set.mem_ofPred_eq, folk_fmTrans]
    split_ifs <;> simp only [Set.mem_ofPred_eq] at hω <;> omega
  · intro ω _ i
    have hq0 : 0 ≤ δ ^ ω := pow_nonneg hδ0 ω
    have hq1 : δ ^ ω ≤ 1 := pow_le_one₀ hδ0 hδ1'
    have hm := folk_fmValue_mul g hδ1 a b ω i
    have hab : |folk_fmValue g δ a b ω i| * (1 - δ) = |folk_fmValue g δ a b ω i * (1 - δ)| := by
      rw [abs_mul, abs_of_pos he0]
    rw [le_div_iff₀ he0, hab, hm, abs_le]
    constructor <;> nlinarith [hMi i a, hMi' i a, hMi i b, hMi' i b]
  · intro ω _ i
    rw [htr_conf]
    rcases Nat.eq_zero_or_pos ω with h | h
    · subst h; rw [hout0]; exact folk_fmValue_zero g hδ1 a b i
    · rw [houtk ω h.ne']
      obtain ⟨k, rfl⟩ : ∃ k, ω = k + 1 := ⟨ω - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      exact folk_fmValue_succ g hδ1 a b k i
  · intro ω hω i c
    simp only [Set.mem_ofPred_eq] at hω
    by_cases hc : update (folk_fmOut a b ω) i c = folk_fmOut a b ω
    · rw [hc, htr_conf]
      rcases Nat.eq_zero_or_pos ω with h | h
      · subst h; rw [hout0]; exact (folk_fmValue_zero g hδ1 a b i).symm.le
      · rw [houtk ω h.ne']
        obtain ⟨k, rfl⟩ : ∃ k, ω = k + 1 := ⟨ω - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact (folk_fmValue_succ g hδ1 a b k i).symm.le
    · rw [htr_dev _ _ hc]
      rcases Nat.eq_zero_or_pos ω with h | h
      · subst h
        linarith [hN i, hMi i (update (folk_fmOut a b 0) i c)]
      · rw [houtk ω h.ne']
        linarith [hP ω hω i, hb i c]

/-- **Theorem C.7, corrected (two players)** (Acemoglu, Theorem C.7, MS p. 1188; Fudenberg and
Maskin 1986). Two players, bounded payoffs, and each player's pure minmax `mᵢ` attained by some
action of the rival (true for finite action sets). Then every pure profile `a` with
`uᵢ(a) > mᵢ` for both players is the outcome path of a subgame perfect equilibrium for all `β`
close to `1`: deviations are punished by mutual minmaxing for `L` periods. -/
theorem theorem_C_7 {A : Fin 2 → Type*} {g : Fin 2 → ((i : Fin 2) → A i) → ℝ} {M : ℝ}
    (hg : ∀ i x, |g i x| ≤ M)
    (hatt : ∀ i, ∃ y : (j : Fin 2) → A j, bestReplyValue g i y = minimaxValue g i)
    {a : (i : Fin 2) → A i} (hv : ∀ i, minimaxValue g i < g i a) :
    ∃ (b : (i : Fin 2) → A i) (L : ℕ), ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 →
      IsRepeatedSPNE g δ (folk_fmProfile L a b) ∧
      ∀ i, (1 - δ) * osValue (stageU g) δ (folk_fmProfile L a b) [] i = g i a := by
  choose y hy using hatt
  -- each player plays the action that minmaxes the rival
  set b : (i : Fin 2) → A i := fun j => y (1 - j) j with hbdef
  have hb : ∀ i (c : A i), g i (update b i c) ≤ minimaxValue g i := by
    intro i c
    have he : update b i c = update (y i) i c := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · have h1 : 1 - k = i := by
          fin_cases i <;> fin_cases k <;> simp_all
        simp only [update_of_ne hk, hbdef, h1]
    rw [he, ← hy i]
    exact le_bestReplyValue hg i (y i) c
  obtain ⟨L, δ₀, hδ₀, H⟩ := theorem_C_7_mutual_minmax hg hb hv
  exact ⟨b, L, δ₀, hδ₀, H⟩

/-- **Theorem C.7, Nash-reversion version** (Friedman 1971; Acemoglu, Theorem C.7, MS p. 1188, for
any finite number of players): if `aᴺ` is a stage Nash equilibrium and the pure profile `a` gives
every player more than `uᵢ(aᴺ)`, then for `β` close to `1` grim reversion to `aᴺ` supports `a`
forever as an SPE (Tirole's `claim_6_7_p`, MWG's Proposition 12.AA.3). -/
theorem theorem_C_7_nash_reversion {I : Type*} [Finite I] [Nonempty I] [DecidableEq I]
    {A : I → Type*} {g : I → ((i : I) → A i) → ℝ} {M : ℝ} (hg : ∀ i x, |g i x| ≤ M)
    {aN a : (i : I) → A i} (haN : IsStageNash g aN) (hgt : ∀ i, g i aN < g i a) :
    ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → δ < 1 →
      IsRepeatedSPNE g δ (nashReversion (fun _ => a) aN) ∧
      ∀ i, (1 - δ) * osValue (stageU g) δ (nashReversion (fun _ => a) aN) [] i = g i a :=
  TIO.DynamicPriceCompetition.claim_6_7_p hg haN hgt

/-- **The threshold in the proof of Theorem C.7** (Acemoglu, MS p. 1188): if `mᵢ < vᵢ` and the
best deviation payoff satisfies `dᵢ ≥ mᵢ`, then `vᵢ/(1 − β) ≥ dᵢ + βmᵢ/(1 − β)` for all
`β ∈ [β̄ᵢ, 1)` with `β̄ᵢ = max(0, (dᵢ − vᵢ)/(dᵢ − mᵢ)) < 1`. -/
theorem theorem_C_7_proof_threshold {v d m : ℝ} (hmv : m < v) (hmd : m ≤ d) :
    ∃ β₀ < 1, 0 ≤ β₀ ∧ ∀ β, β₀ ≤ β → β < 1 → d + β * m / (1 - β) ≤ v / (1 - β) := by
  refine ⟨max 0 ((d - v) / (d - m)), ?_, le_max_left _ _, fun β hβ hβ1 => ?_⟩
  · rcases hmd.lt_or_eq with h | h
    · refine max_lt one_pos ?_
      rw [div_lt_one (by linarith)]; linarith
    · rw [h, sub_self, div_zero, max_self]; exact one_pos
  · have h1 : 0 < 1 - β := by linarith
    have hβ0 : 0 ≤ β := le_trans (le_max_left _ _) hβ
    rw [← sub_nonneg]
    have e : v / (1 - β) - (d + β * m / (1 - β)) = (v - d * (1 - β) - β * m) / (1 - β) := by
      field_simp; ring
    rw [e]
    refine div_nonneg ?_ h1.le
    rcases hmd.lt_or_eq with h | h
    · have := le_trans (le_max_right _ _) hβ
      rw [div_le_iff₀ (by linarith)] at this
      nlinarith
    · rw [← h]; nlinarith

end FolkMutualMinmax

section FolkThreePlayer

/-- The three-player game of Fudenberg and Maskin (1986): each player chooses `true` or `false`;
all get `1` if the three choices agree and `0` otherwise. -/
noncomputable def folk_fmGame (_ : Fin 3) (x : Fin 3 → Bool) : ℝ :=
  if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0

theorem folk_fmGame_bound (i : Fin 3) (x : Fin 3 → Bool) : |folk_fmGame i x| ≤ 1 := by
  unfold folk_fmGame; split_ifs <;> norm_num

theorem folk_fmGame_nonneg (i : Fin 3) (x : Fin 3 → Bool) : 0 ≤ folk_fmGame i x := by
  unfold folk_fmGame; split_ifs <;> norm_num

/-- The rivals of `i` disagree under `folk_fmSplit i` (player `i + 1` plays `true`, the others
`false`). -/
def folk_fmSplit (i : Fin 3) : Fin 3 → Bool := fun j => decide (j = i + 1)

/-- In the Fudenberg–Maskin game every player's pure minmax is `0`: rivals who disagree hold her
to `0` whatever she does. -/
theorem folk_fmGame_minmax (i : Fin 3) : minimaxValue folk_fmGame i = 0 := by
  have hsplit : ∀ c : Bool, folk_fmGame i (update (folk_fmSplit i) i c) = 0 := by
    intro c
    unfold folk_fmGame folk_fmSplit
    fin_cases i <;> cases c <;> simp [update, Fin.ext_iff]
  apply le_antisymm
  · have hbdd : BddBelow (Set.range fun x : Fin 3 → Bool => bestReplyValue folk_fmGame i x) :=
      ⟨-1, fun _ ⟨x, hx⟩ => hx ▸ bestReplyValue_ge folk_fmGame_bound i x⟩
    refine (ciInf_le hbdd (folk_fmSplit i)).trans ?_
    exact ciSup_le fun c => (hsplit c).le
  · refine le_ciInf fun x => ?_
    exact (folk_fmGame_nonneg i x).trans (by
      have := le_bestReplyValue folk_fmGame_bound i x (x i)
      rwa [update_eq_self] at this)

/-- Pigeonhole: whatever profile is prescribed, some player can make all three choices agree. -/
theorem folk_fmGame_someone_matches (x : Fin 3 → Bool) :
    ∃ i c, folk_fmGame i (update x i c) = 1 := by
  rcases h0 : x 0 <;> rcases h1 : x 1 <;> rcases h2 : x 2
  · exact ⟨0, false, by simp_all [folk_fmGame, update]⟩
  · exact ⟨2, false, by simp_all [folk_fmGame, update]⟩
  · exact ⟨1, false, by simp_all [folk_fmGame, update]⟩
  · exact ⟨0, true, by simp_all [folk_fmGame, update]⟩
  · exact ⟨0, false, by simp_all [folk_fmGame, update]⟩
  · exact ⟨1, true, by simp_all [folk_fmGame, update]⟩
  · exact ⟨2, true, by simp_all [folk_fmGame, update]⟩
  · exact ⟨0, true, by simp_all [folk_fmGame, update]⟩

/-- **Every pure SPE of the Fudenberg–Maskin game is efficient.** For every `β ∈ [0, 1)`, every
pure subgame perfect equilibrium gives every player the average payoff `1` after every history:
at any history some player can secure `1` today, so the lowest equilibrium continuation
payoff `α` satisfies `α ≥ (1 − β) + βα`. -/
theorem folk_fmGame_spe_value {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : OSProfile fun _ : Fin 3 => Bool} (hσ : IsRepeatedSPNE folk_fmGame δ σ)
    (h : OSHist fun _ : Fin 3 => Bool) (i : Fin 3) :
    (1 - δ) * osValue (stageU folk_fmGame) δ σ h i = 1 := by
  have h1δ : 0 < 1 - δ := by linarith
  have hu := stageU_bound (A := fun _ : Fin 3 => Bool) folk_fmGame_bound
  -- all players have the same payoff
  have hsame : ∀ h j, osValue (stageU folk_fmGame) δ σ h j =
      osValue (stageU folk_fmGame) δ σ h 0 := fun _ _ => rfl
  set V := fun h => (1 - δ) * osValue (stageU folk_fmGame) δ σ h 0 with hV
  have hbd : ∀ h, |V h| ≤ 1 := by
    intro h
    have := osValue_abs_le hδ0 hδ1 hu σ h 0
    simp only [hV, abs_mul, abs_of_pos h1δ]
    calc (1 - δ) * |osValue (stageU folk_fmGame) δ σ h 0| ≤ (1 - δ) * (1 / (1 - δ)) :=
          mul_le_mul_of_nonneg_left this h1δ.le
      _ = 1 := by field_simp
  have hbdd : BddBelow (Set.range V) :=
    ⟨-1, fun _ ⟨h, hh⟩ => hh ▸ (neg_le_of_abs_le (hbd h))⟩
  set α := ⨅ h, V h with hα
  have hos := (oneShot_deviation_principle_discounted_iff hδ0 hδ1 hu σ).1 hσ
  have hstep : ∀ h, (1 - δ) + δ * α ≤ V h := by
    intro h
    obtain ⟨j, c, hc⟩ := folk_fmGame_someone_matches (osPlay σ h)
    have := hos j h c
    simp only [stageU, hc, hsame _ j] at this
    have hαle : α ≤ V (update (osPlay σ h) j c :: h) := ciInf_le hbdd _
    simp only [hV] at hαle ⊢
    nlinarith [mul_le_mul_of_nonneg_left this h1δ.le, mul_le_mul_of_nonneg_left hαle hδ0]
  have hαge : (1 - δ) + δ * α ≤ α := le_ciInf hstep
  have hα1 : 1 ≤ α := by nlinarith
  have hle : 1 ≤ V h := hα1.trans (ciInf_le hbdd h)
  have hge : V h ≤ 1 := (abs_le.1 (hbd h)).2
  rw [hsame]
  exact le_antisymm hge hle

/-- Theorem C.7 as printed (Acemoglu, MS p. 1188), for a given stage game: every payoff vector
`v` in the convex hull `V` of the stage payoffs with `vᵢ > mᵢ` for all `i` is the average payoff
of a (pure) SPE for all `β` close to `1`. -/
def folk_printedClaim {I : Type*} [DecidableEq I] {A : I → Type*}
    (g : I → ((i : I) → A i) → ℝ) : Prop :=
  ∀ v ∈ convexHull ℝ (Set.range fun x : (i : I) → A i => fun i => g i x),
    (∀ i, minimaxValue g i < v i) → ∃ β₀ < 1, ∀ β, β₀ < β → β < 1 →
      ∃ σ : OSProfile A, IsRepeatedSPNE g β σ ∧ ∀ i, (1 - β) * osValue (stageU g) β σ [] i = v i

theorem folk_fmGame_half_mem :
    (fun _ => (1 / 2 : ℝ)) ∈ convexHull ℝ
      (Set.range fun x : Fin 3 → Bool => fun i => folk_fmGame i x) := by
  have h1 : (fun _ => (1 : ℝ)) ∈ Set.range fun x : Fin 3 → Bool => fun i => folk_fmGame i x :=
    ⟨fun _ => true, by funext i; simp [folk_fmGame]⟩
  have h0 : (fun _ => (0 : ℝ)) ∈ Set.range fun x : Fin 3 → Bool => fun i => folk_fmGame i x :=
    ⟨folk_fmSplit 0, by funext i; simp [folk_fmGame, folk_fmSplit]⟩
  have := (convex_convexHull ℝ _) (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ h0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert this using 1
  funext i
  simp

/-- **Theorem C.7 is false as printed** (Acemoglu, MS p. 1188; Fudenberg and Maskin 1986). In the
three-player game `folk_fmGame` (finite, hence compact, action sets) the minmax payoffs are `0`
and `(1/2, 1/2, 1/2)` is in the convex hull of the stage payoffs, but no pure SPE has this payoff
for any `β`: all pure SPE give `1`. -/
theorem theorem_C_7_printed_false : ¬ folk_printedClaim folk_fmGame := by
  intro H
  obtain ⟨β₀, hβ₀, hH⟩ := H _ folk_fmGame_half_mem (fun i => by
    rw [folk_fmGame_minmax]; norm_num)
  set β := max (β₀ + (1 - β₀) / 2) 0 with hβ
  have hβ1 : β < 1 := max_lt (by linarith) one_pos
  obtain ⟨σ, hσ, hval⟩ := hH β (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hβ1
  have := folk_fmGame_spe_value (le_max_right _ _) hβ1 hσ [] 0
  rw [hval 0] at this
  norm_num at this

/-- **The minmax punishment of the printed proof is not an equilibrium** (Acemoglu, proof of
Theorem C.7, MS p. 1188): in `folk_fmGame` no pure SPE ever holds a player to her minmax payoff
`mᵢ = 0`, after any history. -/
theorem theorem_C_7_proof_minmax_unsupportable {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : OSProfile fun _ : Fin 3 => Bool} (hσ : IsRepeatedSPNE folk_fmGame δ σ)
    (h : OSHist fun _ : Fin 3 => Bool) (i : Fin 3) :
    minimaxValue folk_fmGame i < (1 - δ) * osValue (stageU folk_fmGame) δ σ h i := by
  rw [folk_fmGame_spe_value hδ0 hδ1 hσ h i, folk_fmGame_minmax]
  norm_num

end FolkThreePlayer

end Acemoglu.DynamicGames

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Exercise C.1: the common-pool (tragedy of the commons) game (Acemoglu, §C.4)

`N + 1` players with utility `∑ βᵗ log cᵢ(t)` share a stock `K(t + 1) = AK(t) − ∑ᵢ cᵢ(t)`; each
period they announce consumptions, which are honoured if they sum to at most `AK` and replaced
by the equal split `AK/(N + 1)` otherwise (`commonPool_alloc`, `commonPool_next`). Throughout
`0 < β < 1`, `A > 0`, `n = N + 1`.

* `commonPool_log_max`: `log(Y − S) + κ log S` is maximised on `(0, Y)` exactly at
  `S = κY/(1 + κ)`; `commonPool_log_increase`: it increases in `c = Y − S` below `Y/(1 + κ)`.
* Part 1 (planner): the equal split is optimal (`exercise_C_1_1_equal_split`); the log-linear
  `V(K) = n/(1 − β) log K + b` satisfies the planner's Bellman equation with the unique
  maximiser `π(K) = βAK` (`exercise_C_1_1`); `V` is continuous, concave and differentiable on
  `K > 0` with `V'(K) = n/((1 − β)K)` (`exercise_C_1_1_properties`); the plan `K(t) = (βA)ᵗK(0)`
  with equal consumption `(1 − β)AK/n` attains `V(K(0))` (`exercise_C_1_1_plan_value`).
* Part 2: when the other players announce at least `AK/N` each, the stock is exhausted whatever
  player `i` announces, and `K = 0` is absorbing (`exercise_C_1_2`), so (with `log 0 = −∞`) no
  deviation is profitable.
* Part 3: choosing consumption `c` and choosing saving `S = AK − NcN(K) − c` are the same
  problem (`exercise_C_1_3`).
* Part 4: the symmetric linear MPE: `cN(K) = (1 − β)AK/(1 + N − βN)`, value
  `log K/(1 − β) + b_N`, aggregate saving `π(K) = βAK/(1 + N − βN)` (`exercise_C_1_4`); it is
  below the planner's `βAK` when `N ≥ 1` and decreases in `N` (`exercise_C_1_4_compare`).
* Part 5: if `βA > 1 > βA/(1 + N − βN)` the planner's stock grows without bound and the MPE stock
  shrinks to zero (`exercise_C_1_5`, an instance `exercise_C_1_5_instance`).
* Part 6: the trigger profile (planner consumption on path; everyone announces `AK` after a
  deviation) follows the planner path and any deviation exhausts the stock the next period
  (`exercise_C_1_6`).
* Part 7: the printed strategy `βAK/(1 + N)` does not implement the planner
  (`exercise_C_1_7_printed_false`); with `(1 − β)AK/(N + 1)` above `K(0)` it does when `βA = 1`
  (`exercise_C_1_7_path`), and no plan of a single deviator that keeps the stock at least `K(0)`
  improves any partial sum of her utility (`exercise_C_1_7_best_response`); when `βA < 1` the
  planner path enters the punishment region (`exercise_C_1_7_low`), and when `βA > 1` a
  deviator gains by consuming more (`exercise_C_1_7_high`).
-/

namespace Acemoglu.DynamicGames

open Real Finset Filter

section CommonPoolLog

/-- **The log maximisation behind Exercise C.1.** For `Y, κ > 0` and `0 < S < Y`,
`log(Y − S) + κ log S ≤ log(Y/(1 + κ)) + κ log(κY/(1 + κ))`, strictly unless
`S = κY/(1 + κ)`. -/
theorem commonPool_log_max {Y κ S : ℝ} (hY : 0 < Y) (hκ : 0 < κ) (hS0 : 0 < S) (hSY : S < Y) :
    Real.log (Y - S) + κ * Real.log S ≤ Real.log (Y / (1 + κ)) + κ * Real.log (κ * Y / (1 + κ))
    ∧ (S ≠ κ * Y / (1 + κ) →
      Real.log (Y - S) + κ * Real.log S < Real.log (Y / (1 + κ)) +
        κ * Real.log (κ * Y / (1 + κ))) := by
  set R := Y / (1 + κ) with hR
  set Ss := κ * Y / (1 + κ) with hSs
  have h1κ : 0 < 1 + κ := by linarith
  have hR0 : 0 < R := div_pos hY h1κ
  have hSs0 : 0 < Ss := div_pos (mul_pos hκ hY) h1κ
  have hYS : 0 < Y - S := by linarith
  have hl1 : Real.log (Y - S) - Real.log R = Real.log ((Y - S) / R) :=
    (Real.log_div hYS.ne' hR0.ne').symm
  have hl2 : Real.log S - Real.log Ss = Real.log (S / Ss) :=
    (Real.log_div hS0.ne' hSs0.ne').symm
  have hsum : ((Y - S) / R - 1) + κ * (S / Ss - 1) = 0 := by
    rw [hR, hSs]; field_simp; ring
  have b1 := Real.log_le_sub_one_of_pos (div_pos hYS hR0)
  have b2 := Real.log_le_sub_one_of_pos (div_pos hS0 hSs0)
  refine ⟨?_, fun hne => ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left b2 hκ.le]
  · have hne' : S / Ss ≠ 1 := by
      intro h; exact hne ((div_eq_one_iff_eq hSs0.ne').1 h)
    have b2' := Real.log_lt_sub_one_of_pos (div_pos hS0 hSs0) hne'
    nlinarith [mul_lt_mul_of_pos_left b2' hκ]

/-- **Below the unconstrained optimum, consuming more pays.** If `0 < c₀ < c < Y`, `κ ≥ 0` and
`(1 + κ)c ≤ Y`, then `log c₀ + κ log(Y − c₀) < log c + κ log(Y − c)`. -/
theorem commonPool_log_increase {Y κ c₀ c : ℝ} (hκ : 0 ≤ κ) (hc₀ : 0 < c₀) (hc : c₀ < c)
    (hcY : c < Y) (hopt : (1 + κ) * c ≤ Y) :
    Real.log c₀ + κ * Real.log (Y - c₀) < Real.log c + κ * Real.log (Y - c) := by
  have hc0 : 0 < c := by linarith
  have hYc : 0 < Y - c := by linarith
  have hYc₀ : 0 < Y - c₀ := by linarith
  -- `log(c₀/c) < c₀/c − 1` and `log((Y − c₀)/(Y − c)) ≤ (Y − c₀)/(Y − c) − 1`
  have b1 := Real.log_lt_sub_one_of_pos (div_pos hc₀ hc0)
    (by intro h; rw [div_eq_one_iff_eq hc0.ne'] at h; linarith)
  have b2 := Real.log_le_sub_one_of_pos (div_pos hYc₀ hYc)
  rw [Real.log_div hc₀.ne' hc0.ne'] at b1
  rw [Real.log_div hYc₀.ne' hYc.ne'] at b2
  have key : (c₀ / c - 1) + κ * ((Y - c₀) / (Y - c) - 1) ≤ 0 := by
    have e : (c₀ / c - 1) + κ * ((Y - c₀) / (Y - c) - 1) =
        (c - c₀) * (κ * c - (Y - c)) / (c * (Y - c)) := by
      field_simp; ring
    rw [e]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left b2 hκ]

/-- `∑ βᵗ(x + t y) = x/(1 − β) + yβ/(1 − β)²` for `0 ≤ β < 1`. -/
theorem commonPool_tsum_affine {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x y : ℝ) :
    ∑' t : ℕ, β ^ t * (x + t * y) = x / (1 - β) + y * β / (1 - β) ^ 2 := by
  have hn : ‖β‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hβ0]; exact hβ1
  have hs1 : Summable fun t : ℕ => β ^ t := summable_geometric_of_lt_one hβ0 hβ1
  have hs2 : Summable fun t : ℕ => (t : ℝ) * β ^ t := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have e : (fun t : ℕ => β ^ t * (x + t * y)) =
      fun t : ℕ => x * β ^ t + y * ((t : ℝ) * β ^ t) := by
    funext t; ring
  rw [e, (hs1.mul_left x).tsum_add (hs2.mul_left y), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one hβ0 hβ1, tsum_coe_mul_geometric_of_norm_lt_one hn]
  ring

/-- The payoff of a geometric consumption path: for `x, g, K > 0`,
`∑ βᵗ log(x gᵗ K) = (log x + log K)/(1 − β) + β log g/(1 − β)²`. -/
theorem commonPool_tsum_log_geom {β x g K : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : 0 < x)
    (hg : 0 < g) (hK : 0 < K) :
    ∑' t : ℕ, β ^ t * Real.log (x * g ^ t * K) =
      (Real.log x + Real.log K) / (1 - β) + β * Real.log g / (1 - β) ^ 2 := by
  have e : ∀ t : ℕ, Real.log (x * g ^ t * K) = (Real.log x + Real.log K) + t * Real.log g := by
    intro t
    rw [Real.log_mul (by positivity) hK.ne', Real.log_mul hx.ne' (by positivity), Real.log_pow]
    ring
  simp only [e]
  rw [commonPool_tsum_affine hβ0 hβ1]
  ring

end CommonPoolLog

section CommonPoolGame

/-- The consumption of player `i` given announcements `c`: honoured if they sum to at most `AK`,
else the equal split `AK/(N + 1)` (Acemoglu, Exercise C.1, MS p. 1189). -/
noncomputable def commonPool_alloc (N : ℕ) (A K : ℝ) (c : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    ℝ :=
  if ∑ j, c j ≤ A * K then c i else A * K / (N + 1)

/-- Next period's stock `AK − ∑ consumption`. -/
noncomputable def commonPool_next (N : ℕ) (A K : ℝ) (c : Fin (N + 1) → ℝ) : ℝ :=
  A * K - ∑ j, commonPool_alloc N A K c j

theorem commonPool_next_eq (N : ℕ) (A K : ℝ) (c : Fin (N + 1) → ℝ) :
    commonPool_next N A K c = if ∑ j, c j ≤ A * K then A * K - ∑ j, c j else 0 := by
  unfold commonPool_next commonPool_alloc
  split_ifs
  · rfl
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

/-- The planner's value `V(K) = n/(1 − β) log K + b` with `n = N + 1` and
`(1 − β)b = n log((1 − β)A/n) + nβ/(1 − β) log(βA)`. -/
noncomputable def commonPool_plannerB (A β n : ℝ) : ℝ :=
  (n * Real.log ((1 - β) * A / n) + n * (β / (1 - β)) * Real.log (β * A)) / (1 - β)

noncomputable def commonPool_plannerV (A β n K : ℝ) : ℝ :=
  n / (1 - β) * Real.log K + commonPool_plannerB A β n

/-- **Exercise C.1(1): the equal split is optimal** (Acemoglu, MS p. 1189). For positive
consumptions summing to `C`, `∑ᵢ log cᵢ ≤ n log(C/n)`. -/
theorem exercise_C_1_1_equal_split {N : ℕ} (c : Fin (N + 1) → ℝ) (hc : ∀ i, 0 < c i) :
    ∑ i, Real.log (c i) ≤ (N + 1) * Real.log ((∑ i, c i) / (N + 1)) := by
  set C := ∑ i, c i with hC
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hC0 : 0 < C := sum_pos (fun i _ => hc i) univ_nonempty
  have hm : 0 < C / (N + 1) := div_pos hC0 hn
  have hb : ∀ i, Real.log (c i) - Real.log (C / (N + 1)) ≤ c i / (C / (N + 1)) - 1 := by
    intro i
    rw [← Real.log_div (hc i).ne' hm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hc i) hm)
  have hs := sum_le_sum fun i (_ : i ∈ univ) => hb i
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have e : C / (C / (N + 1)) = N + 1 := by field_simp
  rw [← hC, e] at hs
  linarith

/-- The planner's objective in terms of saving `S`. -/
theorem commonPool_planner_rhs_eq {A β n K S : ℝ} (hβ1 : β < 1) (hn : 0 < n)
    (hSY : S < A * K) :
    n * Real.log ((A * K - S) / n) + β * commonPool_plannerV A β n S =
      n * (Real.log (A * K - S) + β / (1 - β) * Real.log S) +
        (β * commonPool_plannerB A β n - n * Real.log n) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [Real.log_div (by linarith) hn.ne', commonPool_plannerV]
  field_simp
  ring

/-- **Exercise C.1(1): the planner's Bellman equation** (Acemoglu, MS p. 1189). With `n = N + 1`
equal shares, the log-linear `V` satisfies, for `K > 0` and every saving `S ∈ (0, AK)`,
`n log((AK − S)/n) + βV(S) ≤ V(K)`, with equality at the saving function `π(K) = βAK`, and
strict inequality for every other `S`. -/
theorem exercise_C_1_1 {A β K : ℝ} (N : ℕ) (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K) :
    (∀ S, 0 < S → S < A * K →
      (N + 1) * Real.log ((A * K - S) / (N + 1)) + β * commonPool_plannerV A β (N + 1) S ≤
        commonPool_plannerV A β (N + 1) K) ∧
    (N + 1) * Real.log ((A * K - β * A * K) / (N + 1)) +
        β * commonPool_plannerV A β (N + 1) (β * A * K) = commonPool_plannerV A β (N + 1) K ∧
    (∀ S, 0 < S → S < A * K → S ≠ β * A * K →
      (N + 1) * Real.log ((A * K - S) / (N + 1)) + β * commonPool_plannerV A β (N + 1) S <
        commonPool_plannerV A β (N + 1) K) := by
  set n : ℝ := N + 1 with hndef
  have hn : 0 < n := by positivity
  have h1 : 0 < 1 - β := by linarith
  set κ := β / (1 - β) with hκ
  have hκ0 : 0 < κ := div_pos hβ0 h1
  have hY : 0 < A * K := mul_pos hA hK
  have e1 : A * K / (1 + κ) = (1 - β) * A * K := by rw [hκ]; field_simp; ring
  have e2 : κ * (A * K) / (1 + κ) = β * A * K := by rw [hκ]; field_simp; ring
  -- the value at the optimum
  have hV : n * (Real.log ((1 - β) * A * K) + κ * Real.log (β * A * K)) +
      (β * commonPool_plannerB A β n - n * Real.log n) = commonPool_plannerV A β n K := by
    have l1 : Real.log ((1 - β) * A * K) = Real.log ((1 - β) * A) + Real.log K :=
      Real.log_mul (by positivity) hK.ne'
    have l2 : Real.log (β * A * K) = Real.log (β * A) + Real.log K :=
      Real.log_mul (by positivity) hK.ne'
    have l3 : Real.log ((1 - β) * A / n) = Real.log ((1 - β) * A) - Real.log n :=
      Real.log_div (by positivity) hn.ne'
    rw [l1, l2, commonPool_plannerV, commonPool_plannerB, l3, hκ]
    field_simp
    ring
  have hSs0 : 0 < β * A * K := by positivity
  have hSsY : β * A * K < A * K := by nlinarith
  refine ⟨fun S hS0 hSY => ?_, ?_, fun S hS0 hSY hne => ?_⟩
  · rw [commonPool_planner_rhs_eq hβ1 hn hSY, ← hV]
    have := (commonPool_log_max hY hκ0 hS0 hSY).1
    rw [e1, e2] at this
    nlinarith
  · rw [commonPool_planner_rhs_eq hβ1 hn hSsY, ← hV,
      show A * K - β * A * K = (1 - β) * A * K by ring]
  · rw [commonPool_planner_rhs_eq hβ1 hn hSY, ← hV]
    have := (commonPool_log_max hY hκ0 hS0 hSY).2 (by rw [e2]; exact hne)
    rw [e1, e2] at this
    nlinarith

/-- **Exercise C.1(1): properties of `V`** (Acemoglu, MS p. 1189): on `K > 0` the planner's
value is continuous, concave and differentiable, with `V'(K) = n/((1 − β)K)`. -/
theorem exercise_C_1_1_properties {A β n : ℝ} (hβ1 : β < 1) (hn : 0 < n) :
    ContinuousOn (commonPool_plannerV A β n) (Set.Ioi 0) ∧
    ConcaveOn ℝ (Set.Ioi 0) (commonPool_plannerV A β n) ∧
    ∀ K, 0 < K → HasDerivAt (commonPool_plannerV A β n) (n / (1 - β) / K) K := by
  have hc : 0 ≤ n / (1 - β) := div_nonneg hn.le (by linarith)
  refine ⟨?_, ?_, fun K hK => ?_⟩
  · refine ContinuousOn.add (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
    exact Real.continuousOn_log.mono fun x hx => (ne_of_gt (Set.mem_Ioi.1 hx))
  · have := (strictConcaveOn_log_Ioi.concaveOn.smul hc).add_const (commonPool_plannerB A β n)
    exact this
  · have := ((Real.hasDerivAt_log hK.ne').const_mul (n / (1 - β))).add_const
      (commonPool_plannerB A β n)
    rw [div_eq_mul_inv]
    exact this

/-- **Exercise C.1(1): the planner's plan attains `V`** (Acemoglu, MS p. 1189). Saving `βAK`
gives `K(t) = (βA)ᵗK(0)`; equal consumption `(1 − β)AK(t)/n` for the `n` agents gives the total
discounted utility `V(K(0))`. -/
theorem exercise_C_1_1_plan_value {A β K₀ : ℝ} (N : ℕ) (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hK : 0 < K₀) :
    ∑' t : ℕ, β ^ t * ((N + 1) * Real.log ((1 - β) * A * ((β * A) ^ t * K₀) / (N + 1))) =
      commonPool_plannerV A β (N + 1) K₀ := by
  set n : ℝ := N + 1 with hndef
  have hn : 0 < n := by positivity
  have h1 : 0 < 1 - β := by linarith
  have e : ∀ t : ℕ, β ^ t * (n * Real.log ((1 - β) * A * ((β * A) ^ t * K₀) / n)) =
      n * (β ^ t * Real.log ((1 - β) * A / n * (β * A) ^ t * K₀)) := by
    intro t
    rw [show (1 - β) * A * ((β * A) ^ t * K₀) / n = (1 - β) * A / n * (β * A) ^ t * K₀ by ring]
    ring
  simp only [e]
  rw [tsum_mul_left, commonPool_tsum_log_geom hβ0.le hβ1 (by positivity) (by positivity) hK,
    commonPool_plannerV, commonPool_plannerB]
  field_simp
  ring

/-- **Exercise C.1(2): the uninteresting MPEs** (Acemoglu, MS p. 1189). With `N ≥ 1`, if every
player other than `i` announces at least `AK/N` (e.g. `AK`), then whatever `cᵢ ≥ 0` player `i`
announces the stock is exhausted, `K(t + 1) = 0`; and `K = 0` is absorbing, every announcement
then yields zero consumption. So all continuation payoffs are `−∞` (`log 0`) whatever `i`
does, and no deviation is profitable. -/
theorem exercise_C_1_2 {N : ℕ} (hN : 1 ≤ N) {A K : ℝ} (hA : 0 < A)
    (c : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (hci : 0 ≤ c i)
    (hothers : ∀ j, j ≠ i → A * K / N ≤ c j) :
    commonPool_next N A K c = 0 ∧
      ∀ c' : Fin (N + 1) → ℝ, (∀ j, 0 ≤ c' j) →
        (∀ j, commonPool_alloc N A 0 c' j = 0) ∧ commonPool_next N A 0 c' = 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, fun c' hc' => ?_⟩
  · have hsum : A * K ≤ ∑ j, c j := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      have hcard : (univ.erase i).card = N := by simp
      have : ∑ j ∈ univ.erase i, A * K / N ≤ ∑ j ∈ univ.erase i, c j :=
        sum_le_sum fun j hj => hothers j (ne_of_mem_erase hj)
      rw [sum_const, hcard, nsmul_eq_mul] at this
      have e : (N : ℝ) * (A * K / N) = A * K := by field_simp
      linarith
    rw [commonPool_next_eq]
    split_ifs with h
    · linarith
    · rfl
  · have hall : ∀ j, commonPool_alloc N A 0 c' j = 0 := by
      intro j
      unfold commonPool_alloc
      split_ifs with h
      · have hz := (sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ univ) => hc' j).1
          (le_antisymm (by simpa using h) (sum_nonneg fun j _ => hc' j))
        exact hz j (mem_univ j)
      · simp
    refine ⟨hall, ?_⟩
    simp [commonPool_next, hall]

/-- **Exercise C.1(3): consumption and saving** (Acemoglu, MS p. 1190, (C.5)). When the other
`N` players consume `cN(K)` and player `i` consumes `c`, the saving is
`S = AK − NcN(K) − c`, so player `i`'s problem `max_c log c + βVᴺ(AK − NcN(K) − c)` is the
problem `max_S log(AK − NcN(K) − S) + βVᴺ(S)` of (C.5). -/
theorem exercise_C_1_3 (N : ℕ) (A K β cN c : ℝ) (VN : ℝ → ℝ) :
    let S := A * K - N * cN - c
    c = A * K - N * cN - S ∧
      Real.log c + β * VN (A * K - N * cN - c) =
        Real.log (A * K - N * cN - S) + β * VN S := by
  intro S
  have e : A * K - N * cN - S = c := by simp only [S]; ring
  exact ⟨e.symm, by rw [e]⟩

/-- The symmetric MPE consumption rate `γ = (1 − β)A/(1 + N − βN)`. -/
noncomputable def commonPool_mpeGamma (A β : ℝ) (N : ℕ) : ℝ := (1 - β) * A / (1 + N - β * N)

/-- The symmetric MPE saving rate `s = βA/(1 + N − βN)`. -/
noncomputable def commonPool_mpeSave (A β : ℝ) (N : ℕ) : ℝ := β * A / (1 + N - β * N)

/-- The individual MPE value `Vᴺ(K) = log K/(1 − β) + b_N`, with
`(1 − β)b_N = log γ + β/(1 − β) log s`. -/
noncomputable def commonPool_mpeV (A β : ℝ) (N : ℕ) (K : ℝ) : ℝ :=
  Real.log K / (1 - β) +
    (Real.log (commonPool_mpeGamma A β N) +
      β / (1 - β) * Real.log (commonPool_mpeSave A β N)) / (1 - β)

theorem commonPool_mpe_den_pos {β : ℝ} (hβ1 : β < 1) (N : ℕ) : 0 < 1 + (N : ℝ) - β * N := by
  have : 0 ≤ (N : ℝ) * (1 - β) := mul_nonneg (Nat.cast_nonneg N) (by linarith)
  nlinarith

/-- **Exercise C.1(4): the symmetric continuous MPE** (Acemoglu, MS p. 1190). Let the other `N`
players consume `γK` with `γ = (1 − β)A/(1 + N − βN)` and take `Vᴺ(K) = log K/(1 − β) + b_N`.
For `K > 0`, player `i`'s resources are `(A − Nγ)K > 0`, the right side of (C.5) is at most
`Vᴺ(K)` for every saving `S ∈ (0, (A − Nγ)K)`, with equality exactly at
`S = π(K) = βAK/(1 + N − βN)`; there player `i` consumes `γK` (the guess is consistent), and
aggregate saving is `AK − (N + 1)γK = π(K)`. -/
theorem exercise_C_1_4 {A β K : ℝ} (N : ℕ) (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K) :
    let γ := commonPool_mpeGamma A β N
    let s := commonPool_mpeSave A β N
    0 < (A - N * γ) * K ∧
    (∀ S, 0 < S → S < (A - N * γ) * K →
      Real.log ((A - N * γ) * K - S) + β * commonPool_mpeV A β N S ≤ commonPool_mpeV A β N K) ∧
    Real.log ((A - N * γ) * K - s * K) + β * commonPool_mpeV A β N (s * K) =
      commonPool_mpeV A β N K ∧
    (∀ S, 0 < S → S < (A - N * γ) * K → S ≠ s * K →
      Real.log ((A - N * γ) * K - S) + β * commonPool_mpeV A β N S < commonPool_mpeV A β N K) ∧
    (A - N * γ) * K - s * K = γ * K ∧
    A * K - (N + 1) * (γ * K) = β * A * K / (1 + N - β * N) := by
  intro γ s
  have hD := commonPool_mpe_den_pos hβ1 N
  set D := 1 + (N : ℝ) - β * N with hDdef
  have h1 : 0 < 1 - β := by linarith
  have hγ : γ = (1 - β) * A / D := rfl
  have hs : s = β * A / D := rfl
  have hAN : A - N * γ = A / D := by rw [hγ]; field_simp; rw [hDdef]; ring
  have hY : 0 < (A - N * γ) * K := by rw [hAN]; positivity
  set κ := β / (1 - β) with hκ
  have hκ0 : 0 < κ := div_pos hβ0 h1
  have e1 : (A - N * γ) * K / (1 + κ) = γ * K := by
    rw [hAN, hγ, hκ]; field_simp; ring
  have e2 : κ * ((A - N * γ) * K) / (1 + κ) = s * K := by
    rw [hAN, hs, hκ]; field_simp; ring
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  have hrhs : ∀ S, 0 < S → Real.log ((A - N * γ) * K - S) + β * commonPool_mpeV A β N S =
      (Real.log ((A - N * γ) * K - S) + κ * Real.log S) +
        β * ((Real.log γ + κ * Real.log s) / (1 - β)) := by
    intro S _
    simp only [commonPool_mpeV, hκ]
    change _ + β * (_ + (Real.log γ + _ * Real.log s) / _) = _
    field_simp
    ring
  have hV : Real.log (γ * K) + κ * Real.log (s * K) +
      β * ((Real.log γ + κ * Real.log s) / (1 - β)) = commonPool_mpeV A β N K := by
    rw [Real.log_mul hγ0.ne' hK.ne', Real.log_mul hs0.ne' hK.ne']
    simp only [commonPool_mpeV, hκ]
    change _ = _ + (Real.log γ + _ * Real.log s) / _
    field_simp
    ring
  have hsK : 0 < s * K := by positivity
  have hsKY : s * K < (A - N * γ) * K := by
    rw [← e2]
    have : κ / (1 + κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    rw [mul_div_right_comm]
    exact mul_lt_of_lt_one_left hY this
  refine ⟨hY, fun S hS0 hSY => ?_, ?_, fun S hS0 hSY hne => ?_, ?_, ?_⟩
  · rw [hrhs S hS0, ← hV]
    have := (commonPool_log_max hY hκ0 hS0 hSY).1
    rw [e1, e2] at this
    linarith
  · rw [hrhs _ hsK, ← hV, ← e1, ← e2]
    congr 3
    rw [e1, e2]
    linarith [e1, e2, show (A - N * γ) * K - s * K = γ * K by
      rw [← e1, ← e2]; field_simp; ring]
  · rw [hrhs S hS0, ← hV]
    have := (commonPool_log_max hY hκ0 hS0 hSY).2 (by rw [e2]; exact hne)
    rw [e1, e2] at this
    linarith
  · rw [← e1, ← e2]; field_simp; ring
  · rw [hγ]; field_simp; rw [hDdef]; ring

/-- **Exercise C.1(4): comparison with Part 1** (Acemoglu, MS p. 1190; the printed "Part 2" is
Part 1). The MPE saving rate `βA/(1 + N − βN)` is below the planner's `βA` when `N ≥ 1`, and it
decreases strictly in the number of players. -/
theorem exercise_C_1_4_compare {A β : ℝ} (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ N : ℕ, 1 ≤ N → commonPool_mpeSave A β N < β * A) ∧
    ∀ N N' : ℕ, N < N' → commonPool_mpeSave A β N' < commonPool_mpeSave A β N := by
  have h1 : 0 < 1 - β := by linarith
  refine ⟨fun N hN => ?_, fun N N' hNN' => ?_⟩
  · have hD := commonPool_mpe_den_pos hβ1 N
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    unfold commonPool_mpeSave
    rw [div_lt_iff₀ hD]
    have : 0 < β * A * (N * (1 - β)) := by positivity
    nlinarith
  · have hD := commonPool_mpe_den_pos hβ1 N
    have hD' := commonPool_mpe_den_pos hβ1 N'
    have hlt : (N : ℝ) < N' := by exact_mod_cast hNN'
    unfold commonPool_mpeSave
    rw [div_lt_div_iff_of_pos_left (by positivity) hD' hD]
    nlinarith

/-- **Exercise C.1(5): growth versus shrinkage** (Acemoglu, MS p. 1190). If
`βA > 1 > βA/(1 + N − βN)`, the planner's stock `K(t) = (βA)ᵗK(0)` rises strictly and without
bound, while the MPE stock `K(t) = π(K(t − 1))` falls strictly to zero. -/
theorem exercise_C_1_5 {A β K₀ : ℝ} (N : ℕ) (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K₀)
    (hplan : 1 < β * A) (hmpe : commonPool_mpeSave A β N < 1) :
    StrictMono (fun t : ℕ => (β * A) ^ t * K₀) ∧
    Tendsto (fun t : ℕ => (β * A) ^ t * K₀) atTop atTop ∧
    StrictAnti (fun t : ℕ => commonPool_mpeSave A β N ^ t * K₀) ∧
    Tendsto (fun t : ℕ => commonPool_mpeSave A β N ^ t * K₀) atTop (nhds 0) := by
  have hs0 : 0 < commonPool_mpeSave A β N :=
    div_pos (by positivity) (commonPool_mpe_den_pos hβ1 N)
  refine ⟨fun s t hst => ?_, ?_, fun s t hst => ?_, ?_⟩
  · exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hplan hst) hK
  · exact (tendsto_pow_atTop_atTop_of_one_lt hplan).atTop_mul_const hK
  · exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hs0 hmpe hst) hK
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hmpe).mul_const K₀
    simpa using this

/-- **Exercise C.1(5), an instance**: `A = 3`, `β = 1/2`, `N = 2` gives `βA = 3/2 > 1` and the
MPE saving rate `3/4 < 1`, so the hypotheses of Part 5 can hold. -/
theorem exercise_C_1_5_instance :
    1 < (1 / 2 : ℝ) * 3 ∧ commonPool_mpeSave 3 (1 / 2) 2 = 3 / 4 ∧
      commonPool_mpeSave 3 (1 / 2) 2 < 1 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num [commonPool_mpeSave]

/-- **Exercise C.1(6): an SPE implementing the planner** (Acemoglu, MS p. 1190). Trigger
profile: each player announces the planner's `(1 − β)AK/(N + 1)` as long as nobody has
deviated, and `AK` after any deviation. On the path the announcements are honoured, positive,
and the stock follows `K' = βAK`; after a deviation (`N ≥ 1`) the stock is exhausted the next
period whatever the deviator announces, and stays at zero, so the deviator's payoff is `−∞`
(`log 0`), below the finite payoff of cooperating, for every `β ∈ (0, 1)`. -/
theorem exercise_C_1_6 {N : ℕ} (hN : 1 ≤ N) {A β K : ℝ} (hA : 0 < A) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hK : 0 < K) :
    (∀ i, commonPool_alloc N A K (fun _ => (1 - β) * A * K / (N + 1)) i =
        (1 - β) * A * K / (N + 1)) ∧
    0 < (1 - β) * A * K / (N + 1) ∧
    commonPool_next N A K (fun _ => (1 - β) * A * K / (N + 1)) = β * A * K ∧
    (∀ (K' : ℝ), 0 ≤ K' → ∀ (i : Fin (N + 1)) (c : ℝ), 0 ≤ c →
      commonPool_next N A K' (Function.update (fun _ => A * K') i c) = 0) := by
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hsum : ∑ _j : Fin (N + 1), (1 - β) * A * K / (N + 1) = (1 - β) * A * K := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have hle : ∑ _j : Fin (N + 1), (1 - β) * A * K / (N + 1) ≤ A * K := by
    rw [hsum]; nlinarith [mul_pos (mul_pos hβ0 hA) hK]
  refine ⟨fun i => by simp only [commonPool_alloc, hle, ↓reduceIte], by
    have : 0 < 1 - β := by linarith
    positivity, ?_, fun K' hK' i c hc => ?_⟩
  · rw [commonPool_next_eq]; simp only [hle, ↓reduceIte]; rw [hsum]; ring
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    refine (exercise_C_1_2 (K := K') hN hA _ i (by simpa using hc) fun j hj => ?_).1
    rw [Function.update_of_ne hj]
    have hAK : 0 ≤ A * K' := by positivity
    rw [div_le_iff₀ hN0]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith

/-- **Exercise C.1(7) as printed fails** (Acemoglu, MS p. 1190). With `βA = 1`, the printed
strategy `cᵢ(K) = βAK/(1 + N)` above `K(0)` leaves the aggregate saving `AK − βAK`, which is the
planner's `βAK` only if `A = 2`: for `A = 3`, `β = 1/3`, `N = 1`, `K = 1` it is `2 ≠ 1`. -/
theorem exercise_C_1_7_printed_false :
    ¬ ∀ (A β K : ℝ) (N : ℕ), 0 < β → β < 1 → β * A = 1 → 0 < K →
      A * K - (N + 1) * (β * A * K / (1 + N)) = β * A * K := by
  intro H
  have := H 3 (1 / 3) 1 1 (by norm_num) (by norm_num) (by norm_num) one_pos
  norm_num at this

/-- The corrected discontinuous Markov strategy of Exercise C.1(7): the planner's per-capita
consumption `(1 − β)AK/(N + 1)` if `K ≥ K(0)`, and `K` (grab) if `K < K(0)`. -/
noncomputable def commonPool_trigger7 (A β K₀ : ℝ) (N : ℕ) (K : ℝ) : ℝ :=
  if K₀ ≤ K then (1 - β) * A * K / (N + 1) else K

/-- **Exercise C.1(7), corrected: the path** (Acemoglu, MS p. 1190). With `βA = 1`, if all
players use `commonPool_trigger7` starting from `K(0)`, each consumes the planner's
`(1 − β)AK(0)/(N + 1)` and the stock stays at `K(0) = βAK(0)`, the planner's path. -/
theorem exercise_C_1_7_path {A β K₀ : ℝ} (N : ℕ) (hA : 0 < A) (hβA : β * A = 1)
    (hK : 0 < K₀) :
    (∀ i, commonPool_alloc N A K₀ (fun _ => commonPool_trigger7 A β K₀ N K₀) i =
      (1 - β) * A * K₀ / (N + 1)) ∧
    commonPool_next N A K₀ (fun _ => commonPool_trigger7 A β K₀ N K₀) = K₀ ∧
    β * A * K₀ = K₀ := by
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hsum : ∑ _j : Fin (N + 1), (1 - β) * A * K₀ / (N + 1) = (1 - β) * A * K₀ := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have hle : ∑ _j : Fin (N + 1), (1 - β) * A * K₀ / (N + 1) ≤ A * K₀ := by
    rw [hsum]
    have : 0 < β := by by_contra h0; push Not at h0; nlinarith
    nlinarith
  have htr : commonPool_trigger7 A β K₀ N K₀ = (1 - β) * A * K₀ / (N + 1) := by
    simp [commonPool_trigger7]
  refine ⟨fun i => by rw [htr]; simp only [commonPool_alloc, hle, ↓reduceIte], ?_,
    by rw [hβA]; ring⟩
  rw [htr, commonPool_next_eq]
  simp only [hle, ↓reduceIte]
  rw [hsum]
  linear_combination K₀ * hβA

/-- **Exercise C.1(7), corrected: no gain from deviating** (Acemoglu, MS p. 1190). Let `βA = 1`
and the other `N` players consume `γK` with `γ = (1 − β)A/(N + 1)` (their strategy while
`K ≥ K(0)`), so player `i` faces `K(t + 1) = (A − Nγ)K(t) − c(t)`. For every plan of player `i`
with positive consumption that keeps the stock at least `K(0)` (avoiding the grab), every partial
sum of her discounted utility is at most that of the equilibrium consumption `γK(0)`. The
reason: `β(A − Nγ) ≤ 1`, so saving beyond `K(0)` does not pay. -/
theorem exercise_C_1_7_best_response {A β K₀ : ℝ} (N : ℕ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβA : β * A = 1) (hK₀ : 0 < K₀) (K c : ℕ → ℝ) (hK0 : K 0 = K₀)
    (hlaw : ∀ t, K (t + 1) = (A - N * ((1 - β) * A / (N + 1))) * K t - c t)
    (hstay : ∀ t, K₀ ≤ K t) (hc : ∀ t, 0 < c t) (T : ℕ) :
    ∑ t ∈ range T, β ^ t * Real.log (c t) ≤
      ∑ t ∈ range T, β ^ t * Real.log ((1 - β) * A / (N + 1) * K₀) := by
  set γ := (1 - β) * A / (N + 1) with hγ
  set B := A - N * γ with hB
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hA1 : 1 < A := by nlinarith
  have hγ0 : 0 < γ := by rw [hγ]; apply div_pos _ hn; nlinarith
  have hγN : ((N : ℝ) + 1) * γ = (1 - β) * A := by rw [hγ]; field_simp
  have hBγ : B - 1 = γ := by
    rw [hB]; linear_combination hβA - hγN
  have hβB : β * B ≤ 1 := by
    have : β * B = 1 - β * N * γ := by rw [hB]; linear_combination hβA
    rw [this]
    have : 0 ≤ β * N * γ := by positivity
    linarith
  set cs := γ * K₀ with hcs
  have hcs0 : 0 < cs := by positivity
  -- the potential `H(T) = ∑_{t<T} β^{t+1}(c t − cs) + β^T (K T − K₀) ≤ 0`
  have hpot : ∀ T, ∑ t ∈ range T, β ^ (t + 1) * (c t - cs) + β ^ T * (K T - K₀) ≤ 0 := by
    intro T
    induction T with
    | zero => simp [hK0]
    | succ T ih =>
      rw [sum_range_succ]
      have hlawT := hlaw T
      have hD : 0 ≤ K T - K₀ := by linarith [hstay T]
      have hstep : β ^ (T + 1) * (c T - cs) + β ^ (T + 1) * (K (T + 1) - K₀) =
          β ^ T * (K T - K₀) * (β * B) := by
        rw [hlawT, hcs, ← hBγ, pow_succ]; ring
      have : β ^ T * (K T - K₀) * (β * B) ≤ β ^ T * (K T - K₀) :=
        mul_le_of_le_one_right (by positivity) hβB
      nlinarith
  have hsum0 : ∑ t ∈ range T, β ^ t * (c t - cs) ≤ 0 := by
    have h1 := hpot T
    have hKT : 0 ≤ β ^ T * (K T - K₀) := by have := hstay T; positivity
    have e : ∑ t ∈ range T, β ^ (t + 1) * (c t - cs) = β * ∑ t ∈ range T, β ^ t * (c t - cs) := by
      rw [mul_sum]; refine sum_congr rfl fun t _ => ?_; ring
    rw [e] at h1
    have : β * ∑ t ∈ range T, β ^ t * (c t - cs) ≤ 0 := by linarith
    by_contra hpos
    push Not at hpos
    have := mul_pos hβ0 hpos
    linarith
  have hterm : ∀ t, β ^ t * Real.log (c t) ≤ β ^ t * Real.log cs + β ^ t * (c t - cs) / cs := by
    intro t
    have hb := Real.log_le_sub_one_of_pos (div_pos (hc t) hcs0)
    rw [Real.log_div (hc t).ne' hcs0.ne'] at hb
    have e : (c t - cs) / cs = c t / cs - 1 := by field_simp
    have : Real.log (c t) ≤ Real.log cs + (c t - cs) / cs := by rw [e]; linarith
    have := mul_le_mul_of_nonneg_left this (pow_nonneg hβ0.le t)
    rw [mul_add, mul_div_assoc'] at this
    exact this
  calc ∑ t ∈ range T, β ^ t * Real.log (c t)
      ≤ ∑ t ∈ range T, (β ^ t * Real.log cs + β ^ t * (c t - cs) / cs) :=
        sum_le_sum fun t _ => hterm t
    _ = ∑ t ∈ range T, β ^ t * Real.log cs + (∑ t ∈ range T, β ^ t * (c t - cs)) / cs := by
        rw [sum_add_distrib, sum_div]
    _ ≤ ∑ t ∈ range T, β ^ t * Real.log cs := by
        have : (∑ t ∈ range T, β ^ t * (c t - cs)) / cs ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hsum0 hcs0.le
        linarith

/-- **Exercise C.1(7): the grab exhausts the stock** (Acemoglu, MS p. 1190). Below `K(0)` the
others announce `K` each; if `A ≤ N` this alone exceeds `AK`, so the stock is exhausted whatever
the deviator announces. -/
theorem exercise_C_1_7_grab {N : ℕ} (hN : 1 ≤ N) {A K : ℝ} (hA : 0 < A) (hAN : A ≤ N)
    (hK : 0 ≤ K) (i : Fin (N + 1)) (c : ℝ) (hc : 0 ≤ c) :
    commonPool_next N A K (Function.update (fun _ => K) i c) = 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine (exercise_C_1_2 (K := K) hN hA _ i (by simpa using hc) fun j hj => ?_).1
  rw [Function.update_of_ne hj, div_le_iff₀ hN0]
  nlinarith

/-- **Exercise C.1(7) fails when `βA < 1`** (Acemoglu, MS p. 1190): the planner's stock
`βAK(0)` falls below `K(0)` immediately, into the region where the strategy prescribes the
grab instead of the planner's consumption. -/
theorem exercise_C_1_7_low {A β K₀ : ℝ} (hβA : β * A < 1) (hK : 0 < K₀) : β * A * K₀ < K₀ := by
  nlinarith

/-- **Exercise C.1(7) fails when `βA > 1`** (Acemoglu, MS p. 1190). Let the others consume
`γK` with `γ = (1 − β)A/(N + 1)` (`N ≥ 1`) and suppose everyone cooperates from any stock at
least `K(0)`; since the cooperative stock `(βA)ᵗK'` grows, the continuation value of
cooperating from `K' ≥ K(0)` is `W(K') = ∑ βᵗ log(γ(βA)ᵗK')`. At `K = K(0)` player `i` has a
consumption `c > γK(0)` that keeps the stock at least `K(0)` and gives a strictly higher payoff
`log c + βW(K')`, so the strategy is not an equilibrium. -/
theorem exercise_C_1_7_high {A β K₀ : ℝ} (N : ℕ) (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβA : 1 < β * A) (hK : 0 < K₀) :
    let γ := (1 - β) * A / (N + 1)
    let Y := (A - N * γ) * K₀
    let W := fun K' : ℝ => ∑' t : ℕ, β ^ t * Real.log (γ * (β * A) ^ t * K')
    ∃ c, γ * K₀ < c ∧ K₀ ≤ Y - c ∧
      Real.log (γ * K₀) + β * W (Y - γ * K₀) < Real.log c + β * W (Y - c) := by
  intro γ Y W
  have hn : (0 : ℝ) < N + 1 := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 < 1 - β := by linarith
  have hA : 0 < A := by nlinarith
  have hγ0 : 0 < γ := by positivity
  have hγN : ((N : ℝ) + 1) * γ = (1 - β) * A := by simp only [γ]; field_simp
  have hYeq : Y - γ * K₀ = β * A * K₀ := by
    simp only [Y]; linear_combination (-K₀) * hγN
  set κ := β / (1 - β) with hκ
  have hκ0 : 0 < κ := div_pos hβ0 h1
  -- the unconstrained optimum `c* = (1 − β)Y` exceeds `γK₀`
  have hY : 0 < Y := by
    have : γ * K₀ < Y := by nlinarith
    nlinarith
  have hcstar : γ * K₀ < (1 - β) * Y := by
    have e : (1 - β) * Y - γ * K₀ = β * N * γ * K₀ := by
      simp only [Y]; linear_combination (-K₀) * hγN
    have : 0 < β * N * γ * K₀ := by
      have : (0 : ℝ) < N := by linarith
      positivity
    linarith
  set c := min ((1 - β) * Y) (Y - K₀) with hc
  have hc1 : γ * K₀ < c := lt_min hcstar (by nlinarith)
  have hc2 : c ≤ Y - K₀ := min_le_right _ _
  have hcY : c < Y := by linarith
  have hopt : (1 + κ) * c ≤ Y := by
    have : c ≤ (1 - β) * Y := min_le_left _ _
    have e : (1 + κ) * ((1 - β) * Y) = Y := by rw [hκ]; field_simp; ring
    nlinarith
  have hinc := commonPool_log_increase hκ0.le (by positivity) hc1 hcY hopt
  have hW : ∀ K', 0 < K' → β * W K' = κ * Real.log K' +
      β * (Real.log γ / (1 - β) + β * Real.log (β * A) / (1 - β) ^ 2) := by
    intro K' hK'
    simp only [W]
    rw [commonPool_tsum_log_geom hβ0.le hβ1 hγ0 (by positivity) hK', hκ]
    field_simp
    ring
  refine ⟨c, hc1, by linarith, ?_⟩
  rw [hW _ (by linarith), hW _ (by linarith)]
  linarith

end CommonPoolGame

end Acemoglu.DynamicGames

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# The worst SPE payoff is attained (Acemoglu, Theorem C.5, §C.2)

Acemoglu, *Introduction to Modern Economic Growth*, (C.3) and Theorem C.5, MS p. 1186. The book
writes `U_i^N(k)` in (C.3) as a minimum over subgame perfect equilibria; `theorem_C_5` assumes it
is attained. Here we prove the attainment for every game of the project (finite players, finite
actions, finite states, discounting), following the compactness argument behind Abreu (1988):

* `dynGame_Profiles`: the feasible (mixed, behavioural) profiles, a subset of the product space
  `∀ i, histories → states → (A i → ℝ)`; `dynGame_isCompact_profiles`: it is compact in the
  product topology (Tychonoff, `isCompact_univ_pi`; histories are countably many but no
  countability is needed).
* `dynGame_continuous_ex`: every expected period payoff is continuous in the profile (it depends
  on finitely many coordinates); `dynGame_continuousOn_U`: the discounted payoff (C.1) is
  continuous on the feasible profiles (uniform convergence of the discounted series,
  `continuousOn_tsum`), and so is the payoff of a fixed unilateral deviation
  (`dynGame_continuousOn_U_update`).
* `dynGame_isClosed_SigmaStar`, `dynGame_isCompact_SigmaStar`: the set `Σ*` of SPE profiles is
  closed, hence compact.
* `dynGame_spe_reroot`: an SPE re-rooted at a history is an SPE (the subgame after a history is
  the game itself), so `U_i^N(k)` is the infimum over SPE of the payoff from the empty history
  (`dynGame_UN_set_eq_image`).
* `dynGame_UN_attained_of_spe`: if an SPE exists, `U_i^N(k)` is attained;
  `dynGame_UN_attained`: with nonempty action sets it is always attained (an SPE exists by
  `theorem_C_3`).
* `theorem_C_5_unconditional`: Theorem C.5 without the attainment hypothesis (the pure SPE `σ*`
  in its hypothesis supplies the nonemptiness of `Σ*`).
-/

namespace Acemoglu.DynamicGames

open Finset Set

variable {ι : Type} {A : ι → Type} {K : Type} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] [Fintype K] [DecidableEq K]

/-! ### Compactness of the feasible profiles -/

/-- The set of feasible (mixed, history-dependent) strategy profiles, `S`. -/
def dynGame_Profiles (ι : Type) (A : ι → Type) (K : Type) [∀ i, Fintype (A i)] :
    Set (dynGame_Prof A K) :=
  {σ | dynGame_ValidProf σ}

omit [Fintype ι] [DecidableEq ι] [(i : ι) → DecidableEq (A i)] [Fintype K] [DecidableEq K] in
/-- The feasible profiles form a compact set in the product topology (Tychonoff). -/
theorem dynGame_isCompact_profiles : IsCompact (dynGame_Profiles ι A K) := by
  have : dynGame_Profiles ι A K = Set.univ.pi fun i => Set.univ.pi fun (_ : dynGame_Hist A K) =>
      Set.univ.pi fun (_ : K) => {α : A i → ℝ | dynGame_IsDist α} := by
    ext σ; simp [dynGame_Profiles, dynGame_ValidProf, dynGame_Valid]
  rw [this]
  exact isCompact_univ_pi fun i => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    markovGame_isCompact_dist (A i)

/-! ### Continuity of payoffs in the profile -/

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- Each expected period payoff depends continuously on the profile (product topology). -/
theorem dynGame_continuous_ex (G : DynGame ι A K) (i : ι) (s : ℕ) :
    ∀ h k, Continuous fun σ : dynGame_Prof A K => dynGame_ex G σ i s h k := by
  induction s with
  | zero =>
      intro h k
      simp only [dynGame_ex, dynGame_prob]
      fun_prop
  | succ s ih =>
      intro h k
      simp only [dynGame_ex, dynGame_prob]
      refine continuous_finsetSum _ fun a _ => Continuous.mul (by fun_prop) ?_
      exact continuous_finsetSum _ fun k' _ => continuous_const.mul (ih _ _)

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- The discounted payoff (C.1) is continuous on the feasible profiles: the discounted series
converges uniformly there. -/
theorem dynGame_continuousOn_U (G : DynGame ι A K) (i : ι) (h : dynGame_Hist A K) (k : K) :
    ContinuousOn (fun σ => dynGame_U G σ i h k) (dynGame_Profiles ι A K) := by
  unfold dynGame_U
  refine continuousOn_tsum (u := fun s => dynGame_bound G i * G.β ^ s)
    (fun s => (continuous_const.mul (dynGame_continuous_ex G i s h k)).continuousOn)
    ((summable_geometric_of_lt_one G.β_pos.le G.β_lt_one).mul_left _) fun s σ hσ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos G.β_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (dynGame_abs_ex_le G hσ i s h k) (pow_nonneg G.β_pos.le s)

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- The payoff of a fixed feasible unilateral deviation `τ` is continuous on the feasible
profiles. -/
theorem dynGame_continuousOn_U_update (G : DynGame ι A K) (i : ι) {τ : dynGame_Strat A K i}
    (hτ : dynGame_Valid τ) (h : dynGame_Hist A K) (k : K) :
    ContinuousOn (fun σ => dynGame_U G (Function.update σ i τ) i h k)
      (dynGame_Profiles ι A K) :=
  (dynGame_continuousOn_U G i h k).comp (continuous_id.update i continuous_const).continuousOn
    fun _ hσ => dynGame_validProf_update hσ i hτ

/-! ### The set of SPE profiles is compact -/

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- `Σ*` is the set of feasible profiles at which no feasible unilateral deviation is
profitable after any history. -/
theorem dynGame_SigmaStar_eq (G : DynGame ι A K) :
    dynGame_SigmaStar G = dynGame_Profiles ι A K ∩
      ⋂ i, ⋂ h, ⋂ k, ⋂ τ : {τ : dynGame_Strat A K i // dynGame_Valid τ},
        {σ | σ ∈ dynGame_Profiles ι A K ∧
          dynGame_U G (Function.update σ i τ.1) i h k ≤ dynGame_U G σ i h k} := by
  ext σ
  simp only [dynGame_SigmaStar, definition_C_1, dynGame_BR, Function.update_eq_self,
    Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, dynGame_Profiles]
  constructor
  · rintro ⟨hv, hb⟩
    exact ⟨hv, fun i h k τ hτ => ⟨hv, (hb i h k).2 τ hτ⟩⟩
  · rintro ⟨hv, hb⟩
    exact ⟨hv, fun i h k => ⟨hv i, fun τ hτ => (hb i h k τ hτ).2⟩⟩

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- The set `Σ*` of SPE profiles is closed in the product topology. -/
theorem dynGame_isClosed_SigmaStar (G : DynGame ι A K) : IsClosed (dynGame_SigmaStar G) := by
  have hP : IsClosed (dynGame_Profiles ι A K) := dynGame_isCompact_profiles.isClosed
  rw [dynGame_SigmaStar_eq]
  refine hP.inter (isClosed_iInter fun i => isClosed_iInter fun h => isClosed_iInter fun k =>
    isClosed_iInter fun τ => ?_)
  exact hP.isClosed_le (dynGame_continuousOn_U_update G i τ.2 h k)
    (dynGame_continuousOn_U G i h k)

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- The set `Σ*` of SPE profiles is compact in the product topology. -/
theorem dynGame_isCompact_SigmaStar (G : DynGame ι A K) : IsCompact (dynGame_SigmaStar G) :=
  dynGame_isCompact_profiles.of_isClosed_subset (dynGame_isClosed_SigmaStar G)
    fun _ hσ => hσ.1

/-! ### Subgames: re-rooting an SPE -/

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- An SPE re-rooted at a history `h` is an SPE: a deviation in the re-rooted game is a
deviation after histories extending `h` in the original game. -/
theorem dynGame_spe_reroot (G : DynGame ι A K) {σ : dynGame_Prof A K} (hσ : definition_C_1 G σ)
    (h : dynGame_Hist A K) : definition_C_1 G (dynGame_reroot σ h) := by
  classical
  refine ⟨dynGame_valid_reroot hσ.1 h, fun i g k => ⟨dynGame_valid_reroot hσ.1 h i,
    fun τ' hτ' => ?_⟩⟩
  rw [Function.update_eq_self]
  set τ'' : dynGame_Strat A K i := fun l kk =>
    if h <:+ l then τ' (l.take (l.length - h.length)) kk else σ i l kk with hτ''
  have hv : dynGame_Valid τ'' := by
    intro l kk
    simp only [hτ'']
    split_ifs
    · exact hτ' _ _
    · exact hσ.1 i l kk
  have hag : ∀ j g' kk, True → Function.update σ i τ'' j (g' ++ h) kk =
      Function.update (dynGame_reroot σ h) i τ' j (g' ++ []) kk := by
    intro j g' kk _
    by_cases hj : j = i
    · subst hj
      simp [hτ'', List.suffix_append]
    · simp [Function.update_of_ne hj, dynGame_reroot]
  have hag2 : ∀ j g' kk, True → σ j (g' ++ h) kk = dynGame_reroot σ h j (g' ++ []) kk := by
    intro j g' kk _
    simp [dynGame_reroot]
  have k1 := dynGame_U_reroot G i h [] (fun _ _ => True) (fun _ _ _ _ _ => trivial) hag g k
    trivial
  have k2 := dynGame_U_reroot G i h [] (fun _ _ => True) (fun _ _ _ _ _ => trivial) hag2 g k
    trivial
  simp only [List.append_nil] at k1 k2
  rw [← k1, ← k2]
  exact dynGame_spe_le G hσ i (g ++ h) k hv

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- The set in (C.3) is the image of `Σ*` under the payoff from the empty history. -/
theorem dynGame_UN_set_eq_image (G : DynGame ι A K) (i : ι) (k : K) :
    {v | ∃ σ h, definition_C_1 G σ ∧ dynGame_U G σ i h k = v} =
      (fun σ => dynGame_U G σ i [] k) '' dynGame_SigmaStar G := by
  ext v
  constructor
  · rintro ⟨σ, h, hσ, rfl⟩
    exact ⟨dynGame_reroot σ h, dynGame_spe_reroot G hσ h, (dynGame_U_reroot_nil G σ i h k).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, [], hσ, rfl⟩

/-! ### Attainment of `U_i^N(k)` and Theorem C.5 without the extra hypothesis -/

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- Acemoglu, (C.3), MS p. 1186: if some SPE exists, the minimum SPE payoff `U_i^N(k)` is
attained, at an SPE and the empty history (compactness of `Σ*` and continuity of payoffs). -/
theorem dynGame_UN_attained_of_spe (G : DynGame ι A K) {σ₀ : dynGame_Prof A K}
    (hσ₀ : definition_C_1 G σ₀) (i : ι) (k : K) :
    ∃ σ h, definition_C_1 G σ ∧ dynGame_U G σ i h k = dynGame_UN G i k := by
  have hc : IsCompact ((fun σ => dynGame_U G σ i [] k) '' dynGame_SigmaStar G) :=
    (dynGame_isCompact_SigmaStar G).image_of_continuousOn
      ((dynGame_continuousOn_U G i [] k).mono fun _ hσ => hσ.1)
  have hne : ((fun σ => dynGame_U G σ i [] k) '' dynGame_SigmaStar G).Nonempty :=
    ⟨_, σ₀, hσ₀, rfl⟩
  obtain ⟨σ, hσ, hv⟩ := hc.sInf_mem hne
  refine ⟨σ, [], hσ, ?_⟩
  rw [dynGame_UN, dynGame_UN_set_eq_image]
  exact hv

omit [(i : ι) → DecidableEq (A i)] [DecidableEq K] in
/-- Acemoglu, (C.3), MS p. 1186: in every game of the project with nonempty action sets the
minimum SPE payoff `U_i^N(k)` is attained (an SPE exists by `theorem_C_3`). This is the
attainment hypothesis of `theorem_C_5`. -/
theorem dynGame_UN_attained (G : DynGame ι A K) [∀ i, Nonempty (A i)] :
    ∀ i k, ∃ σ h, definition_C_1 G σ ∧ dynGame_U G σ i h k = dynGame_UN G i k := by
  obtain ⟨σ₀, hσ₀⟩ := theorem_C_3 G
  exact dynGame_UN_attained_of_spe G hσ₀

omit [DecidableEq K] in
/-- **Theorem C.5** (punishment with the worst equilibrium; Acemoglu, MS p. 1186), with no
attainment hypothesis: if `σ*` is a pure SPE, there is an SPE `σ**` that coincides with `σ*`
(with the same payoffs) on the equilibrium path and gives a player `i` who is the first to
deviate the continuation payoff `U_i^N(k)`, `k` being the state after the deviation. The
minimum in (C.3) is attained by `dynGame_UN_attained_of_spe`, `σ*` itself witnessing that
`Σ*` is nonempty. -/
theorem theorem_C_5_unconditional (G : DynGame ι A K) {s : ∀ i, dynGame_Hist A K → K → A i}
    (hs : definition_C_1 G (dynGame_pure s)) :
    ∃ σ₂ : dynGame_Prof A K, definition_C_1 G σ₂ ∧
      (∀ l kk, dynGame_dev s l = none → ∀ j,
        σ₂ j l kk = dynGame_pure s j l kk ∧
        dynGame_U G σ₂ j l kk = dynGame_U G (dynGame_pure s) j l kk) ∧
      ∀ i h k₀ (a : ∀ j, A j) k', dynGame_dev s h = none → a i ≠ s i h k₀ →
        (∀ j, j ≠ i → a j = s j h k₀) → dynGame_U G σ₂ i ((a, k₀) :: h) k' = dynGame_UN G i k' :=
  theorem_C_5 G hs (dynGame_UN_attained_of_spe G hs)

end Acemoglu.DynamicGames

set_option linter.style.longLine false
#print axioms Acemoglu.DynamicGames.DynGame
#print axioms Acemoglu.DynamicGames.DynGame.mk
#print axioms Acemoglu.DynamicGames.DynGame.u
#print axioms Acemoglu.DynamicGames.DynGame.q
#print axioms Acemoglu.DynamicGames.DynGame.q_nonneg
#print axioms Acemoglu.DynamicGames.DynGame.q_sum
#print axioms Acemoglu.DynamicGames.DynGame.β
#print axioms Acemoglu.DynamicGames.DynGame.β_pos
#print axioms Acemoglu.DynamicGames.DynGame.β_lt_one
#print axioms Acemoglu.DynamicGames.dynGame_Hist
#print axioms Acemoglu.DynamicGames.dynGame_Strat
#print axioms Acemoglu.DynamicGames.dynGame_Prof
#print axioms Acemoglu.DynamicGames.dynGame_IsDist
#print axioms Acemoglu.DynamicGames.dynGame_Valid
#print axioms Acemoglu.DynamicGames.dynGame_ValidProf
#print axioms Acemoglu.DynamicGames.dynGame_dirac
#print axioms Acemoglu.DynamicGames.dynGame_isDist_dirac
#print axioms Acemoglu.DynamicGames.dynGame_pure
#print axioms Acemoglu.DynamicGames.dynGame_valid_pure
#print axioms Acemoglu.DynamicGames.dynGame_prob
#print axioms Acemoglu.DynamicGames.dynGame_prob_nonneg
#print axioms Acemoglu.DynamicGames.dynGame_sum_prob
#print axioms Acemoglu.DynamicGames.dynGame_prob_update
#print axioms Acemoglu.DynamicGames.dynGame_prob_update_eq_sum
#print axioms Acemoglu.DynamicGames.dynGame_prob_dirac
#print axioms Acemoglu.DynamicGames.dynGame_isDist_update
#print axioms Acemoglu.DynamicGames.dynGame_bound
#print axioms Acemoglu.DynamicGames.dynGame_abs_u_le
#print axioms Acemoglu.DynamicGames.dynGame_bound_nonneg
#print axioms Acemoglu.DynamicGames.dynGame_ex
#print axioms Acemoglu.DynamicGames.dynGame_U
#print axioms Acemoglu.DynamicGames.equation_C_1
#print axioms Acemoglu.DynamicGames.equation_C_2
#print axioms Acemoglu.DynamicGames.dynGame_abs_ex_le
#print axioms Acemoglu.DynamicGames.dynGame_summable
#print axioms Acemoglu.DynamicGames.dynGame_abs_U_le
#print axioms Acemoglu.DynamicGames.dynGame_U_rec
#print axioms Acemoglu.DynamicGames.dynGame_ex_reroot
#print axioms Acemoglu.DynamicGames.dynGame_U_reroot
#print axioms Acemoglu.DynamicGames.dynGame_reroot
#print axioms Acemoglu.DynamicGames.dynGame_valid_reroot
#print axioms Acemoglu.DynamicGames.dynGame_U_reroot_nil
#print axioms Acemoglu.DynamicGames.dynGame_BR
#print axioms Acemoglu.DynamicGames.dynGame_BR_update
#print axioms Acemoglu.DynamicGames.definition_C_1
#print axioms Acemoglu.DynamicGames.dynGame_spe_le
#print axioms Acemoglu.DynamicGames.markovGame_Valid
#print axioms Acemoglu.DynamicGames.markovGame_ext
#print axioms Acemoglu.DynamicGames.markovGame_valid_ext
#print axioms Acemoglu.DynamicGames.markovGame_U_hist
#print axioms Acemoglu.DynamicGames.definition_C_2
#print axioms Acemoglu.DynamicGames.dynGame_mpe_isSPE
#print axioms Acemoglu.DynamicGames.dynGame_SigmaStar
#print axioms Acemoglu.DynamicGames.dynGame_SigmaHat
#print axioms Acemoglu.DynamicGames.dynGame_SigmaHatExt
#print axioms Acemoglu.DynamicGames.theorem_C_4
#print axioms Acemoglu.DynamicGames.dynGame_validProf_update
#print axioms Acemoglu.DynamicGames.dynGame_update_apply_hist
#print axioms Acemoglu.DynamicGames.dynGame_osd
#print axioms Acemoglu.DynamicGames.dynGame_valid_osd
#print axioms Acemoglu.DynamicGames.dynGame_Qval
#print axioms Acemoglu.DynamicGames.dynGame_U_osd_cont
#print axioms Acemoglu.DynamicGames.dynGame_U_osd
#print axioms Acemoglu.DynamicGames.dynGame_sum_prob_update_mul
#print axioms Acemoglu.DynamicGames.dynGame_oneStage_player
#print axioms Acemoglu.DynamicGames.theorem_C_1
#print axioms Acemoglu.DynamicGames.theorem_C_1_mpe
#print axioms Acemoglu.DynamicGames.markovGame_V
#print axioms Acemoglu.DynamicGames.markovGame_Q
#print axioms Acemoglu.DynamicGames.markovGame_Qval_eq
#print axioms Acemoglu.DynamicGames.markovGame_V_rec
#print axioms Acemoglu.DynamicGames.markovGame_br_iff_bellman
#print axioms Acemoglu.DynamicGames.markovGame_mpe_iff_bellman
#print axioms Acemoglu.DynamicGames.markovGame_MDP
#print axioms Acemoglu.DynamicGames.markovGame_MDP_B
#print axioms Acemoglu.DynamicGames.markovGame_updPure
#print axioms Acemoglu.DynamicGames.markovGame_valid_updPure
#print axioms Acemoglu.DynamicGames.markovGame_updPure_apply
#print axioms Acemoglu.DynamicGames.markovGame_V_updPure
#print axioms Acemoglu.DynamicGames.lemma_C_1
#print axioms Acemoglu.DynamicGames.dynGame_BR_nonempty
#print axioms Acemoglu.DynamicGames.markovGame_T
#print axioms Acemoglu.DynamicGames.markovGame_V_eq_T
#print axioms Acemoglu.DynamicGames.markovGame_abs_T_sub_le
#print axioms Acemoglu.DynamicGames.markovGame_abs_V_sub_le
#print axioms Acemoglu.DynamicGames.markovGame_continuous_T
#print axioms Acemoglu.DynamicGames.markovGame_Profiles
#print axioms Acemoglu.DynamicGames.markovGame_continuousOn_V
#print axioms Acemoglu.DynamicGames.markovGame_continuousOn_Q
#print axioms Acemoglu.DynamicGames.markovGame_isCompact_dist
#print axioms Acemoglu.DynamicGames.markovGame_isCompact_profiles
#print axioms Acemoglu.DynamicGames.markovGame_isDist_combo
#print axioms Acemoglu.DynamicGames.markovGame_convex_profiles
#print axioms Acemoglu.DynamicGames.markovGame_F
#print axioms Acemoglu.DynamicGames.theorem_C_2
#print axioms Acemoglu.DynamicGames.theorem_C_3
#print axioms Acemoglu.DynamicGames.dynGame_dev
#print axioms Acemoglu.DynamicGames.dynGame_dev_cons_none
#print axioms Acemoglu.DynamicGames.dynGame_dev_cons_some
#print axioms Acemoglu.DynamicGames.dynGame_dev_append
#print axioms Acemoglu.DynamicGames.dynGame_dev_spec
#print axioms Acemoglu.DynamicGames.dynGame_oldest
#print axioms Acemoglu.DynamicGames.dynGame_oldest_cons
#print axioms Acemoglu.DynamicGames.dynGame_punish
#print axioms Acemoglu.DynamicGames.dynGame_punish_onPath
#print axioms Acemoglu.DynamicGames.dynGame_punish_phase
#print axioms Acemoglu.DynamicGames.dynGame_punish_U_phase
#print axioms Acemoglu.DynamicGames.dynGame_valid_punish
#print axioms Acemoglu.DynamicGames.dynGame_punish_ex_onPath
#print axioms Acemoglu.DynamicGames.dynGame_punish_U_onPath
#print axioms Acemoglu.DynamicGames.dynGame_choose_unilateral
#print axioms Acemoglu.DynamicGames.dynGame_Qval_pure
#print axioms Acemoglu.DynamicGames.dynGame_punish_spe
#print axioms Acemoglu.DynamicGames.dynGame_UN
#print axioms Acemoglu.DynamicGames.equation_C_3
#print axioms Acemoglu.DynamicGames.dynGame_UN_le
#print axioms Acemoglu.DynamicGames.theorem_C_5
#print axioms Acemoglu.DynamicGames.dynGame_UM
#print axioms Acemoglu.DynamicGames.dynGame_bddAbove_dev
#print axioms Acemoglu.DynamicGames.dynGame_UM_le_iSup
#print axioms Acemoglu.DynamicGames.dynGame_UM_le_spe
#print axioms Acemoglu.DynamicGames.dynGame_MinmaxPunishment
#print axioms Acemoglu.DynamicGames.theorem_C_6
#print axioms Acemoglu.DynamicGames.dynGame_sum_prob_marginal
#print axioms Acemoglu.DynamicGames.dynGame_cexGame
#print axioms Acemoglu.DynamicGames.dynGame_cexTrue
#print axioms Acemoglu.DynamicGames.dynGame_cexFalse
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_ex_zero
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_ex_succ
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_U_players
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_ex_le_one
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_ex_const
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_U_const
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_U_le
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_spe
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_spe_ge
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_UM_nonpos
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_not_minmaxPunishment
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_UN_attained
#print axioms Acemoglu.DynamicGames.dynGame_cexGame_theorem_C_5
#print axioms Acemoglu.DynamicGames.theorem_C_6_printed_false
#print axioms Acemoglu.DynamicGames.dynGame_zeroGame
#print axioms Acemoglu.DynamicGames.dynGame_zeroGame_U
#print axioms Acemoglu.DynamicGames.dynGame_zeroPure
#print axioms Acemoglu.DynamicGames.dynGame_zeroGame_spe
#print axioms Acemoglu.DynamicGames.dynGame_zeroGame_UM_attained
#print axioms Acemoglu.DynamicGames.dynGame_zeroGame_theorem_C_6
#print axioms Acemoglu.DynamicGames.folk_state
#print axioms Acemoglu.DynamicGames.folk_profile
#print axioms Acemoglu.DynamicGames.folk_state_mem
#print axioms Acemoglu.DynamicGames.folk_automaton_spe
#print axioms Acemoglu.DynamicGames.folk_fmTrans
#print axioms Acemoglu.DynamicGames.folk_fmOut
#print axioms Acemoglu.DynamicGames.folk_fmProfile
#print axioms Acemoglu.DynamicGames.folk_fmValue
#print axioms Acemoglu.DynamicGames.folk_pow_gap
#print axioms Acemoglu.DynamicGames.folk_fmValue_mul
#print axioms Acemoglu.DynamicGames.folk_fmValue_succ
#print axioms Acemoglu.DynamicGames.folk_fmValue_zero
#print axioms Acemoglu.DynamicGames.folk_fm_normal_ineq
#print axioms Acemoglu.DynamicGames.folk_fm_punish_ineq
#print axioms Acemoglu.DynamicGames.theorem_C_7_mutual_minmax
#print axioms Acemoglu.DynamicGames.theorem_C_7
#print axioms Acemoglu.DynamicGames.theorem_C_7_nash_reversion
#print axioms Acemoglu.DynamicGames.theorem_C_7_proof_threshold
#print axioms Acemoglu.DynamicGames.folk_fmGame
#print axioms Acemoglu.DynamicGames.folk_fmGame_bound
#print axioms Acemoglu.DynamicGames.folk_fmGame_nonneg
#print axioms Acemoglu.DynamicGames.folk_fmSplit
#print axioms Acemoglu.DynamicGames.folk_fmGame_minmax
#print axioms Acemoglu.DynamicGames.folk_fmGame_someone_matches
#print axioms Acemoglu.DynamicGames.folk_fmGame_spe_value
#print axioms Acemoglu.DynamicGames.folk_printedClaim
#print axioms Acemoglu.DynamicGames.folk_fmGame_half_mem
#print axioms Acemoglu.DynamicGames.theorem_C_7_printed_false
#print axioms Acemoglu.DynamicGames.theorem_C_7_proof_minmax_unsupportable
#print axioms Acemoglu.DynamicGames.repeatedGame_markovProfile
#print axioms Acemoglu.DynamicGames.repeatedGame_IsMPE
#print axioms Acemoglu.DynamicGames.repeatedGame_markov_iff_const
#print axioms Acemoglu.DynamicGames.repeatedGame_markov_value
#print axioms Acemoglu.DynamicGames.theorem_C_8_iff
#print axioms Acemoglu.DynamicGames.theorem_C_8
#print axioms Acemoglu.DynamicGames.prisonersDilemma_pay
#print axioms Acemoglu.DynamicGames.prisonersDilemma_stage
#print axioms Acemoglu.DynamicGames.prisonersDilemma_bound
#print axioms Acemoglu.DynamicGames.prisonersDilemma_CC
#print axioms Acemoglu.DynamicGames.prisonersDilemma_DD
#print axioms Acemoglu.DynamicGames.prisonersDilemma_update
#print axioms Acemoglu.DynamicGames.prisonersDilemma_dominant
#print axioms Acemoglu.DynamicGames.example_C_1_stage_nash
#print axioms Acemoglu.DynamicGames.example_C_1_mpe
#print axioms Acemoglu.DynamicGames.example_C_1_minmax
#print axioms Acemoglu.DynamicGames.prisonersDilemma_grim
#print axioms Acemoglu.DynamicGames.prisonersDilemma_pathHist_const
#print axioms Acemoglu.DynamicGames.example_C_1_grim_apply
#print axioms Acemoglu.DynamicGames.prisonersDilemma_deviate
#print axioms Acemoglu.DynamicGames.example_C_1
#print axioms Acemoglu.DynamicGames.example_C_1_necessary
#print axioms Acemoglu.DynamicGames.example_C_1_grim_not_markov
#print axioms Acemoglu.DynamicGames.example_C_1_folk
#print axioms Acemoglu.DynamicGames.example_C_1_nash_reversion
#print axioms Acemoglu.DynamicGames.commonPool_log_max
#print axioms Acemoglu.DynamicGames.commonPool_log_increase
#print axioms Acemoglu.DynamicGames.commonPool_tsum_affine
#print axioms Acemoglu.DynamicGames.commonPool_tsum_log_geom
#print axioms Acemoglu.DynamicGames.commonPool_alloc
#print axioms Acemoglu.DynamicGames.commonPool_next
#print axioms Acemoglu.DynamicGames.commonPool_next_eq
#print axioms Acemoglu.DynamicGames.commonPool_plannerB
#print axioms Acemoglu.DynamicGames.commonPool_plannerV
#print axioms Acemoglu.DynamicGames.exercise_C_1_1_equal_split
#print axioms Acemoglu.DynamicGames.commonPool_planner_rhs_eq
#print axioms Acemoglu.DynamicGames.exercise_C_1_1
#print axioms Acemoglu.DynamicGames.exercise_C_1_1_properties
#print axioms Acemoglu.DynamicGames.exercise_C_1_1_plan_value
#print axioms Acemoglu.DynamicGames.exercise_C_1_2
#print axioms Acemoglu.DynamicGames.exercise_C_1_3
#print axioms Acemoglu.DynamicGames.commonPool_mpeGamma
#print axioms Acemoglu.DynamicGames.commonPool_mpeSave
#print axioms Acemoglu.DynamicGames.commonPool_mpeV
#print axioms Acemoglu.DynamicGames.commonPool_mpe_den_pos
#print axioms Acemoglu.DynamicGames.exercise_C_1_4
#print axioms Acemoglu.DynamicGames.exercise_C_1_4_compare
#print axioms Acemoglu.DynamicGames.exercise_C_1_5
#print axioms Acemoglu.DynamicGames.exercise_C_1_5_instance
#print axioms Acemoglu.DynamicGames.exercise_C_1_6
#print axioms Acemoglu.DynamicGames.exercise_C_1_7_printed_false
#print axioms Acemoglu.DynamicGames.commonPool_trigger7
#print axioms Acemoglu.DynamicGames.exercise_C_1_7_path
#print axioms Acemoglu.DynamicGames.exercise_C_1_7_best_response
#print axioms Acemoglu.DynamicGames.exercise_C_1_7_grab
#print axioms Acemoglu.DynamicGames.exercise_C_1_7_low
#print axioms Acemoglu.DynamicGames.exercise_C_1_7_high
#print axioms Acemoglu.DynamicGames.dynGame_Profiles
#print axioms Acemoglu.DynamicGames.dynGame_isCompact_profiles
#print axioms Acemoglu.DynamicGames.dynGame_continuous_ex
#print axioms Acemoglu.DynamicGames.dynGame_continuousOn_U
#print axioms Acemoglu.DynamicGames.dynGame_continuousOn_U_update
#print axioms Acemoglu.DynamicGames.dynGame_SigmaStar_eq
#print axioms Acemoglu.DynamicGames.dynGame_isClosed_SigmaStar
#print axioms Acemoglu.DynamicGames.dynGame_isCompact_SigmaStar
#print axioms Acemoglu.DynamicGames.dynGame_spe_reroot
#print axioms Acemoglu.DynamicGames.dynGame_UN_set_eq_image
#print axioms Acemoglu.DynamicGames.dynGame_UN_attained_of_spe
#print axioms Acemoglu.DynamicGames.dynGame_UN_attained
#print axioms Acemoglu.DynamicGames.theorem_C_5_unconditional
