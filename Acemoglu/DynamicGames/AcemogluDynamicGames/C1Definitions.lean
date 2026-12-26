/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib
import DynamicGames.DGPublicMonitoring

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
