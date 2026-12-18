/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluOverlappingGenerations.ImpureAltruism

/-! # Exercise 9.9: the canonical model with work in both periods

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 9.9, MS p. 378. Log utility
`log c₁ + β log c₂`, `f(k) = k^α`, `δ = 1`, cohorts `N(t+1) = (1+n)N(t)`; every individual
supplies one unit of labour when young and when old, so `L(t) = N(t) + N(t−1)`. Prices
`w(k) = (1−α)k^α`, `R(k) = αk^{α−1}`.

* (1) The household budget `c₁ + s ≤ w(t)`, `c₂ ≤ R(t+1)s + w(t+1)`; its unique optimum has
  `s = (βw(t) − w(t+1)/R(t+1))/(1+β)` (`workBoth_optimal_iff`). Capital per worker is
  `k(t+1) = s(t)/(2+n)` (`workBoth_capital_per_worker`). Competitive equilibrium
  (`WorkBothEqm`) and steady state (`WorkBothSteady`). In equilibrium the per-worker resource
  constraint is `f(k(t)) = (1+n)k(t+1) + ((1+n)c₁(t) + c₂(t))/(2+n)`
  (`workBoth_resource`), so the golden rule is `f′(k_gold) = 1 + n`.
* (2) The equilibrium law of motion is `k(t+1) = Bk(t)^α` with
  `B = αβ(1−α)/(α(2+n)(1+β) + 1 − α)` (`workBoth_law`); from every `k(0) > 0` there is exactly
  one equilibrium (`workBoth_exists`, `workBoth_unique`); the steady state `k* = B^{1/(1−α)}` is
  the unique positive one, and convergence is global and monotone (`workBoth_dynamics`,
  `workBoth_steady_iff`).
* (3) `R* = α/B`, and `k* > k_gold` iff `α(2+n)(1+β) + 1 − α < (1+n)β(1−α)`
  (`exercise_9_9_overaccumulation_iff`). It occurs for `α = 1/10`, `β = 9/10`, `n = 1`
  (`exercise_9_9_overaccumulation_example`) and not for `α = 1/3`, `β = 1/2`, `n = 0`
  (`exercise_9_9_no_overaccumulation_example`); it never occurs when `β(1+n) ≤ 1`
  (`workBoth_no_overaccumulation`), e.g. `n = 0`.
-/

namespace Acemoglu.OverlappingGenerations

open Filter Topology Solow1956.Neoclassical

section WorkBoth

/-- The wage `w(k) = (1−α)k^α`. -/
noncomputable def workBothWage (α k : ℝ) : ℝ := (1 - α) * k ^ α

/-- The gross return `R(k) = αk^{α−1}` (`δ = 1`). -/
noncomputable def workBothRent (α k : ℝ) : ℝ := α * k ^ (α - 1)

/-- The coefficient `B = αβ(1−α)/(α(2+n)(1+β) + 1 − α)` of the law of motion. -/
noncomputable def workBothB (α β n : ℝ) : ℝ :=
  α * β * (1 - α) / (α * (2 + n) * (1 + β) + (1 - α))

/-- The household's budget set: `c₁ + s ≤ w`, `c₂ ≤ Rs + w′`, positive consumption. -/
def WorkBothFeasible (w w' R c1 c2 s : ℝ) : Prop :=
  c1 + s ≤ w ∧ c2 ≤ R * s + w' ∧ 0 < c1 ∧ 0 < c2

/-- An optimal plan for `log c₁ + β log c₂`. -/
def WorkBothOptimal (β w w' R c1 c2 s : ℝ) : Prop :=
  WorkBothFeasible w w' R c1 c2 s ∧ ∀ c1' c2' s', WorkBothFeasible w w' R c1' c2' s' →
    Real.log c1' + β * Real.log c2' ≤ Real.log c1 + β * Real.log c2

/-- Acemoglu, Exercise 9.9(1): with income in both periods, the unique optimum consumes
`c₁ = W/(1+β)`, `c₂ = βRW/(1+β)` with lifetime income `W = w + w′/R`, and saves
`s = (βw − w′/R)/(1+β)` (possibly negative). -/
theorem workBoth_optimal_iff {β w w' R c1 c2 s : ℝ} (hβ : 0 < β) (hw : 0 < w) (hw' : 0 < w')
    (hR : 0 < R) :
    WorkBothOptimal β w w' R c1 c2 s ↔ c1 = (w + w' / R) / (1 + β) ∧
      c2 = β * R * ((w + w' / R) / (1 + β)) ∧ s = (β * w - w' / R) / (1 + β) := by
  set W := w + w' / R with hW
  have hWp : 0 < W := by positivity
  have hb : 0 < 1 + β := by linarith
  -- the bound for any feasible plan, from the warm-glow lemma with `x = c₂/R`
  have bound : ∀ c1' c2' s', WorkBothFeasible w w' R c1' c2' s' →
      Real.log c1' + β * Real.log c2' ≤
        Real.log (W / (1 + β)) + β * Real.log (β * R * (W / (1 + β))) ∧
      ((c1' ≠ W / (1 + β) ∨ c2' ≠ β * R * (W / (1 + β))) →
        Real.log c1' + β * Real.log c2' <
          Real.log (W / (1 + β)) + β * Real.log (β * R * (W / (1 + β)))) := by
    intro c1' c2' s' ⟨h1, h2, h3, h4⟩
    have hx : 0 < c2' / R := div_pos h4 hR
    have hbud : c1' + c2' / R ≤ W := by
      rw [hW]
      have : c2' / R ≤ s' + w' / R := by
        rw [div_le_iff₀ hR]; rw [add_mul, div_mul_cancel₀ _ hR.ne']; linarith
      linarith
    obtain ⟨hle, hlt⟩ := altruism_value_le one_pos hβ hWp h3 hx hbud
    have e1 : Real.log c2' = Real.log R + Real.log (c2' / R) := by
      rw [← Real.log_mul hR.ne' hx.ne', mul_div_cancel₀ _ hR.ne']
    have e2 : Real.log (β * R * (W / (1 + β))) = Real.log R + Real.log (β * W / (1 + β)) := by
      rw [← Real.log_mul hR.ne' (by positivity)]; congr 1; ring
    have e3 : (1 : ℝ) * W / (1 + β) = W / (1 + β) := by ring
    rw [e3] at hle hlt
    rw [e1, e2]
    refine ⟨by nlinarith, fun hne => ?_⟩
    have hne' : c1' ≠ W / (1 + β) ∨ c2' / R ≠ β * W / (1 + β) := by
      rcases hne with h | h
      · exact Or.inl h
      · right; intro h'; apply h; rw [div_eq_iff hR.ne'] at h'; rw [h']; ring
    have := hlt hne'
    nlinarith
  have hsW : w - W / (1 + β) = (β * w - w' / R) / (1 + β) := by
    rw [hW]; field_simp; ring
  have hcand : WorkBothFeasible w w' R (W / (1 + β)) (β * R * (W / (1 + β)))
      ((β * w - w' / R) / (1 + β)) := by
    refine ⟨by rw [← hsW]; linarith, le_of_eq ?_, by positivity, by positivity⟩
    rw [hW]; field_simp; ring
  constructor
  · rintro ⟨hf, hmax⟩
    have hv := hmax _ _ _ hcand
    have hc : c1 = W / (1 + β) ∧ c2 = β * R * (W / (1 + β)) := by
      by_contra hne
      rw [not_and_or] at hne
      have := (bound c1 c2 s hf).2 hne
      linarith
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨h1, h2, -, -⟩ := hf
    refine ⟨hc1, hc2, ?_⟩
    rw [← hsW]
    apply le_antisymm (by linarith)
    rw [hc2] at h2
    have : β * R * (W / (1 + β)) - w' = R * (w - W / (1 + β)) := by rw [hW]; field_simp; ring
    nlinarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hcand, fun c1' c2' s' hf' => (bound c1' c2' s' hf').1⟩

/-- Capital per worker: `K(t+1) = N(t)s(t)` and `L(t+1) = N(t+1) + N(t)` with
`N(t+1) = (1+n)N(t)` give `k(t+1) = s(t)/(2+n)`. -/
theorem workBoth_capital_per_worker {n N N' K' s : ℝ} (hN : 0 < N) (hn : 0 < 2 + n)
    (hN' : N' = (1 + n) * N) (hK : K' = N * s) : K' / (N' + N) = s / (2 + n) := by
  rw [hN', hK, div_eq_div_iff (by nlinarith) hn.ne']; ring

/-- Acemoglu, Exercise 9.9(1): a competitive equilibrium. Positive capital per worker,
optimal plans at `w(k(t))`, `w(k(t+1))`, `R(k(t+1))`, the capital market
`(2+n)k(t+1) = s(t)`, and the initial old (who saved `(2+n)k(0)`) consume
`R(k(0))(2+n)k(0) + w(k(0))`. -/
def WorkBothEqm (α β n : ℝ) (k c1 c2 s : ℕ → ℝ) : Prop :=
  (∀ t, 0 < k t) ∧ c2 0 = workBothRent α (k 0) * ((2 + n) * k 0) + workBothWage α (k 0) ∧
    ∀ t, WorkBothOptimal β (workBothWage α (k t)) (workBothWage α (k (t + 1)))
      (workBothRent α (k (t + 1))) (c1 t) (c2 (t + 1)) (s t) ∧ (2 + n) * k (t + 1) = s t

/-- A steady-state equilibrium: an equilibrium with constant capital per worker. -/
def WorkBothSteady (α β n : ℝ) (k c1 c2 s : ℕ → ℝ) : Prop :=
  WorkBothEqm α β n k c1 c2 s ∧ ∀ t, k t = k 0

/-- `w(k′)/R(k′) = (1−α)k′/α`. -/
theorem workBoth_wage_div_rent {α k : ℝ} (hα0 : 0 < α) (hk : 0 < k) :
    workBothWage α k / workBothRent α k = (1 - α) * k / α := by
  unfold workBothWage workBothRent
  rw [Real.rpow_sub_one hk.ne']
  have : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  field_simp

/-- The saving condition `(2+n)k′ = (βw(k) − w(k′)/R(k′))/(1+β)` is the law `k′ = Bk^α`. -/
theorem workBoth_law_iff {α β n k k' : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 2 + n) (hk' : 0 < k') :
    (2 + n) * k' = (β * workBothWage α k - workBothWage α k' / workBothRent α k') / (1 + β) ↔
      k' = workBothB α β n * k ^ α := by
  rw [workBoth_wage_div_rent hα0 hk']
  unfold workBothWage workBothB
  have hd : 0 < α * (2 + n) * (1 + β) + (1 - α) := by
    have := mul_pos (mul_pos hα0 hn) (by linarith : (0 : ℝ) < 1 + β); linarith
  rw [eq_div_iff (by linarith), div_mul_eq_mul_div, eq_div_iff hd.ne']
  constructor <;> intro h
  · field_simp at h; nlinarith
  · field_simp; nlinarith

/-- Acemoglu, Exercise 9.9(2): in equilibrium `k(t+1) = Bk(t)^α`. -/
theorem workBoth_law {α β n : ℝ} {k c1 c2 s : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 2 + n) (h : WorkBothEqm α β n k c1 c2 s) (t : ℕ) :
    k (t + 1) = workBothB α β n * k t ^ α := by
  obtain ⟨hk, -, heq⟩ := h
  obtain ⟨hopt, hmk⟩ := heq t
  have hw : 0 < workBothWage α (k t) := by
    unfold workBothWage; have := Real.rpow_pos_of_pos (hk t) α; nlinarith
  have hw' : 0 < workBothWage α (k (t + 1)) := by
    unfold workBothWage; have := Real.rpow_pos_of_pos (hk (t + 1)) α; nlinarith
  have hR : 0 < workBothRent α (k (t + 1)) := by
    unfold workBothRent; exact mul_pos hα0 (Real.rpow_pos_of_pos (hk _) _)
  have hs := ((workBoth_optimal_iff hβ hw hw' hR).1 hopt).2.2
  rw [hs] at hmk
  exact (workBoth_law_iff hα0 hα1 hβ hn (hk _)).1 hmk

/-- Acemoglu, Exercise 9.9(1): in equilibrium the per-worker resource constraint
`f(k(t)) = (1+n)k(t+1) + ((1+n)c₁(t) + c₂(t))/(2+n)` holds (`Y = K′ + N c₁ + N₋₁ c₂` divided
by `L = N + N₋₁`), so steady-state consumption per worker is `f(k) − (1+n)k` and the golden
rule is `f′(k_gold) = 1 + n`. -/
theorem workBoth_resource {α β n : ℝ} {k c1 c2 s : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hn : 0 < 2 + n) (h : WorkBothEqm α β n k c1 c2 s) (t : ℕ) :
    k t ^ α = (1 + n) * k (t + 1) + ((1 + n) * c1 t + c2 t) / (2 + n) := by
  obtain ⟨hk, hold, heq⟩ := h
  have hpos : ∀ x, 0 < x → 0 < workBothWage α x ∧ 0 < workBothRent α x := fun x hx =>
    ⟨by unfold workBothWage; have := Real.rpow_pos_of_pos hx α; nlinarith,
      by unfold workBothRent; exact mul_pos hα0 (Real.rpow_pos_of_pos hx _)⟩
  have hplan : ∀ t, c1 t = workBothWage α (k t) - s t ∧
      c2 (t + 1) = workBothRent α (k (t + 1)) * s t + workBothWage α (k (t + 1)) := by
    intro t
    have := (workBoth_optimal_iff hβ (hpos _ (hk t)).1 (hpos _ (hk (t + 1))).1
      (hpos _ (hk (t + 1))).2).1 (heq t).1
    obtain ⟨h1, h2, h3⟩ := this
    have hRne := (hpos _ (hk (t + 1))).2.ne'
    refine ⟨?_, ?_⟩
    · rw [h1, h3]; field_simp; ring
    · rw [h2, h3]; field_simp; ring
  have hc2 : c2 t = workBothRent α (k t) * ((2 + n) * k t) + workBothWage α (k t) := by
    rcases t with _ | t
    · exact hold
    · rw [(hplan t).2, ← (heq t).2]
  have hfw : workBothWage α (k t) + workBothRent α (k t) * k t = k t ^ α := by
    unfold workBothWage workBothRent
    rw [Real.rpow_sub_one (hk t).ne']
    have := (hk t).ne'
    field_simp
    ring
  rw [(hplan t).1, hc2, ← (heq t).2]
  field_simp
  linear_combination (-(2 + n)) * hfw

/-- Acemoglu, Exercise 9.9(2), existence: from every `k(0) > 0` the path `k(t+1) = Bk(t)^α`
with the optimal plans is a competitive equilibrium. -/
theorem workBoth_exists {α β n k0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 2 + n) (hk0 : 0 < k0) :
    ∃ k c1 c2 s : ℕ → ℝ, WorkBothEqm α β n k c1 c2 s ∧ k 0 = k0 := by
  have hB : 0 < workBothB α β n := by
    unfold workBothB
    have : 0 < α * (2 + n) * (1 + β) + (1 - α) := by
      have := mul_pos (mul_pos hα0 hn) (by linarith : (0 : ℝ) < 1 + β); linarith
    have : 0 < 1 - α := by linarith
    positivity
  set k : ℕ → ℝ := fun t => Nat.rec k0 (fun _ x => workBothB α β n * x ^ α) t with hkdef
  have hk0' : k 0 = k0 := rfl
  have hks : ∀ t, k (t + 1) = workBothB α β n * k t ^ α := fun t => rfl
  have hkp : ∀ t, 0 < k t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hks]; exact mul_pos hB (Real.rpow_pos_of_pos ih _)
  set W : ℕ → ℝ := fun t => workBothWage α (k t) +
    workBothWage α (k (t + 1)) / workBothRent α (k (t + 1)) with hW
  refine ⟨k, fun t => W t / (1 + β),
    fun t => if t = 0 then workBothRent α (k 0) * ((2 + n) * k 0) + workBothWage α (k 0)
      else β * workBothRent α (k t) * (W (t - 1) / (1 + β)),
    fun t => (β * workBothWage α (k t) - workBothWage α (k (t + 1)) /
      workBothRent α (k (t + 1))) / (1 + β), ⟨hkp, by simp, fun t => ⟨?_, ?_⟩⟩, hk0'⟩
  · have hw : 0 < workBothWage α (k t) := by
      unfold workBothWage; have := Real.rpow_pos_of_pos (hkp t) α
      have : 0 < 1 - α := by linarith
      positivity
    have hw' : 0 < workBothWage α (k (t + 1)) := by
      unfold workBothWage; have := Real.rpow_pos_of_pos (hkp (t + 1)) α
      have : 0 < 1 - α := by linarith
      positivity
    have hR : 0 < workBothRent α (k (t + 1)) := by
      unfold workBothRent; exact mul_pos hα0 (Real.rpow_pos_of_pos (hkp (t + 1)) _)
    rw [workBoth_optimal_iff hβ hw hw' hR]
    simp [hW]
  · exact (workBoth_law_iff (k := k t) (k' := k (t + 1)) hα0 hα1 hβ hn (hkp (t + 1))).2
      (hks t)

/-- Acemoglu, Exercise 9.9(2), uniqueness: two equilibria with the same `k(0)` coincide. -/
theorem workBoth_unique {α β n : ℝ} {k c1 c2 s k' c1' c2' s' : ℕ → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hn : 0 < 2 + n) (h : WorkBothEqm α β n k c1 c2 s)
    (h' : WorkBothEqm α β n k' c1' c2' s') (h0 : k 0 = k' 0) :
    k = k' ∧ c1 = c1' ∧ c2 = c2' ∧ s = s' := by
  have hk : k = k' := by
    funext t
    induction t with
    | zero => exact h0
    | succ t ih => rw [workBoth_law hα0 hα1 hβ hn h, workBoth_law hα0 hα1 hβ hn h', ih]
  subst hk
  have hpos : ∀ x, 0 < x → 0 < workBothWage α x ∧ 0 < workBothRent α x := fun x hx =>
    ⟨by unfold workBothWage; have := Real.rpow_pos_of_pos hx α; nlinarith,
      by unfold workBothRent; exact mul_pos hα0 (Real.rpow_pos_of_pos hx _)⟩
  have e := fun t => (workBoth_optimal_iff (c1 := c1 t) (c2 := c2 (t + 1)) (s := s t) hβ
    (hpos _ (h.1 t)).1 (hpos _ (h.1 (t + 1))).1 (hpos _ (h.1 (t + 1))).2).1 (h.2.2 t).1
  have e' := fun t => (workBoth_optimal_iff (c1 := c1' t) (c2 := c2' (t + 1)) (s := s' t) hβ
    (hpos _ (h.1 t)).1 (hpos _ (h.1 (t + 1))).1 (hpos _ (h.1 (t + 1))).2).1 (h'.2.2 t).1
  refine ⟨rfl, funext fun t => by rw [(e t).1, (e' t).1], funext fun t => ?_,
    funext fun t => by rw [(e t).2.2, (e' t).2.2]⟩
  rcases t with _ | t
  · rw [h.2.1, h'.2.1]
  · rw [(e t).2.1, (e' t).2.1]

/-- Acemoglu, Exercise 9.9(2): the steady state `k* = Bk*^α` is the unique positive one; from
every `k(0) > 0` the equilibrium capital stock is monotone towards `k*` and converges to it
(the discrete Solow theorem with saving `B`, `δ = 1`, `γ = 1`). -/
theorem workBoth_dynamics {α β n : ℝ} {k c1 c2 s : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hn : 0 < 2 + n) (h : WorkBothEqm α β n k c1 c2 s) :
    ∃ ks, 0 < ks ∧ ks = workBothB α β n * ks ^ α ∧
      (∀ x, 0 < x → x = workBothB α β n * x ^ α → x = ks) ∧
      (k 0 < ks → StrictMono k) ∧ (ks < k 0 → StrictAnti k) ∧ Tendsto k atTop (𝓝 ks) := by
  have hB : 0 < workBothB α β n := by
    unfold workBothB
    have : 0 < α * (2 + n) * (1 + β) + (1 - α) := by
      have := mul_pos (mul_pos hα0 hn) (by linarith : (0 : ℝ) < 1 + β); linarith
    have : 0 < 1 - α := by linarith
    positivity
  have hf := technology_rpow hα0 hα1
  obtain ⟨ks, hks, hfix, hu⟩ := equation_9_29 hf hB
  obtain ⟨-, hlow, hhigh, hlim⟩ := proposition_9_9_aggregate hf hB hks hfix (h.1 0)
    (workBoth_law hα0 hα1 hβ hn h)
  exact ⟨ks, hks, hfix, hu, fun h => (hlow h).1, fun h => (hhigh h).1, hlim⟩

/-- The steady state is `k* = B^{1/(1−α)}`. -/
theorem workBoth_steady_iff {α B k : ℝ} (hα1 : α < 1) (hB : 0 < B) (hk : 0 < k) :
    k = B * k ^ α ↔ k = B ^ (1 / (1 - α)) := by
  have h1α : (1 - α) ≠ 0 := by linarith
  have hpow : k ^ α = k * k ^ (α - 1) := by
    rw [Real.rpow_sub_one hk.ne']; field_simp
  constructor
  · intro h
    have hP : k ^ (α - 1) = B⁻¹ := by
      rw [hpow] at h
      have : k * (B * k ^ (α - 1)) = k * 1 := by linarith
      have := mul_left_cancel₀ hk.ne' this
      field_simp; linarith
    have : k ^ (1 - α) = B := by
      rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg hk.le, hP, inv_inv]
    rw [← this, ← Real.rpow_mul hk.le, mul_one_div_cancel h1α, Real.rpow_one]
  · intro h
    rw [hpow]
    have hP : k ^ (α - 1) = B⁻¹ := by
      rw [h, ← Real.rpow_mul hB.le]
      have : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
      rw [this, Real.rpow_neg_one]
    rw [hP]; field_simp

/-- In a steady-state equilibrium capital per worker is `k* = B^{1/(1−α)}`, and the constant
path from `k*` is a steady-state equilibrium. -/
theorem workBoth_steady {α β n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 2 + n) :
    (∀ k c1 c2 s, WorkBothSteady α β n k c1 c2 s → k 0 = workBothB α β n ^ (1 / (1 - α))) ∧
      ∃ k c1 c2 s, WorkBothSteady α β n k c1 c2 s := by
  have hB : 0 < workBothB α β n := by
    unfold workBothB
    have : 0 < α * (2 + n) * (1 + β) + (1 - α) := by
      have := mul_pos (mul_pos hα0 hn) (by linarith : (0 : ℝ) < 1 + β); linarith
    have : 0 < 1 - α := by linarith
    positivity
  refine ⟨fun k c1 c2 s ⟨h, hc⟩ => ?_, ?_⟩
  · have hl := workBoth_law hα0 hα1 hβ hn h 0
    rw [hc 1] at hl
    exact (workBoth_steady_iff hα1 hB (h.1 0)).1 hl
  · set ks := workBothB α β n ^ (1 / (1 - α))
    have hks : 0 < ks := Real.rpow_pos_of_pos hB _
    obtain ⟨k, c1, c2, s, he, hk0⟩ := workBoth_exists hα0 hα1 hβ hn hks
    refine ⟨k, c1, c2, s, he, fun t => ?_⟩
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [workBoth_law hα0 hα1 hβ hn he, ih, hk0]
      exact ((workBoth_steady_iff hα1 hB hks).2 rfl).symm

/-- Acemoglu, Exercise 9.9(3): at the steady state `R* = α/B`, and with
`k_gold = (α/(1+n))^{1/(1−α)}` (`f′(k_gold) = 1 + n`) the economy overaccumulates,
`k* > k_gold`, iff `α(2+n)(1+β) + 1 − α < (1+n)β(1−α)`. -/
theorem exercise_9_9_overaccumulation_iff {α β n : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hn : 0 < 1 + n) :
    workBothRent α (workBothB α β n ^ (1 / (1 - α))) = α / workBothB α β n ∧
      workBothRent α ((α / (1 + n)) ^ (1 / (1 - α))) = 1 + n ∧
      ((α / (1 + n)) ^ (1 / (1 - α)) < workBothB α β n ^ (1 / (1 - α)) ↔
        α * (2 + n) * (1 + β) + (1 - α) < (1 + n) * β * (1 - α)) := by
  have h1α : 0 < 1 - α := by linarith
  have h2n : 0 < 2 + n := by linarith
  have hd : 0 < α * (2 + n) * (1 + β) + (1 - α) := by
    have := mul_pos (mul_pos hα0 h2n) (by linarith : (0 : ℝ) < 1 + β); linarith
  have hB : 0 < workBothB α β n := by unfold workBothB; positivity
  have hexp : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
  have hR : ∀ x, 0 < x → workBothRent α (x ^ (1 / (1 - α))) = α / x := by
    intro x hx
    unfold workBothRent
    rw [← Real.rpow_mul hx.le, hexp, Real.rpow_neg_one, div_eq_mul_inv]
  have han : 0 < α / (1 + n) := div_pos hα0 hn
  refine ⟨hR _ hB, by rw [hR _ han]; field_simp, ?_⟩
  have hkG := Real.rpow_pos_of_pos han (1 / (1 - α))
  have hks := Real.rpow_pos_of_pos hB (1 / (1 - α))
  -- `k ↦ αk^{α−1}` is strictly decreasing
  have hanti : (α / (1 + n)) ^ (1 / (1 - α)) < workBothB α β n ^ (1 / (1 - α)) ↔
      workBothRent α (workBothB α β n ^ (1 / (1 - α))) <
        workBothRent α ((α / (1 + n)) ^ (1 / (1 - α))) := by
    unfold workBothRent
    rw [mul_lt_mul_iff_right₀ hα0, Real.rpow_lt_rpow_iff_of_neg hks hkG (by linarith)]
  have e : α / (α / (1 + n)) = 1 + n := by field_simp
  rw [hanti, hR _ hB, hR _ han, e, div_lt_iff₀ hB]
  unfold workBothB
  rw [mul_div_assoc', lt_div_iff₀ hd,
    show (1 + n) * (α * β * (1 - α)) = α * ((1 + n) * β * (1 - α)) by ring,
    mul_lt_mul_iff_right₀ hα0]

/-- Overaccumulation never occurs when `β(1+n) ≤ 1` (for instance `n = 0`, `β < 1`). -/
theorem workBoth_no_overaccumulation {α β n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hn : 0 < 1 + n) (hβn : β * (1 + n) ≤ 1) :
    ¬ ((α / (1 + n)) ^ (1 / (1 - α)) < workBothB α β n ^ (1 / (1 - α))) := by
  rw [(exercise_9_9_overaccumulation_iff hα0 hα1 hβ hn).2.2]
  have h1α : 0 < 1 - α := by linarith
  have : 0 < α * (2 + n) * (1 + β) :=
    mul_pos (mul_pos hα0 (by linarith)) (by linarith)
  nlinarith

/-- Exercise 9.9(3), overaccumulation can occur: `α = 1/10`, `β = 9/10`, `n = 1`. -/
theorem exercise_9_9_overaccumulation_example :
    ((1 / 10 : ℝ) / (1 + 1)) ^ (1 / (1 - 1 / 10 : ℝ)) <
      workBothB (1 / 10) (9 / 10) 1 ^ (1 / (1 - 1 / 10 : ℝ)) := by
  rw [(exercise_9_9_overaccumulation_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2]
  norm_num

/-- Exercise 9.9(3), overaccumulation need not occur: `α = 1/3`, `β = 1/2`, `n = 0`. -/
theorem exercise_9_9_no_overaccumulation_example :
    ¬ (((1 / 3 : ℝ) / (1 + 0)) ^ (1 / (1 - 1 / 3 : ℝ)) <
      workBothB (1 / 3) (1 / 2) 0 ^ (1 / (1 - 1 / 3 : ℝ))) :=
  workBoth_no_overaccumulation (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end WorkBoth

end Acemoglu.OverlappingGenerations
