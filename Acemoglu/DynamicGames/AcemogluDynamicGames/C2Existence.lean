/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicGames.C2OneStage
import LeanEconomics.FixedPoint.Kakutani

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
