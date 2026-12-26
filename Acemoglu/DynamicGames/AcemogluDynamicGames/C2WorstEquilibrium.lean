/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDynamicGames.C2Punishment
import AcemogluDynamicGames.C2Existence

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
