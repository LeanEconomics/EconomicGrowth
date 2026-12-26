/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.StepByStepExistence

/-!
# Step-by-step innovation with full patent protection (Acemoglu, §14.4, `κ = 0`)

Acemoglu, *Introduction to Modern Economic Growth*, §14.4, MS pp. 543–552, and Exercise 14.31,
MS p. 561. The book allows the patent expiry rate `κ` to be zero: a follower then closes the gap
only by its own R&D. `StepByStepExistence` proves existence of a steady-state equilibrium for
`κ > 0`; this module describes the steady states at `κ = 0` and shows that existence can fail.
`StepByStepNoExpiryExistence` proves existence at `κ = 0` under one more condition on `G`.

Assumptions: `lam > 1`, `ρ > 0`, `G` convex on `[0, ∞)`, `G(0) = 0`, `γ = G′(0) > 0`.

* Zero growth, for every `κ ≥ 0`: `stepByStepK0_zero_growth_iff`: a steady state with `g = 0`
  exists iff `1 − lam⁻¹ ≤ (ρ + κ)G′(0)`; it is the no-R&D equilibrium with all industries neck and
  neck (`stepByStepK0_zero_growth_eqm`).
* Positive growth: `stepByStepK0_positive_growth`: if `(ρ + κ)G′(0) < 1 − lam⁻¹`, every steady
  state has `g > 0`, `z₀ > 0`, `μ₀ > 0`, and `z₋₁ > 0` when `κ = 0`. At `κ = 0`, `g > 0` iff
  `z₋₁ > 0` (`stepByStepK0_growth_pos_iff`).
* Non-existence at `κ = 0`: `stepByStepK0_follower_active` (follower R&D needs
  `G′(0)(ρ + x) ≤ xG′(x) − G(x)` at `x = z₀`), `stepByStepK0_not_exists`, the counterexample
  `stepByStepK0_cex` (`lam = 2`, `ρ = 1/4`, `G(z) = z(1 + log(1 + z))`) and
  `stepByStep_steadyStateExists_printed_false`.
* Exercise 14.31(1): `exercise_14_31_1_intended_false`, `exercise_14_31_1_corrected`.
* Solved instances: `stepByStepK0_quadratic_eqm`, `stepByStepK0_instance_positive`
  (`κ = 0`, `g = (2/9) log 9`), `stepByStepK0_multiplicity` (a zero-growth and a growing steady
  state in the same economy).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set Finset

section StepByStepNoExpiry

/-! ### The marginal cost of the first unit of R&D -/

/-- `G(w)/w → G′(0)` as `w ↓ 0`, for `G(0) = 0`. -/
theorem stepByStepK0_tendsto_ratio {G : ℝ → ℝ} {γ : ℝ} (hG0 : G 0 = 0)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) : Tendsto (fun w => G w / w) (𝓝[>] 0) (𝓝 γ) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd.Ioi_of_Ici
  refine h.congr fun w => ?_
  rw [slope_def_field, hG0, sub_zero, sub_zero]

/-- Convexity, `G(0) = 0` and `G′(0) = γ` give `G(x) ≥ γx`. -/
theorem stepByStepK0_G_ge {G : ℝ → ℝ} {γ : ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) {x : ℝ} (hx : 0 ≤ x) : γ * x ≤ G x := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h, hG0, mul_zero]
  rw [← le_div_iff₀ h]
  refine le_of_tendsto (stepByStepK0_tendsto_ratio hG0 hd) ?_
  filter_upwards [Ioo_mem_nhdsGT h] with w hw
  rw [div_le_div_iff₀ hw.1 h]
  linarith [stepByStepEx_ratio hconv hG0 hw.1 hw.2.le]

/-- If no positive R&D rate is profitable at the value increment `Δ`, then `Δ ≤ ωG′(0)`. -/
theorem stepByStepK0_increment_le {G : ℝ → ℝ} {γ ω Δ : ℝ} (hG0 : G 0 = 0)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (h : ∀ w, 0 ≤ w → w * Δ ≤ ω * G w) : Δ ≤ ω * γ := by
  refine ge_of_tendsto ((stepByStepK0_tendsto_ratio hG0 hd).const_mul ω) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : (0 : ℝ) < w := hw
  rw [← mul_div_assoc, le_div_iff₀ hw0]
  linarith [h w hw0.le]

/-! ### Steady states with zero growth -/

/-- Growth is zero iff no innovation takes place in any state of positive mass. -/
theorem stepByStepK0_growth_zero {lam : ℝ} (hlam : 1 < lam) {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ}
    (hz : ∀ n, 0 ≤ z n) (hμ : ∀ n, 0 ≤ μ n) (hsupp : ∀ n, N < n → μ n = 0)
    (hg : stepByStep_growthRate lam z N μ = 0) (n : ℕ) : μ n * z n = 0 := by
  have hnn : ∀ n, 0 ≤ μ n * z n := fun n => mul_nonneg (hμ n) (hz n)
  have hs : 0 ≤ ∑ n ∈ Ico 1 (N + 1), μ n * z n := Finset.sum_nonneg fun n _ => hnn n
  have h := (mul_eq_zero.1 hg).resolve_left (log_pos hlam).ne'
  have h0 := hnn 0
  have hs0 : ∑ n ∈ Ico 1 (N + 1), μ n * z n = 0 := by nlinarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · nlinarith
  by_cases hnN : n ≤ N
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun n _ => hnn n).1 hs0 n
      (Finset.mem_Ico.2 ⟨hn, by omega⟩)
  · rw [hsupp n (by omega), zero_mul]

/-- If neck-and-neck firms do no R&D, their value is zero and followers do no R&D. -/
theorem stepByStepK0_neck_zero {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω) (hγ : 0 < γ)
    (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hz : z 0 = 0) :
    v 0 = 0 ∧ vm1 = 0 ∧ zm1 = 0 := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨-, hvm1, hfv, -, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have he := hV.2.1
  simp only [stepByStep_neckObj, hz, hG0, mul_zero, neg_zero, zero_mul, add_zero] at he
  have hv0 : v 0 = 0 := (mul_eq_zero.1 he).resolve_left hρ.ne'
  have hvm : vm1 = 0 := le_antisymm (by linarith) hvm1
  refine ⟨hv0, hvm, ?_⟩
  have h := hV.2.2.2.2.2 0 le_rfl
  simp only [stepByStep_followerObj, hv0, hvm, hG0, sub_zero, mul_zero, neg_zero, add_zero] at h
  have hzm := hV.2.2.2.2.1
  have h1 := hGγ zm1 hzm
  by_contra hne
  have hpos : 0 < zm1 := lt_of_le_of_ne hzm (Ne.symm hne)
  nlinarith [mul_pos hω (mul_pos hγ hpos), mul_le_mul_of_nonneg_left h1 hω.le]

/-- **A steady state with zero growth requires `1 − lam⁻¹ ≤ (ρ + κ)G′(0)`** (`κ ≥ 0`).
Proof: all mass sits at gaps with `zₙ = 0`. Let `m` be the smallest such gap. There is no R&D
labour, so `ω ≤ lam^{−m}`, while the value of one more step at gap `m` is at least
`lam^{−m}(1 − lam⁻¹)/(ρ + κ)`; the leader abstains only if this is at most `ωG′(0)`. -/
theorem stepByStepK0_zero_growth_cond {lam ρ κ γ : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) {N : ℕ} {μ v : ℕ → ℝ} {vm1 : ℝ} {z : ℕ → ℝ}
    {zm1 ω : ℝ} (h : definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω 0) :
    1 - lam⁻¹ ≤ (ρ + κ) * γ := by
  obtain ⟨hμ, hV, -, ⟨hω, hL⟩, hg⟩ := h
  have hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x := fun x hx => stepByStepK0_G_ge hconv hG0 hd hx
  have hz : ∀ n, 0 ≤ z n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hV.2.2.1.1
    · exact (hV.1 n hn).2.1
  have hzμ := stepByStepK0_growth_zero hlam hz hμ.1 hμ.2.1 hg.symm
  have h102 := equation_14_102 hμ
  have hex : ∃ n, μ n ≠ 0 := by
    by_contra hc
    push Not at hc
    have := hμ.2.2.1
    simp [hc] at this
  classical
  set m := Nat.find hex with hm
  have hμm : μ m ≠ 0 := Nat.find_spec hex
  have hmin : ∀ n, μ n ≠ 0 → m ≤ n := fun n hn => Nat.find_min' hex hn
  have hzm : z m = 0 := (mul_eq_zero.1 (hzμ m)).resolve_left hμm
  have hlam0 : 0 < lam := by linarith
  -- values at the gaps `m`, `m + 1`
  have key : zm1 = 0 ∧ (lam ^ m)⁻¹ * (1 - lam⁻¹) ≤ (ρ + κ) * (v (m + 1) - v m) ∧
      ∀ w, 0 ≤ w → w * (v (m + 1) - v m) ≤ ω * G w := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hzm ⊢
      obtain ⟨hv0, hvm, hzm1⟩ := stepByStepK0_neck_zero hlam hρ hκ hω hγ hG0 hGγ hV hzm
      refine ⟨hzm1, ?_, fun w hw => ?_⟩
      · have e := (hV.1 1 le_rfl).2.2 0 le_rfl
        rw [← (hV.1 1 le_rfl).1] at e
        simp only [stepByStep_leaderObj, stepByStep_profit, hG0, hv0, hzm1] at e
        simp only [hv0, zero_add, pow_zero, inv_one, pow_one] at e ⊢
        linarith
      · have e := hV.2.2.1.2 w hw
        simp only [stepByStep_neckObj, hzm, hG0] at e
        linarith
    · have hμ0 : μ 0 = 0 := by
        by_contra hc
        have := hmin 0 hc
        omega
      rw [hμ0] at h102
      have hzm1 := hV.2.2.2.2.1
      have hc0 : zm1 + κ = 0 := by linarith
      have e0 := (hV.1 m h0).1
      have e1 := (hV.1 (m + 1) (by omega)).2.2 0 le_rfl
      rw [← (hV.1 (m + 1) (by omega)).1] at e1
      have hκ0 : κ = 0 := by linarith
      simp only [stepByStep_leaderObj, hzm, hG0, hc0] at e0 e1
      have hp := stepByStep_profit_succ lam m
      refine ⟨by linarith, by rw [hκ0]; linarith, fun w hw => ?_⟩
      have e := (hV.1 m h0).2.2 w hw
      simp only [stepByStep_leaderObj, hzm, hG0] at e
      linarith
  obtain ⟨hzm1, hD, hopt⟩ := key
  have hDγ := stepByStepK0_increment_le hG0 hd hopt
  -- labour share
  have hpow : ∀ n, 0 < lam ^ n := fun n => pow_pos hlam0 n
  have hωm : ω * lam ^ m ≤ 1 := by
    have hle : ∑ n ∈ range (N + 1), μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) ≤
        ∑ n ∈ range (N + 1), μ n * (ω * lam ^ m)⁻¹ := by
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases hn : μ n = 0
      · rw [hn, zero_mul, zero_mul]
      have hzn : z n = 0 := (mul_eq_zero.1 (hzμ n)).resolve_left hn
      have hrd : stepByStep_rdLabour G z zm1 n = 0 := by
        unfold stepByStep_rdLabour
        split_ifs with hn0
        · rw [← hn0, hzn, hG0, mul_zero]
        · rw [hzn, hzm1, hG0, add_zero]
      rw [hrd, add_zero]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hω (hpow m)) ?_) (hμ.1 n)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam.le (hmin n hn)) hω.le
    rw [hL, ← Finset.sum_mul, hμ.2.2.1, one_mul] at hle
    exact (one_le_inv₀ (mul_pos hω (hpow m))).1 hle
  have hω' : ω ≤ (lam ^ m)⁻¹ := by rwa [← one_div, le_div_iff₀ (hpow m)]
  have h1 : (ρ + κ) * (v (m + 1) - v m) ≤ (ρ + κ) * ((lam ^ m)⁻¹ * γ) :=
    mul_le_mul_of_nonneg_left (hDγ.trans (mul_le_mul_of_nonneg_right hω' hγ.le)) (by linarith)
  have h2 : (lam ^ m)⁻¹ * (1 - lam⁻¹) ≤ (lam ^ m)⁻¹ * ((ρ + κ) * γ) := by linarith
  exact le_of_mul_le_mul_left h2 (inv_pos.2 (hpow m))

/-- **The no-R&D steady state**: if `1 − lam⁻¹ ≤ (ρ + κ)γ` and `G(z) ≥ γz`, `G(0) = 0`, then
all industries neck and neck, `ω = 1`, no R&D and `vₙ = (1 − lam^{−n})/(ρ + κ)` is a steady-state
equilibrium with zero growth (`κ ≥ 0`). -/
theorem stepByStepK0_zero_growth_eqm {lam ρ κ γ : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hG0 : G 0 = 0) (hγ : 0 < γ) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hcond : 1 - lam⁻¹ ≤ (ρ + κ) * γ) :
    definition_14_1 lam ρ κ G 0 stepByStep_instZeroMu
      (fun n => stepByStep_profit lam n / (ρ + κ)) 0 (fun _ => 0) 0 1 0 := by
  have hc : 0 < ρ + κ := by linarith
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  have hμ0 : stepByStep_instZeroMu 0 = 1 := by simp [stepByStep_instZeroMu]
  have hμn : ∀ n, 0 < n → stepByStep_instZeroMu n = 0 := fun n hn => by
    simp [stepByStep_instZeroMu, show n ≠ 0 by omega]
  have hp0 := stepByStep_profit_zero lam
  have hinc : ∀ n w, 0 ≤ w →
      w * (stepByStep_profit lam (n + 1) / (ρ + κ) - stepByStep_profit lam n / (ρ + κ)) ≤
        G w := by
    intro n w hw
    refine le_trans ?_ (hGγ w hw)
    rw [mul_comm γ]
    refine mul_le_mul_of_nonneg_left ?_ hw
    rw [← sub_div, div_le_iff₀ hc, stepByStep_profit_succ]
    have h1 : (lam ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hlam.le)
    have h2 : 0 ≤ 1 - lam⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hlam.le)
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  refine ⟨⟨fun n => ?_, fun n hn => hμn n hn, by simp [hμ0], fun n hn => ?_, ?_⟩,
    ⟨fun n hn => ⟨?_, le_rfl, fun x hx => ?_⟩, ?_, ⟨le_rfl, fun x hx => ?_⟩, ?_,
      ⟨le_rfl, fun x hx => ?_⟩⟩, ⟨1 / (ρ + κ), ?_⟩, ⟨one_pos, ?_⟩, ?_⟩
  · unfold stepByStep_instZeroMu; split_ifs <;> norm_num
  · rw [hμn (n + 1) (by omega)]; ring
  · rw [hμn 1 (by omega)]; ring
  · simp only [stepByStep_leaderObj, hG0, hp0]; field_simp; ring
  · simp only [stepByStep_leaderObj, hG0]
    linarith [hinc n x hx]
  · simp [stepByStep_neckObj, hp0, hG0]
  · have := hinc 0 x hx
    simp only [stepByStep_neckObj, hG0, zero_add] at this ⊢
    linarith
  · simp [stepByStep_followerObj, hp0, hG0]
  · simp only [stepByStep_followerObj, hp0, hG0, zero_div, sub_zero, mul_zero]
    linarith [hGnn x hx]
  · rintro _ ⟨n, rfl⟩
    exact div_le_div_of_nonneg_right (stepByStep_profit_le_one (by linarith) n) hc.le
  · simp [stepByStep_rdLabour, hμ0, hG0]
  · simp [stepByStep_growthRate]

/-- **Zero growth is possible iff `1 − lam⁻¹ ≤ (ρ + κ)G′(0)`** (Acemoglu, §14.4 and Exercise
14.31, for every `κ ≥ 0`): a steady-state equilibrium with `g = 0` exists exactly when a
one-step lead is not worth the first unit of R&D at `ω = 1`. -/
theorem stepByStepK0_zero_growth_iff {lam ρ κ γ : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) :
    (∃ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω : ℝ),
      definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω 0) ↔ 1 - lam⁻¹ ≤ (ρ + κ) * γ :=
  ⟨fun ⟨_, _, _, _, _, _, _, h⟩ => stepByStepK0_zero_growth_cond hlam hρ hκ hconv hG0 hγ hd h,
    fun h => ⟨_, _, _, _, _, _, _, stepByStepK0_zero_growth_eqm hlam hρ hκ hG0 hγ
      (fun _ hx => stepByStepK0_G_ge hconv hG0 hd hx) h⟩⟩

/-! ### Positive growth -/

/-- **Positive growth in every steady state when `(ρ + κ)G′(0) < 1 − lam⁻¹`** (`κ ≥ 0`): then
`g > 0`, neck-and-neck firms do R&D and are a positive share of industries, and when `κ = 0`
followers do R&D (`z₋₁ > 0`). -/
theorem stepByStepK0_positive_growth {lam ρ κ γ : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hcond : (ρ + κ) * γ < 1 - lam⁻¹) {N : ℕ}
    {μ v : ℕ → ℝ} {vm1 : ℝ} {z : ℕ → ℝ} {zm1 ω g : ℝ}
    (h : definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω g) :
    0 < g ∧ 0 < z 0 ∧ 0 < μ 0 ∧ (κ = 0 → 0 < zm1) := by
  have hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x := fun x hx => stepByStepK0_G_ge hconv hG0 hd hx
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact absurd (stepByStepK0_zero_growth_cond hlam hρ hκ hconv hG0 hγ hd h) (not_le.2 hcond)
  obtain ⟨hμ, hV, -, ⟨hω, -⟩, hg⟩ := h
  have hz : ∀ n, 0 ≤ z n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hV.2.2.1.1
    · exact (hV.1 n hn).2.1
  have hgpos : 0 < g :=
    lt_of_le_of_ne (hg ▸ stepByStep_growthRate_nonneg hlam.le hz hμ.1) (Ne.symm hg0)
  have hzm := hV.2.2.2.2.1
  have hzm1 : κ = 0 → 0 < zm1 := by
    rintro rfl
    refine lt_of_le_of_ne hzm fun h0 => hg0 ?_
    rw [hg]
    exact exercise_14_31_1 (h0 ▸ hμ)
  have hc : 0 < zm1 + κ := by
    rcases eq_or_lt_of_le hκ with h0 | h0
    · have := hzm1 h0.symm; linarith
    · linarith
  have h102 := equation_14_102 hμ
  have hz0 : 0 < z 0 := by
    refine lt_of_le_of_ne (hz 0) fun h0 => hg0 ?_
    obtain ⟨-, -, hzm0⟩ := stepByStepK0_neck_zero hlam hρ hκ hω hγ hG0 hGγ hV h0.symm
    have hκ0 : 0 < κ := by linarith
    rw [← h0] at h102
    have hμ0 : μ 0 = 1 := by
      have : (1 - μ 0) * (zm1 + κ) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_right hc.ne'
      linarith
    have hpart : ∀ n, 1 ≤ n → μ n = 0 := by
      intro n hn
      by_cases hnN : n ≤ N
      · have hs := hμ.2.2.1
        rw [Finset.sum_range_succ', hμ0] at hs
        have hs0 : ∑ k ∈ range N, μ (k + 1) = 0 := by linarith
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        exact (Finset.sum_eq_zero_iff_of_nonneg fun n _ => hμ.1 _).1 hs0 k
          (Finset.mem_range.2 (by omega))
      · exact hμ.2.1 n (by omega)
    rw [hg, stepByStep_growthRate, ← h0, Finset.sum_eq_zero fun n hn => by
      rw [hpart n (Finset.mem_Ico.1 hn).1, zero_mul]]
    ring
  refine ⟨hgpos, hz0, lt_of_le_of_ne (hμ.1 0) fun h0 => ?_, hzm1⟩
  rw [← h0] at h102
  linarith

/-- With full patent protection (`κ = 0`) a steady state has positive growth iff followers do
R&D (`z₋₁ > 0`). -/
theorem stepByStepK0_growth_pos_iff {lam ρ γ : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hG0 : G 0 = 0) (hγ : 0 < γ) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x) {N : ℕ}
    {μ v : ℕ → ℝ} {vm1 : ℝ} {z : ℕ → ℝ} {zm1 ω g : ℝ}
    (h : definition_14_1 lam ρ 0 G N μ v vm1 z zm1 ω g) : 0 < g ↔ 0 < zm1 := by
  obtain ⟨hμ, hV, -, ⟨hω, -⟩, hg⟩ := h
  have hz : ∀ n, 0 ≤ z n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hV.2.2.1.1
    · exact (hV.1 n hn).2.1
  refine ⟨fun hgp => lt_of_le_of_ne hV.2.2.2.2.1 fun h0 => ?_, fun hzm => ?_⟩
  · rw [hg, exercise_14_31_1 (h0 ▸ hμ)] at hgp
    exact lt_irrefl _ hgp
  · refine lt_of_le_of_ne (hg ▸ stepByStep_growthRate_nonneg hlam.le hz hμ.1) fun h0 => ?_
    have hzμ := stepByStepK0_growth_zero hlam hz hμ.1 hμ.2.1 (hg ▸ h0.symm) 0
    have h102 := equation_14_102 hμ
    have hμ0 : μ 0 = 1 := by
      have : (1 - μ 0) * (zm1 + 0) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_right (by linarith)
      linarith
    rw [hμ0, one_mul] at hzμ
    obtain ⟨-, -, hzm0⟩ := stepByStepK0_neck_zero hlam hρ le_rfl hω hγ hG0 hGγ hV hzμ
    linarith

/-! ### When followers do R&D, and non-existence -/

/-- **A necessary condition for follower R&D at `κ = 0`**: in a steady state with `z₋₁ > 0` the
neck-and-neck rate `x = z₀ > 0` satisfies `G′(0)(ρ + x) ≤ xG′(x) − G(x)`. (By (14.95),
`(ρ + x)v₀ = ω(xG′(x) − G(x)) + xv₋₁`, so `(ρ + x)(v₀ − v₋₁) ≤ ω(xG′(x) − G(x))`, while the
follower's first unit of R&D needs `v₀ − v₋₁ ≥ ωG′(0)`.) The condition does not involve `ω`. -/
theorem stepByStepK0_follower_active {lam ρ γ : ℝ} {G G' : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hG0 : G 0 = 0) (hγ : 0 < γ) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x) {ω : ℝ} (hω : 0 < ω) {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hV : stepByStep_IsValueSystem lam ρ 0 ω G v vm1 z zm1)
    (hzm : 0 < zm1) : 0 < z 0 ∧ γ * (ρ + z 0) ≤ z 0 * G' (z 0) - G (z 0) := by
  have hz0 : 0 < z 0 := by
    refine lt_of_le_of_ne hV.2.2.1.1 fun h0 => ?_
    obtain ⟨-, -, h⟩ := stepByStepK0_neck_zero hlam hρ le_rfl hω hγ hG0 hGγ hV h0.symm
    linarith
  refine ⟨hz0, ?_⟩
  have hNo : ∀ x, stepByStep_neckObj ω G v vm1 (z 0) x =
      z 0 * (vm1 - v 0) + x * (v 1 - v 0) - ω * G x :=
    fun x => by unfold stepByStep_neckObj; ring
  have hfoc := equation_14_97 hNo hV.2.2.1 hz0 (hGd _ hz0)
  have e0 := hV.2.1
  have em := hV.2.2.2.1
  have hm := hV.2.2.2.2.2 0 le_rfl
  simp only [stepByStep_followerObj, hG0, add_zero, mul_zero, zero_mul, neg_zero] at em hm
  simp only [stepByStep_neckObj, hfoc] at e0
  -- the follower's increment is at least `ωγ`
  have hE : ω * γ ≤ v 0 - vm1 := by
    have h1 := mul_le_mul_of_nonneg_left (hGγ zm1 hzm.le) hω.le
    have h2 : zm1 * (ω * γ) ≤ zm1 * (v 0 - vm1) := by linarith
    exact le_of_mul_le_mul_left h2 hzm
  have h3 : (ρ + z 0) * (ω * γ) ≤ (ρ + z 0) * (v 0 - vm1) :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have h4 : ω * (γ * (ρ + z 0)) ≤ ω * (z 0 * G' (z 0) - G (z 0)) := by linarith
  exact le_of_mul_le_mul_left h4 hω

/-- **Non-existence with full patent protection.** Let `κ = 0`. If `ρG′(0) < 1 − lam⁻¹` (so
that leaders at every labour-market-clearing wage want to innovate) but
`xG′(x) − G(x) < G′(0)(ρ + x)` for all `x > 0` (so that followers never do R&D, whatever `ω`),
no steady-state equilibrium exists: technology gaps only ever widen. -/
theorem stepByStepK0_not_exists {lam ρ γ : ℝ} {G G' : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hcond : ρ * γ < 1 - lam⁻¹) (hlow : ∀ x, 0 < x → x * G' x - G x < γ * (ρ + x)) :
    ¬ stepByStep_SteadyStateExists lam ρ 0 G := by
  rintro ⟨N, μ, v, vm1, z, zm1, ω, g, h⟩
  obtain ⟨-, -, -, hzm⟩ := stepByStepK0_positive_growth hlam hρ le_rfl hconv hG0 hγ hd
    (by rwa [add_zero]) h
  obtain ⟨hz0, hle⟩ := stepByStepK0_follower_active hlam hρ hG0 hγ
    (fun x hx => stepByStepK0_G_ge hconv hG0 hd hx) hGd h.2.2.2.1.1 h.2.1 (hzm rfl)
  linarith [hlow _ hz0]

/-- The R&D cost of the counterexample, `G(z) = z(1 + log(1 + z))`. -/
noncomputable def stepByStepK0_cexG (x : ℝ) : ℝ := x * (1 + log (1 + x))

/-- Its marginal cost `G′(z) = 1 + log(1 + z) + z/(1 + z)`. -/
noncomputable def stepByStepK0_cexG' (x : ℝ) : ℝ := 1 + log (1 + x) + x / (1 + x)

theorem stepByStepK0_cexG_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt stepByStepK0_cexG (stepByStepK0_cexG' x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
  have h2 := (h1.log (by positivity)).const_add 1
  exact ((hasDerivAt_id x).mul h2).congr_deriv (by
    unfold stepByStepK0_cexG'; simp only [id]; ring)

/-- The counterexample cost satisfies all the assumptions of §14.4: strictly convex, `G(0) = 0`,
`G′(0) = 1`, `G(z) ≥ z`, superlinear. -/
theorem stepByStepK0_cexG_props : StrictConvexOn ℝ (Ici 0) stepByStepK0_cexG ∧
    ContinuousOn stepByStepK0_cexG (Ici 0) ∧ stepByStepK0_cexG 0 = 0 ∧
    (∀ x, 0 ≤ x → 1 * x ≤ stepByStepK0_cexG x) ∧
    ∀ B : ℝ, ∃ z, 0 < z ∧ B * z < stepByStepK0_cexG z := by
  have hcont : ContinuousOn stepByStepK0_cexG (Ici 0) := fun x hx =>
    (stepByStepK0_cexG_deriv hx).continuousAt.continuousWithinAt
  refine ⟨?_, hcont, by simp [stepByStepK0_cexG], fun x hx => ?_, fun B => ?_⟩
  · refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hcont ?_
    rw [interior_Ici]
    intro x hx y hy hxy
    have hx0 : (0 : ℝ) < x := hx
    have hy0 : (0 : ℝ) < y := hy
    rw [(stepByStepK0_cexG_deriv hx0.le).deriv, (stepByStepK0_cexG_deriv hy0.le).deriv]
    unfold stepByStepK0_cexG'
    have h1 : log (1 + x) < log (1 + y) := log_lt_log (by linarith) (by linarith)
    have h2 : x / (1 + x) < y / (1 + y) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith
  · have := mul_nonneg hx (log_nonneg (by linarith : (1 : ℝ) ≤ 1 + x))
    unfold stepByStepK0_cexG; linarith
  · refine ⟨exp |B|, exp_pos _, ?_⟩
    have h1 : |B| ≤ log (1 + exp |B|) := by
      rw [le_log_iff_exp_le (by positivity)]; linarith
    unfold stepByStepK0_cexG
    nlinarith [exp_pos |B|, le_abs_self B]

/-- **Counterexample**: `lam = 2`, `ρ = 1/4`, `κ = 0`, `G(z) = z(1 + log(1 + z))` has no
steady-state equilibrium. -/
theorem stepByStepK0_cex : ¬ stepByStep_SteadyStateExists 2 (1 / 4) 0 stepByStepK0_cexG := by
  refine stepByStepK0_not_exists (γ := 1) (G' := stepByStepK0_cexG') (by norm_num) (by norm_num)
    stepByStepK0_cexG_props.1.convexOn (by simp [stepByStepK0_cexG]) one_pos ?_
    (fun x hx => stepByStepK0_cexG_deriv hx.le) (by norm_num) fun x hx => ?_
  · have h := (stepByStepK0_cexG_deriv le_rfl).hasDerivWithinAt (s := Ici 0)
    simpa [stepByStepK0_cexG'] using h
  · have e : x * stepByStepK0_cexG' x - stepByStepK0_cexG x = x * (x / (1 + x)) := by
      unfold stepByStepK0_cexG' stepByStepK0_cexG; ring
    have h1 : x / (1 + x) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [e]
    nlinarith

/-- Acemoglu, existence remark, MS p. 552, with the book's `κ ≥ 0` allowed to be zero: false for
R&D costs that satisfy every assumption under which existence holds for `κ > 0`
(`stepByStep_steadyStateExists_holds`), even with `G` strictly convex. -/
theorem stepByStep_steadyStateExists_printed_false :
    ¬ ∀ (lam ρ κ γ : ℝ) (G : ℝ → ℝ), 1 < lam → 0 < ρ → 0 ≤ κ → StrictConvexOn ℝ (Ici 0) G →
      ContinuousOn G (Ici 0) → G 0 = 0 → 0 < γ → (∀ x, 0 ≤ x → γ * x ≤ G x) →
      (∀ B : ℝ, ∃ z, 0 < z ∧ B * z < G z) → stepByStep_SteadyStateExists lam ρ κ G := fun h =>
  stepByStepK0_cex (h 2 (1 / 4) 0 1 _ (by norm_num) (by norm_num) le_rfl
    stepByStepK0_cexG_props.1 stepByStepK0_cexG_props.2.1 stepByStepK0_cexG_props.2.2.1 one_pos
    stepByStepK0_cexG_props.2.2.2.1 stepByStepK0_cexG_props.2.2.2.2)

/-! ### Exercise 14.31 (1) -/

/-- Acemoglu, Exercise 14.31(1), MS p. 561: the exercise claims zero growth at `κ = 0` when
`G′(0)` is small. With the printed bound corrected to `G′(0) < (1 − lam⁻¹)/ρ` the opposite holds:
no steady-state equilibrium has zero growth, and in each one followers do R&D. (If followers never
want to do R&D, there is no steady state at all: `stepByStepK0_not_exists`.) -/
theorem exercise_14_31_1_intended_false {lam ρ γ : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hcond : γ < (1 - lam⁻¹) / ρ) {N : ℕ}
    {μ v : ℕ → ℝ} {vm1 : ℝ} {z : ℕ → ℝ} {zm1 ω g : ℝ}
    (h : definition_14_1 lam ρ 0 G N μ v vm1 z zm1 ω g) : 0 < g ∧ 0 < zm1 := by
  rw [lt_div_iff₀ hρ] at hcond
  have := stepByStepK0_positive_growth hlam hρ le_rfl hconv hG0 hγ hd (by linarith) h
  exact ⟨this.1, this.2.2.2 rfl⟩

/-- Acemoglu, Exercise 14.31(1), corrected: with `κ = 0`, a steady state with no follower R&D
(the hypothesis `z₋₁ = 0` of `exercise_14_31_1`), equivalently with zero growth, exists iff
`(1 − lam⁻¹)/ρ ≤ G′(0)`: the reverse of the exercise's first inequality. -/
theorem exercise_14_31_1_corrected {lam ρ γ : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) :
    (∃ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (ω g : ℝ),
      definition_14_1 lam ρ 0 G N μ v vm1 z 0 ω g) ↔ (1 - lam⁻¹) / ρ ≤ γ := by
  have hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x := fun x hx => stepByStepK0_G_ge hconv hG0 hd hx
  rw [div_le_iff₀ hρ]
  constructor
  · rintro ⟨N, μ, v, vm1, z, ω, g, h⟩
    have hg : g = 0 := by rw [h.2.2.2.2]; exact exercise_14_31_1 h.1
    have := stepByStepK0_zero_growth_cond hlam hρ le_rfl hconv hG0 hγ hd (hg ▸ h)
    linarith
  · intro hc
    exact ⟨_, _, _, _, _, _, _, stepByStepK0_zero_growth_eqm hlam hρ le_rfl hG0 hγ hGγ
      (by linarith)⟩

/-! ### Solved instances with `κ = 0` and positive growth -/

/-- Gap distribution on `{0, 1}` with inflow `2x` and outflow `y`. -/
noncomputable def stepByStepK0_mu (x y : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then y / (y + 2 * x) else if n = 1 then 2 * x / (y + 2 * x) else 0

/-- Leader and neck-and-neck values when only neck-and-neck firms (rate `x`) and followers
(rate `y`) do R&D. -/
noncomputable def stepByStepK0_v (lam ρ y v0 : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then v0 else (stepByStep_profit lam n + y * v0) / (ρ + y)

/-- **Solved steady states with `κ = 0` and follower R&D**, `G(z) = az + bz²`: neck-and-neck rate
`x > 0`, follower rate `y > 0`, no R&D by leaders. The hypotheses are the neck-and-neck Bellman
equation, the first-order condition for `x`, the condition that a one-step leader abstains, and
labour market clearing. Growth is `2μ₀x·log lam > 0`. -/
theorem stepByStepK0_quadratic_eqm {lam ρ x y ω a b : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ)
    (hx : 0 < x) (hy : 0 < y) (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (h1 : a * (ρ + x) = b * (x ^ 2 - 2 * x * y - y ^ 2 - 2 * ρ * y))
    (h2 : 1 - lam⁻¹ = ω * ((ρ + y) * (a + 2 * b * x) + (b * y ^ 2 + ρ * a + 2 * ρ * b * y)))
    (h3 : (ρ + y) * (a + 2 * b * x) + (b * y ^ 2 + ρ * a + 2 * ρ * b * y) ≤ lam * a * (ρ + y))
    (h4 : ω * (y + 2 * x) = y + 2 * x * lam⁻¹ +
      ω * (y * (2 * (a * x + b * x ^ 2)) + 2 * x * (a * y + b * y ^ 2))) :
    definition_14_1 lam ρ 0 (fun w => a * w + b * w ^ 2) 1 (stepByStepK0_mu x y)
      (stepByStepK0_v lam ρ y (ω * (b * y ^ 2 / ρ + a + 2 * b * y))) (ω * b * y ^ 2 / ρ)
      (fun n => if n = 0 then x else 0) y ω (log lam * (2 * (y / (y + 2 * x)) * x)) := by
  set v0 := ω * (b * y ^ 2 / ρ + a + 2 * b * y) with hv0
  set v := stepByStepK0_v lam ρ y v0 with hv
  have hlam0 : 0 < lam := by linarith
  have hs : 0 < y + 2 * x := by positivity
  have hc : 0 < ρ + y := by positivity
  have hρv0 : ρ * v0 = ω * (b * y ^ 2 + ρ * a + 2 * ρ * b * y) := by rw [hv0]; field_simp
  have hE : v0 - ω * b * y ^ 2 / ρ = ω * (a + 2 * b * y) := by rw [hv0]; ring
  have hv00 : v 0 = v0 := by simp [hv, stepByStepK0_v]
  have hvn : ∀ n, 1 ≤ n → v n = (stepByStep_profit lam n + y * v0) / (ρ + y) := fun n hn => by
    simp [hv, stepByStepK0_v, show n ≠ 0 by omega]
  have hvn' : ∀ n, 1 ≤ n → (ρ + y) * v n = stepByStep_profit lam n + y * v0 := fun n hn => by
    rw [hvn n hn, mul_div_cancel₀ _ hc.ne']
  have hp1 : stepByStep_profit lam 1 = 1 - lam⁻¹ := by simp [stepByStep_profit]
  have hD0 : v 1 - v0 = ω * (a + 2 * b * x) := by
    have e := hvn' 1 le_rfl
    rw [hp1, h2] at e
    have : (ρ + y) * (v 1 - v0) = (ρ + y) * (ω * (a + 2 * b * x)) := by
      linear_combination e - hρv0
    exact mul_left_cancel₀ hc.ne' this
  have hDn : ∀ n, 1 ≤ n → v (n + 1) - v n ≤ ω * a := by
    intro n hn
    have e1 := hvn' n hn
    have e2 := hvn' (n + 1) (by omega)
    have hp := stepByStep_profit_succ lam n
    have hinv : (lam ^ n)⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam0 (le_self_pow₀ hlam.le (by omega))
    have hl2 : 0 ≤ 1 - lam⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hlam.le)
    have e3 := mul_le_mul_of_nonneg_right hinv hl2
    have e4 : lam⁻¹ * (1 - lam⁻¹) ≤ (ρ + y) * (ω * a) := by
      rw [h2, inv_mul_le_iff₀ hlam0]
      have := mul_le_mul_of_nonneg_left h3 hω.le
      linarith
    have e5 : (ρ + y) * (v (n + 1) - v n) ≤ (ρ + y) * (ω * a) := by linarith
    exact le_of_mul_le_mul_left e5 hc
  have hμ0 : stepByStepK0_mu x y 0 = y / (y + 2 * x) := by simp [stepByStepK0_mu]
  have hμ1 : stepByStepK0_mu x y 1 = 2 * x / (y + 2 * x) := by simp [stepByStepK0_mu]
  have hμn : ∀ n, 2 ≤ n → stepByStepK0_mu x y n = 0 := fun n hn => by
    simp [stepByStepK0_mu, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hv0nn : 0 ≤ v0 := by positivity
  refine ⟨⟨fun n => ?_, fun n hn => hμn n (by omega), ?_, fun n hn => ?_, ?_⟩,
    ⟨fun n hn => ⟨?_, ?_, fun w hw => ?_⟩, ?_, ⟨?_, fun w hw => ?_⟩, ?_, ⟨hy.le, fun w hw => ?_⟩⟩,
    ⟨max v0 ((1 + y * v0) / (ρ + y)), ?_⟩, ⟨hω, ?_⟩, ?_⟩
  · unfold stepByStepK0_mu; split_ifs <;> positivity
  · rw [Finset.sum_range_succ, Finset.sum_range_one, hμ0, hμ1, ← add_div, div_self hs.ne']
  · rw [hμn (n + 1) (by omega)]; simp [show n ≠ 0 by omega]
  · simp only [hμ0, hμ1, one_ne_zero, ite_false, ite_true]; ring
  · simp only [stepByStep_leaderObj, show n ≠ 0 by omega, ite_false, hv00]
    linear_combination hvn' n hn
  · simp [show n ≠ 0 by omega]
  · simp only [stepByStep_leaderObj, show n ≠ 0 by omega, ite_false]
    nlinarith [mul_le_mul_of_nonneg_left (hDn n hn) hw, mul_nonneg hω.le (mul_nonneg hb.le
      (sq_nonneg w))]
  · simp only [stepByStep_neckObj, ite_true, hv00, hD0]
    linear_combination hρv0 - x * hE + ω * h1
  · simp [hx.le]
  · simp only [stepByStep_neckObj, ite_true, hv00, hD0]
    nlinarith [mul_nonneg (mul_nonneg hω.le hb.le) (sq_nonneg (w - x))]
  · simp only [stepByStep_followerObj, hv00, hE]
    field_simp; ring
  · simp only [stepByStep_followerObj, hv00, hE]
    nlinarith [mul_nonneg (mul_nonneg hω.le hb.le) (sq_nonneg (w - y))]
  · rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hv00]; exact le_max_left _ _
    · rw [hvn n hn]
      refine le_trans (div_le_div_of_nonneg_right ?_ hc.le) (le_max_right _ _)
      linarith [stepByStep_profit_le_one hlam0 n]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, hμ0, hμ1]
    simp only [stepByStep_rdLabour, ite_true, one_ne_zero, ite_false, pow_zero, pow_one]
    have e : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0.ne'
    have h5 : ω * lam * (y + 2 * x) = y * lam + 2 * x +
        ω * lam * (y * (2 * (a * x + b * x ^ 2)) + 2 * x * (a * y + b * y ^ 2)) := by
      linear_combination lam * h4 + 2 * x * e
    field_simp
    linear_combination -h5
  · simp only [stepByStep_growthRate, hμ0, Finset.sum_Ico_succ_top (le_refl 1),
      Finset.Ico_self, Finset.sum_empty, one_ne_zero, ite_false, ite_true]
    ring

/-- **A solved instance with `κ = 0` and positive growth**: `lam = 9`, `ρ = 1/8`,
`G(z) = (64/129)z + (64/43)z²`; `z₀ = 1`, `z₋₁ = 1/4`, `zₙ = 0` for `n ≥ 1`, `μ₀ = 1/9`,
`μ₁ = 8/9`, `ω = 43/75`, `g = (2/9) log 9`. Here `ρG′(0) = 8/129 < 1 − lam⁻¹ = 8/9`. -/
theorem stepByStepK0_instance_positive :
    definition_14_1 9 (1 / 8) 0 (fun w => 64 / 129 * w + 64 / 43 * w ^ 2) 1
      (stepByStepK0_mu 1 (1 / 4)) (stepByStepK0_v 9 (1 / 8) (1 / 4) (256 / 225)) (32 / 75)
      (fun n => if n = 0 then 1 else 0) (1 / 4) (43 / 75) (2 / 9 * log 9) := by
  have h := stepByStepK0_quadratic_eqm (lam := 9) (ρ := 1 / 8) (x := 1) (y := 1 / 4)
    (ω := 43 / 75) (a := 64 / 129) (b := 64 / 43) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num
  ring

/-- **Multiplicity at `κ = 0`**: for `lam = 20`, `ρ = 9/10`,
`G(z) = (697/503)z + (1640/503)z²` the condition `1 − lam⁻¹ ≤ ρG′(0)` holds, so the no-R&D steady
state exists, and there is also a steady state with positive growth (`z₀ = 1`, `z₋₁ = 1/20`,
`ω = 503/4797`, `g = (2/41) log 20`). So this condition does not exclude growth: it is sharp for
the existence of a zero-growth steady state, not for its uniqueness. -/
theorem stepByStepK0_multiplicity :
    (∃ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω : ℝ), definition_14_1 20 (9 / 10) 0
        (fun w => 697 / 503 * w + 1640 / 503 * w ^ 2) N μ v vm1 z zm1 ω 0) ∧
      ∃ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ), definition_14_1 20 (9 / 10) 0
        (fun w => 697 / 503 * w + 1640 / 503 * w ^ 2) N μ v vm1 z zm1 ω g ∧ 0 < g := by
  refine ⟨⟨_, _, _, _, _, _, _, stepByStepK0_zero_growth_eqm (γ := 697 / 503) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (fun x hx => by nlinarith [sq_nonneg x])
    (by norm_num)⟩, _, _, _, _, _, _, _, _, stepByStepK0_quadratic_eqm (x := 1) (y := 1 / 20)
    (ω := 503 / 4797) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have := log_pos (by norm_num : (1 : ℝ) < 20)
  positivity

end StepByStepNoExpiry

end Acemoglu.Schumpeterian
