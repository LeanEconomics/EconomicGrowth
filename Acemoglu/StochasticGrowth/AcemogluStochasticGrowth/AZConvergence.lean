/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticGrowth.AZDynamics

/-! # Acemoglu Ch. 17.6.3: almost sure convergence to `K^SS` (Proposition 17.10)

Acemoglu, *Introduction to Modern Economic Growth*, Proposition 17.10 and Exercise 17.27(1),
MS pp. 683, 694. The state of nature `j(t)` is drawn independently each period from the uniform
distribution on `[0, 1]`; investment pays off when `j(t) ≤ n*[K(t)]`, so (17.51) holds.

Deterministic part (any sequence of states in `[0, 1]`):
* `azDynamics_path`: the capital path of (17.51); `azDynamics_path_pos`.
* `azDynamics_path_absorbed`, `azDynamics_path_tendsto_of_absorbed`: once `Γ K^α ≥ D` (region
  III) all risk is diversified and `K(t) → K^SS`.
* `azDynamics_doubling`: for low capital both branches at least double `K` (region I);
  `equation_17_53_bad`: the bad quasi steady state `K^QSSB ∈ (0, K̄)` of (17.53) exists, with
  growth below it whatever the state (region I) and contraction after bad draws above it
  (region II); `azDynamics_regionIV_unreachable`: region IV is never entered from below;
  `azDynamics_path_frequently_ge`: the path returns above a fixed level `κ > 0` infinitely often.
* `azDynamics_block_absorbs`: from `K ≥ κ`, a run of `L` states `j ≤ γ` (which are good whatever
  `K`, since `n* > γ`) reaches region III.

Probabilistic part:
* `proposition_17_10`: under (17.54) and `γ > 0`, `K(t) → K^SS` almost surely. The proof uses
  Lévy's extension of the Borel–Cantelli lemma (`MeasureTheory.ae_mem_limsup_atTop_iff`) along
  each residue class of time modulo `L`, with independence of the block of states
  `j(t), …, j(t + L − 1)` from the past (`ProbabilityTheory.indep_iSup_of_disjoint`).
* `exercise_17_27_1`: the same statement as Exercise 17.27(1).
* `azDynamics_uniform_instance`: the hypotheses on the states are satisfied by i.i.d. uniform
  coordinates on `ℕ → ℝ` under `Measure.infinitePi` (non-vacuity).
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology MeasureTheory ProbabilityTheory

section AZConvergence

/-- The capital path of (17.51) from `K(0) = K0` when the states of nature are `ω 0, ω 1, …`. -/
noncomputable def azDynamics_path (q Q D γ Γ α K0 : ℝ) (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => azDynamics_next q Q D γ Γ α (azDynamics_path q Q D γ Γ α K0 ω t) (ω t)

theorem azDynamics_next_pos {q Q D γ Γ α K j : ℝ} (hq : 0 < q) (hqQ : q < Q) (hΓ : 0 < Γ)
    (hK : 0 < K) (hj : j ≤ 1) : 0 < azDynamics_next q Q D γ Γ α K j := by
  have hQ : 0 < Q := by linarith
  unfold azDynamics_next
  split_ifs with h
  · exact azDynamics_good_pos hQ hΓ hK
  · push Not at h
    exact azDynamics_bad_pos hq hqQ hΓ hK (lt_of_lt_of_le h hj)

theorem azDynamics_path_pos {q Q D γ Γ α K0 : ℝ} {ω : ℕ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hΓ : 0 < Γ) (hK0 : 0 < K0) (hω : ∀ t, ω t ≤ 1) (t : ℕ) :
    0 < azDynamics_path q Q D γ Γ α K0 ω t := by
  induction t with
  | zero => exact hK0
  | succ t ih => exact azDynamics_next_pos hq hqQ hΓ ih (hω t)

/-- `Γ K^α ≥ D` iff `K ≥ K̄` (for `K ≥ 0`). -/
theorem azDynamics_absorbed_iff {D Γ α K : ℝ} (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α)
    (hK : 0 ≤ K) : D ≤ Γ * K ^ α ↔ azDynamics_Kbar D Γ α ≤ K := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hK hlt hα) hΓ
    rw [azDynamics_savings_Kbar hD hΓ hα] at this
    linarith
  · intro h
    have := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (azDynamics_Kbar_pos (α := α) hD hΓ).le h hα.le) hΓ.le
    rwa [azDynamics_savings_Kbar hD hΓ hα] at this

/-- In region III (`Γ K^α ≥ D`) every state is good. -/
theorem azDynamics_next_absorbed {q Q D γ Γ α K j : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hK : 0 < K) (habs : D ≤ Γ * K ^ α) (hj : j ≤ 1) :
    azDynamics_next q Q D γ Γ α K j = azDynamics_good Q Γ α K := by
  have h1 : azDynamics_nK q Q D γ Γ α K = 1 :=
    (azModel_nStar_eq_one_iff hq hqQ hγ1 hD (mul_pos hΓ (Real.rpow_pos_of_pos hK α))).2 habs
  unfold azDynamics_next
  rw [h1, ite_eq_left hj]

/-- Region III is invariant under the good branch when (17.54) holds. -/
theorem azDynamics_good_absorbed {Q D Γ α K : ℝ} (hQ : 0 < Q) (hD : 0 < D) (hΓ : 0 < Γ)
    (hα : 0 < α) (hα1 : α < 1) (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)))
    (hK : 0 < K) (habs : D ≤ Γ * K ^ α) : D ≤ Γ * azDynamics_good Q Γ α K ^ α := by
  have hKb := (azDynamics_absorbed_iff hD hΓ hα hK.le).1 habs
  have hbar := azDynamics_Kbar_pos (α := α) hD hΓ
  have hlt := azDynamics_Kbar_lt_KQSSG hQ hD hΓ hα hα1 h1754
  have h1 := azDynamics_good_gt hQ hΓ hα1 hbar hlt
  have h2 := azDynamics_good_mono hQ hΓ hα hbar.le hKb
  exact (azDynamics_absorbed_iff hD hΓ hα (azDynamics_good_pos hQ hΓ hK).le).2 (by linarith)

/-- Once in region III, the path follows the good branch for ever. -/
theorem azDynamics_path_absorbed {q Q D γ Γ α K0 : ℝ} {ω : ℕ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) (hα1 : α < 1)
    (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) (hK0 : 0 < K0) (hω : ∀ t, ω t ≤ 1)
    {t : ℕ} (habs : D ≤ Γ * azDynamics_path q Q D γ Γ α K0 ω t ^ α) (m : ℕ) :
    azDynamics_path q Q D γ Γ α K0 ω (t + m) =
        (azDynamics_good Q Γ α)^[m] (azDynamics_path q Q D γ Γ α K0 ω t) ∧
      D ≤ Γ * azDynamics_path q Q D γ Γ α K0 ω (t + m) ^ α := by
  have hQ : 0 < Q := by linarith
  induction m with
  | zero => exact ⟨rfl, habs⟩
  | succ m ih =>
    have hpos := azDynamics_path_pos (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω (t + m)
    have hstep : azDynamics_path q Q D γ Γ α K0 ω (t + (m + 1)) =
        azDynamics_good Q Γ α (azDynamics_path q Q D γ Γ α K0 ω (t + m)) := by
      rw [← add_assoc]
      exact azDynamics_next_absorbed hq hqQ hγ1 hD hΓ hpos ih.2 (hω _)
    refine ⟨?_, ?_⟩
    · rw [hstep, ih.1, Function.iterate_succ_apply']
    · rw [hstep]
      exact azDynamics_good_absorbed hQ hD hΓ hα hα1 h1754 hpos ih.2

/-- Once in region III, the path converges to `K^SS` (MS p. 682). -/
theorem azDynamics_path_tendsto_of_absorbed {q Q D γ Γ α K0 : ℝ} {ω : ℕ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) (hα1 : α < 1)
    (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) (hK0 : 0 < K0) (hω : ∀ t, ω t ≤ 1)
    {t : ℕ} (habs : D ≤ Γ * azDynamics_path q Q D γ Γ α K0 ω t ^ α) :
    Tendsto (azDynamics_path q Q D γ Γ α K0 ω) atTop (𝓝 (azDynamics_KQSSG Q Γ α)) := by
  have hQ : 0 < Q := by linarith
  rw [← Filter.tendsto_add_atTop_iff_nat t]
  have hpos := azDynamics_path_pos (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω t
  have h := azDynamics_good_iterate_tendsto (α := α) hQ hΓ hα hα1 hpos
  refine h.congr (fun m => ?_)
  rw [add_comm m t]
  exact (azDynamics_path_absorbed hq hqQ hγ1 hD hΓ hα hα1 h1754 hK0 hω habs m).1.symm

/-- Region I (MS p. 682): there is `κ > 0` such that below `κ` both branches of (17.51) at least
double the capital stock. -/
theorem azDynamics_doubling {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ κ > 0, ∀ K j, 0 < K → K < κ → j ≤ 1 → 2 * K ≤ azDynamics_next q Q D γ Γ α K j := by
  have hQ0 : 0 < Q := by linarith
  set s₀ := D / 2 with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hs₀D : s₀ < D := by linarith
  set n₀ := azModel_nStar q Q D γ s₀ with hn₀
  have hn₀1 : n₀ < 1 := by
    rw [hn₀]; unfold azModel_nStar; rw [ite_eq_left hs₀D]
    exact (azModel_nStarFormula_root hq hqQ hγ1 hD hs₀0 hs₀D).2.1
  set c₁ := q * (1 - n₀) * Γ with hc₁
  have hc₁0 : 0 < c₁ := mul_pos (mul_pos hq (by linarith)) hΓ
  set κ₀ := (s₀ / Γ) ^ (1 / α) with hκ₀
  have hκ₀0 : 0 < κ₀ := Real.rpow_pos_of_pos (div_pos hs₀0 hΓ) _
  have hκ₀s : Γ * κ₀ ^ α = s₀ := by
    rw [hκ₀, one_div, Real.rpow_inv_rpow (div_pos hs₀0 hΓ).le hα.ne']
    field_simp
  set κ₁ := (c₁ / 2) ^ (1 / (1 - α)) with hκ₁
  have hκ₁0 : 0 < κ₁ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min κ₀ κ₁, lt_min hκ₀0 hκ₁0, fun K j hK hKκ hj => ?_⟩
  have hK0 : K < κ₀ := lt_of_lt_of_le hKκ (min_le_left _ _)
  have hK1 : K < κ₁ := lt_of_lt_of_le hKκ (min_le_right _ _)
  have hKa := Real.rpow_pos_of_pos hK α
  -- savings below `s₀`, so `n*[K] ≤ n₀ < 1`
  have hsK : Γ * K ^ α ≤ s₀ := by
    rw [← hκ₀s]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le hK0.le hα.le) hΓ.le
  have hnK : azDynamics_nK q Q D γ Γ α K ≤ n₀ :=
    azModel_nStar_mono hq hqQ hγ1 hD hQ (mul_pos hΓ hKa) hsK
  obtain ⟨hnKγ, _⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK
  have hnK1 : azDynamics_nK q Q D γ Γ α K < 1 := lt_of_le_of_lt hnK hn₀1
  -- the bad branch is at least `c₁ K^α`
  have hd := azModel_denom_pos hq hqQ hnK1.le
  have hfac : q * (1 - n₀) ≤ q * (1 - azDynamics_nK q Q D γ Γ α K) /
      (Q - q * azDynamics_nK q Q D γ Γ α K) * Q := by
    have h1 : 1 ≤ Q / (Q - q * azDynamics_nK q Q D γ Γ α K) := by
      rw [le_div_iff₀ hd]
      nlinarith
    have h2 : q * (1 - n₀) ≤ q * (1 - azDynamics_nK q Q D γ Γ α K) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    have h3 : 0 ≤ q * (1 - azDynamics_nK q Q D γ Γ α K) := mul_nonneg hq.le (by linarith)
    calc q * (1 - n₀) ≤ q * (1 - azDynamics_nK q Q D γ Γ α K) * 1 := by linarith
      _ ≤ q * (1 - azDynamics_nK q Q D γ Γ α K) * (Q / (Q - q * azDynamics_nK q Q D γ Γ α K)) :=
          mul_le_mul_of_nonneg_left h1 h3
      _ = _ := by ring
  have hbad : c₁ * K ^ α ≤ azDynamics_bad q Q D γ Γ α K := by
    unfold azDynamics_bad
    rw [hc₁]
    have : q * (1 - azDynamics_nK q Q D γ Γ α K) / (Q - q * azDynamics_nK q Q D γ Γ α K) *
        (Q * (Γ * K ^ α)) = (q * (1 - azDynamics_nK q Q D γ Γ α K) /
          (Q - q * azDynamics_nK q Q D γ Γ α K) * Q) * (Γ * K ^ α) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hfac (mul_pos hΓ hKa).le
    linarith
  -- `c₁ K^α ≥ 2 K` below `κ₁`
  have hpow : K ^ (1 - α) < c₁ / 2 := by
    have := Real.rpow_lt_rpow hK.le hK1 (by linarith : 0 < 1 - α)
    rwa [hκ₁, one_div, Real.rpow_inv_rpow (by positivity) (by linarith)] at this
  have h2K : 2 * K ≤ c₁ * K ^ α := by
    conv_lhs => rw [azDynamics_split (α := α) hK]
    nlinarith
  have hgood := azDynamics_bad_lt_good (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ hK
  unfold azDynamics_next
  split_ifs <;> linarith

/-- The bad-state factor `r(n) = q (1 − n) / (Q − q n)` is nonincreasing in `n ∈ [0, 1]`. -/
theorem azDynamics_badFactor_anti {q Q n₁ n₂ : ℝ} (hq : 0 < q) (hqQ : q < Q) (h12 : n₁ ≤ n₂)
    (hn2 : n₂ ≤ 1) : q * (1 - n₂) / (Q - q * n₂) ≤ q * (1 - n₁) / (Q - q * n₁) := by
  have hd1 := azModel_denom_pos hq hqQ (h12.trans hn2)
  have hd2 := azModel_denom_pos hq hqQ hn2
  rw [div_le_div_iff₀ hd2 hd1]
  nlinarith [mul_le_mul_of_nonneg_left h12 (by linarith : (0 : ℝ) ≤ Q - q)]

/-- `K = K^{1−α}` times `K^α` rearranged: the bad branch exceeds `K` iff
`r(n*[K]) Q Γ > K^{1−α}`. -/
theorem azDynamics_bad_gt_iff {q Q D γ Γ α K : ℝ} (hK : 0 < K) :
    K < azDynamics_bad q Q D γ Γ α K ↔
      K ^ (1 - α) < q * (1 - azDynamics_nK q Q D γ Γ α K) /
        (Q - q * azDynamics_nK q Q D γ Γ α K) * (Q * Γ) := by
  have hKa := Real.rpow_pos_of_pos hK α
  have e : azDynamics_bad q Q D γ Γ α K = (q * (1 - azDynamics_nK q Q D γ Γ α K) /
      (Q - q * azDynamics_nK q Q D γ Γ α K) * (Q * Γ)) * K ^ α := by
    unfold azDynamics_bad; ring
  rw [e]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := mul_le_mul_of_nonneg_right hle hKa.le
    rw [← azDynamics_split hK] at this
    linarith
  · intro h
    have := mul_lt_mul_of_pos_right h hKa
    rwa [← azDynamics_split hK] at this

/-- Acemoglu, (17.53) and Figure 17.4, MS pp. 681–682: there is a bad quasi steady state
`K^QSSB ∈ (0, K̄)`, a fixed point of the bad branch of (17.51), satisfying
`K^QSSB = [q (1 − n*[K^QSSB]) Q Γ / (Q − q n*[K^QSSB])]^{1/(1−α)}`; below it both branches raise
capital (region I) and above it the bad branch lowers capital (region II). -/
theorem equation_17_53_bad {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ KB, 0 < KB ∧ KB < azDynamics_Kbar D Γ α ∧ azDynamics_bad q Q D γ Γ α KB = KB ∧
      KB = (q * (1 - azDynamics_nK q Q D γ Γ α KB) / (Q - q * azDynamics_nK q Q D γ Γ α KB) *
        (Q * Γ)) ^ (1 / (1 - α)) ∧
      (∀ K, 0 < K → K < KB → K < azDynamics_bad q Q D γ Γ α K ∧
        K < azDynamics_good Q Γ α K) ∧
      (∀ K, KB < K → azDynamics_bad q Q D γ Γ α K < K) := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨κ, hκ0, hκ⟩ := azDynamics_doubling hq hqQ hγ0 hγ1 hD hQ hΓ hα hα1
  set Kb := azDynamics_Kbar D Γ α with hKb
  have hKb0 : 0 < Kb := azDynamics_Kbar_pos hD hΓ
  have hsKb : Γ * Kb ^ α = D := azDynamics_savings_Kbar hD hΓ hα
  set a := min (κ / 2) (Kb / 2) with ha
  have ha0 : 0 < a := lt_min (by linarith) (by linarith)
  have haKb : a < Kb := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have haκ : a < κ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- on `(0, K̄]` the equilibrium `n*` is the quadratic-root formula
  set f : ℝ → ℝ := fun K => azModel_nStarFormula q Q D γ (Γ * K ^ α) with hf
  have hfn : ∀ K, 0 < K → K ≤ Kb → azDynamics_nK q Q D γ Γ α K = f K := by
    intro K hK hKle
    have hs : Γ * K ^ α ≤ D := by
      rw [← hsKb]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le hKle hα.le) hΓ.le
    unfold azDynamics_nK
    unfold azModel_nStar
    split_ifs with hlt
    · rfl
    · have heq : Γ * K ^ α = D := le_antisymm hs (not_lt.1 hlt)
      simp only [hf]
      rw [heq, azModel_nStarFormula_at_D hq hD hQ]
  set φ : ℝ → ℝ := fun K => q * (1 - f K) / (Q - q * f K) * (Q * (Γ * K ^ α)) - K with hφ
  have hfcont : ContinuousOn f (Icc a Kb) := by
    intro K hK
    have hK0 : 0 < K := ha0.trans_le hK.1
    apply ContinuousAt.continuousWithinAt
    unfold azModel_nStarFormula at hf
    rw [hf]
    have : ContinuousAt (fun K : ℝ => K ^ α) K := Real.continuousAt_rpow_const _ _ (Or.inl hK0.ne')
    fun_prop
  have hf1 : ∀ K ∈ Icc a Kb, f K ≤ 1 := by
    intro K hK
    have hK0 : 0 < K := ha0.trans_le hK.1
    rw [← hfn K hK0 hK.2]
    exact (azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK0).2
  have hφcont : ContinuousOn φ (Icc a Kb) := by
    have hpow : ContinuousOn (fun K : ℝ => K ^ α) (Icc a Kb) := fun K hK =>
      (Real.continuousAt_rpow_const _ _ (Or.inl (ha0.trans_le hK.1).ne')).continuousWithinAt
    have hnum : ContinuousOn (fun K => q * (1 - f K)) (Icc a Kb) :=
      continuousOn_const.mul (continuousOn_const.sub hfcont)
    have hden : ContinuousOn (fun K => Q - q * f K) (Icc a Kb) :=
      continuousOn_const.sub (continuousOn_const.mul hfcont)
    have hdiv := hnum.div hden (fun K hK => (azModel_denom_pos hq hqQ (hf1 K hK)).ne')
    exact (hdiv.mul (continuousOn_const.mul (continuousOn_const.mul hpow))).sub continuousOn_id
  -- signs at the endpoints
  have hna : azDynamics_nK q Q D γ Γ α a < 1 := by
    have : Γ * a ^ α < D := by
      rw [← hsKb]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha0.le haKb hα) hΓ
    unfold azDynamics_nK azModel_nStar
    rw [ite_eq_left this]
    exact (azModel_nStarFormula_root hq hqQ hγ1 hD (mul_pos hΓ (Real.rpow_pos_of_pos ha0 α))
      this).2.1
  have hφa : 0 < φ a := by
    have h2 := hκ a 1 ha0 haκ le_rfl
    have hbr : azDynamics_next q Q D γ Γ α a 1 = azDynamics_bad q Q D γ Γ α a := by
      unfold azDynamics_next
      rw [ite_eq_right (not_le.2 hna)]
    rw [hbr] at h2
    have : φ a = azDynamics_bad q Q D γ Γ α a - a := by
      simp only [hφ]
      unfold azDynamics_bad
      rw [hfn a ha0 haKb.le]
    linarith
  have hφKb : φ Kb < 0 := by
    have : f Kb = 1 := by
      rw [← hfn Kb hKb0 le_rfl]
      exact azDynamics_nK_Kbar hq hqQ hγ1 hD hΓ hα
    simp only [hφ, this, sub_self, mul_zero, zero_div, zero_mul, zero_sub]
    linarith
  obtain ⟨KB, hKBmem, hKBφ⟩ := intermediate_value_Icc' haKb.le hφcont ⟨hφKb.le, hφa.le⟩
  have hKB0 : 0 < KB := ha0.trans_le hKBmem.1
  have hKBlt : KB < Kb := by
    rcases hKBmem.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hKBφ; linarith
  have hbadKB : azDynamics_bad q Q D γ Γ α KB = KB := by
    have : φ KB = azDynamics_bad q Q D γ Γ α KB - KB := by
      simp only [hφ]
      unfold azDynamics_bad
      rw [hfn KB hKB0 hKBlt.le]
    linarith
  -- the function `r(n*[K]) Q Γ − K^{1−α}` is strictly decreasing
  set C : ℝ → ℝ := fun K => q * (1 - azDynamics_nK q Q D γ Γ α K) /
    (Q - q * azDynamics_nK q Q D γ Γ α K) * (Q * Γ) with hC
  have hCanti : ∀ K₁ K₂, 0 < K₁ → K₁ ≤ K₂ → C K₂ ≤ C K₁ := by
    intro K₁ K₂ hK₁ h12
    have hn := azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα hK₁ h12
    have hn2 := (azDynamics_nK_mem (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ
      (hK₁.trans_le h12)).2
    exact mul_le_mul_of_nonneg_right (azDynamics_badFactor_anti hq hqQ hn hn2)
      (mul_pos hQ0 hΓ).le
  have hKBeq : KB ^ (1 - α) = C KB := by
    have e : azDynamics_bad q Q D γ Γ α KB = C KB * KB ^ α := by
      simp only [hC]; unfold azDynamics_bad; ring
    rw [hbadKB] at e
    have hKa := Real.rpow_pos_of_pos hKB0 α
    have e2 : KB = KB ^ (1 - α) * KB ^ α := azDynamics_split hKB0
    have : KB ^ (1 - α) * KB ^ α = C KB * KB ^ α := by rw [← e2]; exact e
    exact mul_right_cancel₀ hKa.ne' this
  have hC0 : 0 < C KB := by rw [← hKBeq]; exact Real.rpow_pos_of_pos hKB0 _
  refine ⟨KB, hKB0, hKBlt, hbadKB, ?_, fun K hK hlt => ?_, fun K hlt => ?_⟩
  · rw [one_div]
    have := Real.rpow_rpow_inv hKB0.le (by linarith : (1 - α) ≠ 0)
    rw [hKBeq] at this
    exact this.symm
  · have h1 : K ^ (1 - α) < KB ^ (1 - α) := Real.rpow_lt_rpow hK.le hlt (by linarith)
    have h2 := hCanti K KB hK hlt.le
    have hbad : K < azDynamics_bad q Q D γ Γ α K := (azDynamics_bad_gt_iff hK).2 (by
      simp only [hC] at h2 hKBeq; linarith)
    exact ⟨hbad, hbad.trans (azDynamics_bad_lt_good hq hqQ hγ1 hD hΓ hK)⟩
  · have hK : 0 < K := hKB0.trans hlt
    have h1 : KB ^ (1 - α) < K ^ (1 - α) := Real.rpow_lt_rpow hKB0.le hlt (by linarith)
    have h2 := hCanti KB K hKB0 hlt.le
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with hgt | heq
    · have := (azDynamics_bad_gt_iff hK).1 hgt
      simp only [hC] at h2 hKBeq
      linarith
    · have e : azDynamics_bad q Q D γ Γ α K = C K * K ^ α := by
        simp only [hC]; unfold azDynamics_bad; ring
      have hKa := Real.rpow_pos_of_pos hK α
      have e2 : K = K ^ (1 - α) * K ^ α := azDynamics_split hK
      rw [← heq] at e
      have : K ^ (1 - α) * K ^ α = C K * K ^ α := by rw [← e2]; exact e
      have := mul_right_cancel₀ hKa.ne' this
      linarith

/-- Region IV of Figure 17.4 (MS p. 682) is never entered from below: if `K ≤ K^SS` then
`K(t+1) ≤ K^SS` whatever the state. -/
theorem azDynamics_regionIV_unreachable {q Q D γ Γ α K j : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) (hα1 : α < 1) (hK : 0 < K)
    (hKS : K ≤ azDynamics_KQSSG Q Γ α) :
    azDynamics_next q Q D γ Γ α K j ≤ azDynamics_KQSSG Q Γ α := by
  have hQ : 0 < Q := by linarith
  have h1 : azDynamics_good Q Γ α K ≤ azDynamics_KQSSG Q Γ α := by
    have := azDynamics_good_mono hQ hΓ hα hK.le hKS
    rwa [equation_17_53_good hQ hΓ hα1] at this
  have h2 := azDynamics_bad_lt_good (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ hK
  unfold azDynamics_next
  split_ifs <;> linarith

/-- The path returns above `κ` infinitely often: below `κ` it at least doubles each period. -/
theorem azDynamics_path_frequently_ge {q Q D γ Γ α K0 κ : ℝ} {ω : ℕ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hΓ : 0 < Γ) (hK0 : 0 < K0) (hω : ∀ t, ω t ≤ 1)
    (hκ : ∀ K j, 0 < K → K < κ → j ≤ 1 → 2 * K ≤ azDynamics_next q Q D γ Γ α K j) :
    ∃ᶠ t in atTop, κ ≤ azDynamics_path q Q D γ Γ α K0 ω t := by
  rw [Filter.frequently_atTop]
  intro T
  by_contra h
  push Not at h
  have hgrow : ∀ m, 2 ^ m * azDynamics_path q Q D γ Γ α K0 ω T ≤
      azDynamics_path q Q D γ Γ α K0 ω (T + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hpos := azDynamics_path_pos (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω (T + m)
      have hlt := h (T + m) (by omega)
      have := hκ _ (ω (T + m)) hpos hlt (hω _)
      rw [← add_assoc]
      change 2 ^ (m + 1) * _ ≤ azDynamics_next q Q D γ Γ α
        (azDynamics_path q Q D γ Γ α K0 ω (T + m)) (ω (T + m))
      rw [pow_succ]
      nlinarith
  have hpT := azDynamics_path_pos (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω T
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (κ / azDynamics_path q Q D γ Γ α K0 ω T)
    (by norm_num : (1 : ℝ) < 2)
  have h1 := hgrow m
  have h2 := h (T + m) (by omega)
  rw [div_lt_iff₀ hpT] at hm
  linarith

/-- A run of `L` good states long enough to carry `κ` into region III exists. -/
theorem azDynamics_exists_L {Q D Γ α κ : ℝ} (hQ : 0 < Q) (hD : 0 < D) (hΓ : 0 < Γ)
    (hα : 0 < α) (hα1 : α < 1) (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)))
    (hκ : 0 < κ) : ∃ L : ℕ, 0 < L ∧ D ≤ Γ * (azDynamics_good Q Γ α)^[L] κ ^ α := by
  have h := azDynamics_good_iterate_tendsto (α := α) hQ hΓ hα hα1 hκ
  have hlt := azDynamics_Kbar_lt_KQSSG hQ hD hΓ hα hα1 h1754
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.eventually (Ioi_mem_nhds hlt))
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  have hgt : azDynamics_Kbar D Γ α < (azDynamics_good Q Γ α)^[N + 1] κ := hN (N + 1) (by omega)
  exact (azDynamics_absorbed_iff hD hΓ hα
    ((azDynamics_Kbar_pos (α := α) hD hΓ).le.trans hgt.le)).2 hgt.le

theorem azDynamics_good_iterate_pos {Q Γ α κ : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hκ : 0 < κ)
    (m : ℕ) : 0 < (azDynamics_good Q Γ α)^[m] κ := by
  induction m with
  | zero => exact hκ
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact azDynamics_good_pos hQ hΓ ih

/-- From `K(t) ≥ κ`, `L` states `j ≤ γ` in a row give `K(t + i) ≥ g^i(κ)`; with `L` from
`azDynamics_exists_L` this reaches region III. -/
theorem azDynamics_block_absorbs {q Q D γ Γ α K0 κ : ℝ} {ω : ℕ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) (hK0 : 0 < K0) (hκ : 0 < κ)
    (hω : ∀ t, ω t ≤ 1) {t L : ℕ} (ht : κ ≤ azDynamics_path q Q D γ Γ α K0 ω t)
    (hrun : ∀ i < L, ω (t + i) ≤ γ) (hL : D ≤ Γ * (azDynamics_good Q Γ α)^[L] κ ^ α) :
    D ≤ Γ * azDynamics_path q Q D γ Γ α K0 ω (t + L) ^ α := by
  have hQ : 0 < Q := by linarith
  have hiter : ∀ i ≤ L,
      (azDynamics_good Q Γ α)^[i] κ ≤ azDynamics_path q Q D γ Γ α K0 ω (t + i) := by
    intro i
    induction i with
    | zero => intro _; simpa using ht
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos := azDynamics_path_pos (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω (t + i)
      obtain ⟨hnγ, _⟩ := azDynamics_nK_mem (α := α) (D := D) (γ := γ) hq hqQ hγ1 hD hΓ hpos
      have hgood : azDynamics_path q Q D γ Γ α K0 ω (t + (i + 1)) =
          azDynamics_good Q Γ α (azDynamics_path q Q D γ Γ α K0 ω (t + i)) := by
        rw [← add_assoc]
        change azDynamics_next q Q D γ Γ α _ _ = _
        unfold azDynamics_next
        rw [ite_eq_left (le_trans (hrun i (by omega)) hnγ.le)]
      rw [hgood, Function.iterate_succ_apply']
      exact azDynamics_good_mono hQ hΓ hα (azDynamics_good_iterate_pos hQ hΓ hκ i).le hprev
  have h1 := hiter L le_rfl
  have h2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (azDynamics_good_iterate_pos hQ hΓ hκ L).le h1 hα.le) hΓ.le
  linarith

/-- Pigeonhole along residues: an event occurring infinitely often occurs infinitely often
along some residue class modulo `L > 0`. -/
theorem azDynamics_frequently_residue {p : ℕ → Prop} {L : ℕ} (hL : 0 < L)
    (h : ∃ᶠ t in atTop, p t) : ∃ r < L, ∃ᶠ k in atTop, p (k * L + r) := by
  by_contra hne
  push Not at hne
  have hfin : ∀ᶠ k in atTop, ∀ r ∈ {r : ℕ | r < L}, ¬ p (k * L + r) :=
    (Filter.eventually_all_finite (Set.finite_lt_nat L)).2 fun r hr =>
      hne r hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfin
  apply h
  rw [Filter.eventually_atTop]
  refine ⟨N * L, fun t ht => ?_⟩
  have hk : N ≤ t / L := (Nat.le_div_iff_mul_le hL).2 ht
  have := hN (t / L) hk (t % L) (Nat.mod_lt t hL)
  rwa [Nat.div_add_mod' t L] at this

/-! ## The probabilistic argument -/

/-- The σ-algebra generated by the states of nature before date `t`. -/
noncomputable abbrev azDynamics_past {Ω : Type*} (W : ℕ → Ω → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ Iio t, MeasurableSpace.comap (W i) inferInstance

theorem azDynamics_past_mono {Ω : Type*} (W : ℕ → Ω → ℝ) : Monotone (azDynamics_past W) :=
  fun _ _ hab => biSup_mono fun _ hi => lt_of_lt_of_le hi hab

theorem azDynamics_past_le {Ω : Type*} [m0 : MeasurableSpace Ω] {W : ℕ → Ω → ℝ}
    (hWm : ∀ t, Measurable (W t)) (t : ℕ) : azDynamics_past W t ≤ m0 :=
  iSup₂_le fun i _ => (hWm i).comap_le

theorem azDynamics_W_measurable_past {Ω : Type*} (W : ℕ → Ω → ℝ) {i t : ℕ} (hit : i < t) :
    Measurable[azDynamics_past W t] (W i) :=
  measurable_iff_comap_le.2
    (le_iSup₂ (f := fun j (_ : j ∈ Iio t) => MeasurableSpace.comap (W j) inferInstance) i hit)

theorem azDynamics_measurable_nK (q Q D γ Γ α : ℝ) :
    Measurable (fun K => azDynamics_nK q Q D γ Γ α K) := by
  unfold azDynamics_nK azModel_nStar azModel_nStarFormula
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
    measurable_const

theorem azDynamics_measurable_next (q Q D γ Γ α : ℝ) :
    Measurable (fun p : ℝ × ℝ => azDynamics_next q Q D γ Γ α p.1 p.2) := by
  have hn := azDynamics_measurable_nK q Q D γ Γ α
  unfold azDynamics_next azDynamics_good azDynamics_bad
  exact Measurable.ite (measurableSet_le measurable_snd (hn.comp measurable_fst)) (by fun_prop)
    (by fun_prop)

/-- `K(t)` depends only on the states before `t`. -/
theorem azDynamics_path_measurable {Ω : Type*} (q Q D γ Γ α K0 : ℝ) (W : ℕ → Ω → ℝ) (t : ℕ) :
    Measurable[azDynamics_past W t]
      (fun x => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 : Measurable[azDynamics_past W (t + 1)]
        (fun x => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t) :=
      ih.mono (azDynamics_past_mono W (Nat.le_succ t)) le_rfl
    have h2 := azDynamics_W_measurable_past W (Nat.lt_succ_self t)
    exact (azDynamics_measurable_next q Q D γ Γ α).comp (h1.prodMk h2)

/-- Acemoglu, Proposition 17.10, MS p. 683: suppose (17.54) holds (and `Q ≥ (2 − γ) q`,
`γ > 0`). Let the states of nature `W t` be independent, valued in `[0, 1]`, with
`P (W t ≤ γ) = γ` (e.g. i.i.d. uniform). Then from any `K(0) > 0` the capital stock of (17.51)
converges to `K^SS = (Q Γ)^{1/(1−α)}` with probability one. -/
theorem proposition_17_10 {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q Q D γ Γ α K0 : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) (hK0 : 0 < K0)
    (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W P)
    (hW01 : ∀ t x, W t x ∈ Icc (0 : ℝ) 1) (hWγ : ∀ t, P (W t ⁻¹' Iic γ) = ENNReal.ofReal γ) :
    ∀ᵐ x ∂P, Tendsto (fun t => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t) atTop
      (𝓝 (azDynamics_KQSSG Q Γ α)) := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨κ, hκ0, hκ⟩ := azDynamics_doubling hq hqQ hγ0.le hγ1 hD hQ hΓ hα hα1
  obtain ⟨L, hL0, hL⟩ := azDynamics_exists_L hQ0 hD hΓ hα hα1 h1754 hκ0
  set ℱ := azDynamics_past W with hℱ
  set path := fun t x => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t with hpath
  set B : ℕ → Set Ω := fun t => ⋂ i ∈ Finset.Ico t (t + L), W i ⁻¹' Iic γ with hB
  set C : ℕ → Set Ω := fun t => {x | κ ≤ path t x} with hC
  have hCmeas : ∀ t, MeasurableSet[ℱ t] (C t) := fun t =>
    measurableSet_le measurable_const (azDynamics_path_measurable q Q D γ Γ α K0 W t)
  have hBmeas : ∀ t, MeasurableSet[ℱ (t + L)] (B t) := fun t =>
    Finset.measurableSet_biInter _ fun i hi =>
      azDynamics_W_measurable_past W (Finset.mem_Ico.1 hi).2 measurableSet_Iic
  have hBm0 : ∀ t, MeasurableSet (B t) := fun t => azDynamics_past_le hWm _ _ (hBmeas t)
  have hPB : ∀ t, P.real (B t) = γ ^ L := by
    intro t
    have h := hind.measure_inter_preimage_eq_mul (Finset.Ico t (t + L)) (sets := fun _ => Iic γ)
      (fun _ _ => measurableSet_Iic)
    simp only [hWγ, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left] at h
    rw [Measure.real, hB]
    simp only
    rw [h, ENNReal.toReal_pow, ENNReal.toReal_ofReal hγ0.le]
  set mB : ℕ → MeasurableSpace Ω := fun t =>
    ⨆ i ∈ (↑(Finset.Ico t (t + L)) : Set ℕ), MeasurableSpace.comap (W i) inferInstance with hmB
  have hBmB : ∀ t, MeasurableSet[mB t] (B t) := fun t =>
    Finset.measurableSet_biInter _ fun i hi =>
      (measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ (↑(Finset.Ico t (t + L)) :
        Set ℕ)) => MeasurableSpace.comap (W j) inferInstance) i hi)) measurableSet_Iic
  have hmB0 : ∀ t, mB t ≤ m0 := fun t => iSup₂_le fun i _ => (hWm i).comap_le
  have hindep : ∀ t, Indep (mB t) (ℱ t) P := by
    intro t
    refine indep_iSup_of_disjoint (fun i => (hWm i).comap_le)
      ((iIndepFun_iff_iIndep _ _ _).1 hind) ?_
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    simp only [Finset.coe_Ico, mem_Ico, mem_Iio] at hi hi'
    omega
  have hcond : ∀ t, P[(C t ∩ B t).indicator (1 : Ω → ℝ) | ℱ t] =ᵐ[P]
      (C t).indicator (fun _ => γ ^ L) := by
    intro t
    rw [← Set.indicator_indicator (C t) (B t) (1 : Ω → ℝ)]
    have hBint : Integrable ((B t).indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hBm0 t)
    have h1 := condExp_indicator (m := ℱ t) hBint (hCmeas t)
    have hsm : StronglyMeasurable[mB t] ((B t).indicator (1 : Ω → ℝ)) :=
      stronglyMeasurable_one.indicator (hBmB t)
    have h2 := condExp_indep_eq (hmB0 t) (azDynamics_past_le hWm t) hsm (hindep t)
    rw [integral_indicator_one (hBm0 t), hPB] at h2
    exact h1.trans h2.indicator
  -- Lévy's Borel–Cantelli lemma along each residue class modulo `L`
  set G : ℕ → Filtration ℕ m0 := fun r =>
    ⟨fun k => ℱ (k * L + r), fun a b hab => azDynamics_past_mono W
      (Nat.add_le_add_right (Nat.mul_le_mul_right L hab) r), fun k => azDynamics_past_le hWm _⟩
    with hG
  set S : ℕ → ℕ → Set Ω := fun r k =>
    if k = 0 then ∅ else C ((k - 1) * L + r) ∩ B ((k - 1) * L + r) with hS
  have hSmeas : ∀ r k, MeasurableSet[G r k] (S r k) := by
    intro r k
    rcases k with _ | k
    · simp [hS]
    · simp only [hS, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have e : (k + 1) * L + r = k * L + r + L := by ring
      change MeasurableSet[ℱ ((k + 1) * L + r)] _
      rw [e]
      exact (azDynamics_past_mono W (show k * L + r ≤ k * L + r + L by omega) _
        (hCmeas _)).inter (hBmeas _)
  have hScond : ∀ r k, P[(S r (k + 1)).indicator (1 : Ω → ℝ) | G r k] =ᵐ[P]
      (C (k * L + r)).indicator (fun _ => γ ^ L) := by
    intro r k
    simp only [hS, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact hcond (k * L + r)
  have hae : ∀ᵐ x ∂P, ∀ r : ℕ, (x ∈ limsup (S r) atTop ↔ Tendsto (fun n => ∑ k ∈ Finset.range n,
      (P[(S r (k + 1)).indicator (1 : Ω → ℝ) | G r k]) x) atTop atTop) ∧
      ∀ k, (P[(S r (k + 1)).indicator (1 : Ω → ℝ) | G r k]) x =
        (C (k * L + r)).indicator (fun _ => γ ^ L) x := by
    rw [ae_all_iff]
    intro r
    filter_upwards [ae_mem_limsup_atTop_iff P (ℱ := G r) (hSmeas r),
      ae_all_iff.2 (hScond r)] with x h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hae] with x hx
  have hω1 : ∀ t, (fun s => W s x) t ≤ 1 := fun t => (hW01 t x).2
  by_cases habs : ∃ t, D ≤ Γ * azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t ^ α
  · obtain ⟨t, ht⟩ := habs
    exact azDynamics_path_tendsto_of_absorbed hq hqQ hγ1 hD hΓ hα hα1 h1754 hK0 hω1 ht
  · exfalso
    have hfreq := azDynamics_path_frequently_ge (D := D) (γ := γ) (α := α) hq hqQ hΓ hK0 hω1 hκ
    obtain ⟨r, _, hfr⟩ := azDynamics_frequently_residue hL0 hfreq
    obtain ⟨hlev, hce⟩ := hx r
    have hsum : Tendsto (fun n => ∑ k ∈ Finset.range n,
        (P[(S r (k + 1)).indicator (1 : Ω → ℝ) | G r k]) x) atTop atTop := by
      simp_rw [hce]
      have hmem : x ∈ limsup (fun k => C (k * L + r)) atTop := mem_limsup_iff_frequently_mem.2 hfr
      rw [Set.limsup_eq_tendsto_sum_indicator_atTop (pow_pos hγ0 L) _] at hmem
      exact hmem
    obtain ⟨k, hk⟩ := (mem_limsup_iff_frequently_mem.1 (hlev.2 hsum)).exists
    rcases k with _ | k
    · simp [hS] at hk
    · simp only [hS, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hk
      obtain ⟨hkC, hkB⟩ := hk
      have hrun : ∀ i < L, (fun s => W s x) (k * L + r + i) ≤ γ := by
        intro i hi
        have := Set.mem_iInter₂.1 hkB (k * L + r + i) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        exact this
      exact habs ⟨_, azDynamics_block_absorbs hq hqQ hγ1 hD hΓ hα hK0 hκ0 hω1 hkC hrun hL⟩


/-- Acemoglu, Exercise 17.27(1), MS p. 694: proof of Proposition 17.10 (as
`proposition_17_10`). -/
theorem exercise_17_27_1 {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q Q D γ Γ α K0 : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) (hK0 : 0 < K0)
    (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W P)
    (hW01 : ∀ t x, W t x ∈ Icc (0 : ℝ) 1) (hWγ : ∀ t, P (W t ⁻¹' Iic γ) = ENNReal.ofReal γ) :
    ∀ᵐ x ∂P, Tendsto (fun t => azDynamics_path q Q D γ Γ α K0 (fun s => W s x) t) atTop
      (𝓝 (azDynamics_KQSSG Q Γ α)) :=
  proposition_17_10 hq hqQ hγ0 hγ1 hD hQ hΓ hα hα1 h1754 hK0 W hWm hind hW01 hWγ

/-- Clamping to `[0, 1]` (the identity on `[0, 1]`). -/
noncomputable def azDynamics_clamp (y : ℝ) : ℝ := max 0 (min 1 y)

/-- Non-vacuity of the hypotheses of Proposition 17.10 on the states: under the product of
uniform distributions on `[0, 1]` (`Measure.infinitePi`), the (clamped) coordinates are
independent, valued in `[0, 1]`, and `P (j(t) ≤ a) = a` for every `a ≤ 1`. -/
theorem azDynamics_uniform_instance :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      iIndepFun (fun t (x : ℕ → ℝ) => azDynamics_clamp (x t)) P ∧
      (∀ t, Measurable (fun x : ℕ → ℝ => azDynamics_clamp (x t))) ∧
      (∀ t (x : ℕ → ℝ), azDynamics_clamp (x t) ∈ Icc (0 : ℝ) 1) ∧
      ∀ t (γ : ℝ), γ ≤ 1 →
        P ((fun x : ℕ → ℝ => azDynamics_clamp (x t)) ⁻¹' Iic γ) = ENNReal.ofReal γ := by
  have hU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩
  have hUi : ∀ _ : ℕ, IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := fun _ => hU
  have hcm : Measurable azDynamics_clamp := by unfold azDynamics_clamp; fun_prop
  refine ⟨Measure.infinitePi (fun _ : ℕ => volume.restrict (Icc (0 : ℝ) 1)), inferInstance,
    iIndepFun_infinitePi (X := fun _ y => azDynamics_clamp y) (fun _ => hcm),
    fun t => hcm.comp (measurable_pi_apply t),
    fun t x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun t γ hγ1 => ?_⟩
  have hset : MeasurableSet (azDynamics_clamp ⁻¹' Iic γ) := hcm measurableSet_Iic
  rw [show (fun x : ℕ → ℝ => azDynamics_clamp (x t)) ⁻¹' Iic γ =
      (fun x : ℕ → ℝ => x t) ⁻¹' (azDynamics_clamp ⁻¹' Iic γ) from rfl,
    ← Measure.map_apply (measurable_pi_apply t) hset, Measure.infinitePi_map_eval,
    Measure.restrict_apply hset]
  have e : azDynamics_clamp ⁻¹' Iic γ ∩ Icc 0 1 = Icc 0 γ := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, azDynamics_clamp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [min_eq_right h3, max_eq_right h2] at h1
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      have h3 : y ≤ 1 := h1.trans hγ1
      rw [min_eq_right h3, max_eq_right h2]
      exact ⟨h1, h2, h3⟩
  rw [e, Real.volume_Icc, sub_zero]

/-- A parameter instance for Proposition 17.10: `q = 1`, `Q = 3`, `γ = 1/2`, `D = 1/10`,
`α = 1/2`, `Γ = 1/4` (`β = 1`) satisfy `Q ≥ (2 − γ) q` and (17.54). -/
theorem azDynamics_params_instance :
    (2 - (1 / 2 : ℝ)) * 1 ≤ 3 ∧
      (1 / 10 : ℝ) < (1 / 4 : ℝ) ^ (1 / (1 - (1 / 2 : ℝ))) * (3 : ℝ) ^ ((1 / 2 : ℝ) / (1 - 1 / 2)) ∧
      azDynamics_Gamma (1 / 2) 1 = 1 / 4 := by
  refine ⟨by norm_num, ?_, by unfold azDynamics_Gamma; norm_num⟩
  rw [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num,
    Real.rpow_two, Real.rpow_one]
  norm_num

/-- Proposition 17.10 on the concrete probability space of i.i.d. uniform states: for the
parameters of `azDynamics_params_instance` and any `K(0) > 0`, `K(t) → K^SS` almost surely. -/
theorem proposition_17_10_uniform_instance {K0 : ℝ} (hK0 : 0 < K0) :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      ∀ᵐ x ∂P, Tendsto (fun t => azDynamics_path 1 3 (1 / 10) (1 / 2) (1 / 4) (1 / 2) K0
        (fun s => azDynamics_clamp (x s)) t) atTop (𝓝 (azDynamics_KQSSG 3 (1 / 4) (1 / 2))) := by
  obtain ⟨P, hP, hind, hm, h01, hγ⟩ := azDynamics_uniform_instance
  obtain ⟨hQ, h1754, _⟩ := azDynamics_params_instance
  exact ⟨P, hP, proposition_17_10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hQ (by norm_num) (by norm_num) (by norm_num) h1754 hK0 _ hm hind h01
    (fun t => hγ t (1 / 2) (by norm_num))⟩

end AZConvergence

end Acemoglu.StochasticGrowth
