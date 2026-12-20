/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluStochasticGrowth.AZStatic

/-! # Acemoglu Ch. 17.6.3: equilibrium dynamics of the Acemoglu–Zilibotti model

Deterministic parts of the equilibrium dynamics (Acemoglu, *Introduction to Modern Economic
Growth*, MS pp. 679–684). Savings are `s = Γ K^α`, `Γ = (1 − α) β / (1 + β)`.

* `azDynamics_good`, `azDynamics_bad`, `azDynamics_next`: the two branches of the Markov process
  (17.51); `equation_17_51` identifies them with `q X* + Q I*` and `q X*`, and
  `azDynamics_bad_lt_good` shows the bad branch lies below the good one.
* `azDynamics_sigmaE`, `equation_17_52_closed`, `equation_17_52_hasDerivAt`, `proposition_17_9`,
  `proposition_17_9_K`: expected TFP (17.52) is strictly increasing in `n`, hence nondecreasing
  in `K` (strictly below full diversification).
* `azDynamics_KQSSG`, `equation_17_53_good`: the good quasi steady state (17.53);
  `equation_17_54`, `equation_17_54_sufficient`: `n*[K^QSSG] = 1` iff
  `D ≤ Γ^{1/(1−α)} Q^{α/(1−α)}`, so (17.54) is sufficient; `azDynamics_Kbar`,
  `azDynamics_Kbar_lt_KQSSG`: the full-diversification threshold `K̄ < K^SS`.
* `azDynamics_good_gt`, `azDynamics_good_lt`, `azDynamics_good_iterate`,
  `azDynamics_good_iterate_tendsto`: without risk the economy converges to `K^SS`.
* `equation_17_55`: the log growth decomposition (17.55).
* `azDynamics_V`, `proposition_17_11_variance`, `proposition_17_11_hasDerivAt`,
  `proposition_17_11_mono`, `proposition_17_11_i`, `proposition_17_11_ii`: the conditional
  variance of TFP and its hump at `n = Q / (2Q − q)` (Proposition 17.11).
-/

namespace Acemoglu.StochasticGrowth

open Real Set Filter Topology

section AZDynamics

/-- `Γ ≡ (1 − α) β (1 + β)⁻¹` (MS p. 679): the equilibrium saving rate out of `K^α`. -/
noncomputable def azDynamics_Gamma (α β : ℝ) : ℝ := (1 - α) * β / (1 + β)

theorem azDynamics_Gamma_pos {α β : ℝ} (hα1 : α < 1) (hβ : 0 < β) : 0 < azDynamics_Gamma α β := by
  unfold azDynamics_Gamma
  have : 0 < 1 - α := by linarith
  positivity

/-- `n*[K] = n*(Γ K^α)`, the equilibrium measure of open sectors at capital `K` (17.50). -/
noncomputable def azDynamics_nK (q Q D γ Γ α K : ℝ) : ℝ := azModel_nStar q Q D γ (Γ * K ^ α)

/-- The good branch of (17.51): `K(t+1) = Q Γ K(t)^α`. -/
noncomputable def azDynamics_good (Q Γ α K : ℝ) : ℝ := Q * (Γ * K ^ α)

/-- The bad branch of (17.51): `K(t+1) = q (1 − n*) Q Γ K(t)^α / (Q − q n*)`. -/
noncomputable def azDynamics_bad (q Q D γ Γ α K : ℝ) : ℝ :=
  q * (1 - azDynamics_nK q Q D γ Γ α K) / (Q - q * azDynamics_nK q Q D γ Γ α K) *
    (Q * (Γ * K ^ α))

/-- Acemoglu, (17.51), MS p. 680: next period's capital when state `j ∈ [0, 1]` is realised:
good if `j ≤ n*[K]` (an open sector pays off), bad otherwise. -/
noncomputable def azDynamics_next (q Q D γ Γ α K j : ℝ) : ℝ :=
  if j ≤ azDynamics_nK q Q D γ Γ α K then azDynamics_good Q Γ α K
  else azDynamics_bad q Q D γ Γ α K

theorem azDynamics_nK_mem {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hΓ : 0 < Γ) (hK : 0 < K) :
    γ < azDynamics_nK q Q D γ Γ α K ∧ azDynamics_nK q Q D γ Γ α K ≤ 1 :=
  azModel_nStar_ge hq hqQ hγ1 hD (mul_pos hΓ (Real.rpow_pos_of_pos hK α))

/-- Acemoglu, (17.51), MS p. 680: the good branch is `q X* + Q I*` and the bad branch is `q X*`,
for the equilibrium portfolio (17.48)–(17.49) at savings `Γ K^α` and `n = n*[K]`. -/
theorem equation_17_51 {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hΓ : 0 < Γ) (hK : 0 < K) :
    azDynamics_good Q Γ α K =
        q * azModel_Xstar q Q (azDynamics_nK q Q D γ Γ α K) (Γ * K ^ α) +
          Q * azModel_Istar q Q (azDynamics_nK q Q D γ Γ α K) (Γ * K ^ α) ∧
      azDynamics_bad q Q D γ Γ α K =
        q * azModel_Xstar q Q (azDynamics_nK q Q D γ Γ α K) (Γ * K ^ α) := by
  obtain ⟨_, hn1⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK
  refine ⟨?_, ?_⟩
  · rw [azModel_portfolio_goodCapital hq hqQ hn1]
    rfl
  · unfold azDynamics_bad azModel_Xstar
    ring

/-- Acemoglu, MS p. 680: the first line of (17.51) is always below the second. -/
theorem azDynamics_bad_lt_good {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hΓ : 0 < Γ) (hK : 0 < K) :
    azDynamics_bad q Q D γ Γ α K < azDynamics_good Q Γ α K := by
  obtain ⟨_, hn1⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK
  have hd := azModel_denom_pos hq hqQ hn1
  have hQ : 0 < Q := by linarith
  have hgpos : 0 < Q * (Γ * K ^ α) := by positivity
  unfold azDynamics_bad azDynamics_good
  have : q * (1 - azDynamics_nK q Q D γ Γ α K) / (Q - q * azDynamics_nK q Q D γ Γ α K) < 1 := by
    rw [div_lt_one hd]
    linarith
  nlinarith

theorem azDynamics_good_pos {Q Γ α K : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hK : 0 < K) :
    0 < azDynamics_good Q Γ α K := by
  unfold azDynamics_good
  have := Real.rpow_pos_of_pos hK α
  positivity

theorem azDynamics_bad_pos {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q) (hΓ : 0 < Γ)
    (hK : 0 < K) (hn : azDynamics_nK q Q D γ Γ α K < 1) : 0 < azDynamics_bad q Q D γ Γ α K := by
  have hd := azModel_denom_pos hq hqQ hn.le
  have hQ : 0 < Q := by linarith
  have h1 : 0 < 1 - azDynamics_nK q Q D γ Γ α K := by linarith
  unfold azDynamics_bad
  have := Real.rpow_pos_of_pos hK α
  have : 0 < q * (1 - azDynamics_nK q Q D γ Γ α K) := mul_pos hq h1
  positivity

/-- `n*[K]` is nondecreasing in `K` (MS p. 679). -/
theorem azDynamics_nK_mono {q Q D γ Γ α K₁ K₂ : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α) (hK₁ : 0 < K₁)
    (h12 : K₁ ≤ K₂) : azDynamics_nK q Q D γ Γ α K₁ ≤ azDynamics_nK q Q D γ Γ α K₂ := by
  unfold azDynamics_nK
  apply azModel_nStar_mono hq hqQ hγ1 hD hQ (mul_pos hΓ (Real.rpow_pos_of_pos hK₁ α))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK₁.le h12 hα.le) hΓ.le

/-- `n*[K]` is strictly increasing in `K` while savings are below `D`. -/
theorem azDynamics_nK_strictMono {q Q D γ Γ α K₁ K₂ : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α) (hK₁ : 0 < K₁)
    (h12 : K₁ < K₂) (hs : Γ * K₁ ^ α < D) :
    azDynamics_nK q Q D γ Γ α K₁ < azDynamics_nK q Q D γ Γ α K₂ := by
  unfold azDynamics_nK
  apply azModel_nStar_strictMono hq hqQ hγ1 hD hQ (mul_pos hΓ (Real.rpow_pos_of_pos hK₁ α)) _ hs
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hK₁.le h12 hα) hΓ

/-! ## Expected TFP (17.52) and Proposition 17.9 -/

/-- Acemoglu, (17.52), MS p. 681: expected TFP when the measure of open sectors is `n`,
`σ^e(n) = (1 − n) q (1 − n) Q / (Q − q n) + n Q`. -/
noncomputable def azDynamics_sigmaE (q Q n : ℝ) : ℝ :=
  (1 - n) * (q * (1 - n) / (Q - q * n) * Q) + n * Q

/-- A closed form of (17.52): `σ^e(n) = Q (Q − q)² / (q (Q − q n)) + Q (2 q − Q) / q`. -/
theorem equation_17_52_closed {q Q n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    azDynamics_sigmaE q Q n = Q * (Q - q) ^ 2 / (q * (Q - q * n)) + Q * (2 * q - Q) / q := by
  have hd := (azModel_denom_pos hq hqQ hn1).ne'
  have hq' := hq.ne'
  have hd2 : Q - n * q ≠ 0 := by rwa [mul_comm]
  unfold azDynamics_sigmaE
  field_simp
  ring

/-- Acemoglu, MS p. 681 ("straightforward differentiation"): `σ^e'(n) = Q (Q − q)² / (Q − q n)²`,
which is positive. -/
theorem equation_17_52_hasDerivAt {q Q n : ℝ} (hd : Q - q * n ≠ 0) :
    HasDerivAt (azDynamics_sigmaE q Q) (Q * (Q - q) ^ 2 / (Q - q * n) ^ 2) n := by
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) * (q * (1 - x) * Q)) ((-1) * (q * (1 - n) * Q) +
      (1 - n) * (q * (-1) * Q)) n := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) n := by
      simpa using (hasDerivAt_id n).const_sub 1
    have hb : HasDerivAt (fun x : ℝ => q * (1 - x) * Q) (q * (-1) * Q) n :=
      (ha.const_mul q).mul_const Q
    exact ha.mul hb
  have h2 : HasDerivAt (fun x : ℝ => Q - q * x) (-q) n := by
    simpa using ((hasDerivAt_id n).const_mul q).const_sub Q
  have h3 := h1.div h2 hd
  have h4 : HasDerivAt (fun x : ℝ => x * Q) Q n := by simpa using (hasDerivAt_id n).mul_const Q
  have h5 := h3.add h4
  have e : (fun x => (1 - x) * (q * (1 - x) * Q) / (Q - q * x) + x * Q) =
      azDynamics_sigmaE q Q := by
    funext x
    unfold azDynamics_sigmaE
    ring
  have e2 : (((-1) * (q * (1 - n) * Q) + (1 - n) * (q * (-1) * Q)) * (Q - q * n) -
      (1 - n) * (q * (1 - n) * Q) * (-q)) / (Q - q * n) ^ 2 + Q =
      Q * (Q - q) ^ 2 / (Q - q * n) ^ 2 := by
    field_simp
    ring
  rw [← e2, ← e]
  exact h5

/-- Acemoglu, Proposition 17.9, MS p. 681: expected TFP `σ^e(n)` is strictly increasing in the
measure of open sectors `n ∈ [0, 1]`. -/
theorem proposition_17_9 {q Q : ℝ} (hq : 0 < q) (hqQ : q < Q) :
    StrictMonoOn (azDynamics_sigmaE q Q) (Icc 0 1) := by
  intro a ha b hb hab
  rw [equation_17_52_closed hq hqQ ha.2, equation_17_52_closed hq hqQ hb.2]
  have hda := azModel_denom_pos hq hqQ ha.2
  have hdb := azModel_denom_pos hq hqQ hb.2
  have hQq : 0 < Q * (Q - q) ^ 2 := by
    have : 0 < Q - q := by linarith
    have : 0 < Q := by linarith
    positivity
  have : q * (Q - q * b) < q * (Q - q * a) :=
    mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left hab hq]) hq
  have := div_lt_div_of_pos_left hQq (mul_pos hq hdb) this
  linarith

/-- Acemoglu, Proposition 17.9, MS p. 681: expected TFP `σ^e(n*[K])` is nondecreasing in `K`,
and strictly increasing while `Γ K^α < D`. -/
theorem proposition_17_9_K {q Q D γ Γ α K₁ K₂ : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hK₁ : 0 < K₁) (h12 : K₁ ≤ K₂) :
    azDynamics_sigmaE q Q (azDynamics_nK q Q D γ Γ α K₁) ≤
        azDynamics_sigmaE q Q (azDynamics_nK q Q D γ Γ α K₂) ∧
      (K₁ < K₂ → Γ * K₁ ^ α < D → azDynamics_sigmaE q Q (azDynamics_nK q Q D γ Γ α K₁) <
        azDynamics_sigmaE q Q (azDynamics_nK q Q D γ Γ α K₂)) := by
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ h12
  obtain ⟨h1a, h1b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK₁
  obtain ⟨h2a, h2b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK₂
  have hmem1 : azDynamics_nK q Q D γ Γ α K₁ ∈ Icc (0 : ℝ) 1 := ⟨hγ0.trans h1a.le, h1b⟩
  have hmem2 : azDynamics_nK q Q D γ Γ α K₂ ∈ Icc (0 : ℝ) 1 := ⟨hγ0.trans h2a.le, h2b⟩
  refine ⟨(proposition_17_9 hq hqQ).monotoneOn hmem1 hmem2
    (azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα hK₁ h12), fun hlt hs => ?_⟩
  exact proposition_17_9 hq hqQ hmem1 hmem2
    (azDynamics_nK_strictMono hq hqQ hγ1 hD hQ hΓ hα hK₁ hlt hs)

/-! ## Full diversification and the quasi steady states (17.53)–(17.54) -/

/-- Acemoglu, (17.53), MS p. 681: the good quasi steady state `K^QSSG = (Q Γ)^{1/(1−α)}`. -/
noncomputable def azDynamics_KQSSG (Q Γ α : ℝ) : ℝ := (Q * Γ) ^ (1 / (1 - α))

theorem azDynamics_KQSSG_pos {Q Γ α : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) :
    0 < azDynamics_KQSSG Q Γ α := Real.rpow_pos_of_pos (mul_pos hQ hΓ) _

theorem azDynamics_KQSSG_rpow {Q Γ α : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1) :
    azDynamics_KQSSG Q Γ α ^ (1 - α) = Q * Γ := by
  unfold azDynamics_KQSSG
  rw [one_div]
  exact Real.rpow_inv_rpow (mul_pos hQ hΓ).le (by linarith)

/-- `K = K^{1−α} K^α` for `K > 0`. -/
theorem azDynamics_split {K α : ℝ} (hK : 0 < K) : K = K ^ (1 - α) * K ^ α := by
  rw [← Real.rpow_add hK, sub_add_cancel, Real.rpow_one]

/-- Acemoglu, (17.53), MS p. 681: `K^QSSG` is a fixed point of the good branch of (17.51). -/
theorem equation_17_53_good {Q Γ α : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1) :
    azDynamics_good Q Γ α (azDynamics_KQSSG Q Γ α) = azDynamics_KQSSG Q Γ α := by
  have hK := azDynamics_KQSSG_pos (α := α) hQ hΓ
  unfold azDynamics_good
  conv_rhs => rw [azDynamics_split (α := α) hK, azDynamics_KQSSG_rpow hQ hΓ hα1]
  ring

/-- Savings at the good quasi steady state: `Γ (K^QSSG)^α = Γ^{1/(1−α)} Q^{α/(1−α)}`. -/
theorem azDynamics_savings_KQSSG {Q Γ α : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1) :
    Γ * azDynamics_KQSSG Q Γ α ^ α = Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)) := by
  have h1α : (1 - α) ≠ 0 := by linarith
  unfold azDynamics_KQSSG
  rw [← Real.rpow_mul (mul_pos hQ hΓ).le, Real.mul_rpow hQ.le hΓ.le,
    show 1 / (1 - α) * α = α / (1 - α) by ring,
    show (1 : ℝ) / (1 - α) = 1 + α / (1 - α) by field_simp; ring, Real.rpow_add hΓ, Real.rpow_one]
  ring

/-- Acemoglu, (17.54), MS p. 682: the good quasi steady state opens all sectors,
`n*[K^QSSG] = 1`, exactly when `D ≤ Γ^{1/(1−α)} Q^{α/(1−α)}`. -/
theorem equation_17_54 {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1) (hD : 0 < D)
    (hΓ : 0 < Γ) (hα1 : α < 1) :
    azDynamics_nK q Q D γ Γ α (azDynamics_KQSSG Q Γ α) = 1 ↔
      D ≤ Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α)) := by
  have hQ : 0 < Q := by linarith
  unfold azDynamics_nK
  rw [azModel_nStar_eq_one_iff hq hqQ hγ1 hD
    (mul_pos hΓ (Real.rpow_pos_of_pos (azDynamics_KQSSG_pos hQ hΓ) α)),
    azDynamics_savings_KQSSG hQ hΓ hα1]

/-- Acemoglu, MS p. 682: condition (17.54), `D < Γ^{1/(1−α)} Q^{α/(1−α)}`, is sufficient for
`n*[K^QSSG] = 1`, so that `K^SS = K^QSSG` is a proper steady state. -/
theorem equation_17_54_sufficient {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hΓ : 0 < Γ) (hα1 : α < 1)
    (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) :
    azDynamics_nK q Q D γ Γ α (azDynamics_KQSSG Q Γ α) = 1 :=
  (equation_17_54 hq hqQ hγ1 hD hΓ hα1).2 h1754.le

/-- The level `K̄` with `n*[K̄] = 1` (MS p. 682): `Γ K̄^α = D`, `K̄ = (D / Γ)^{1/α}`. -/
noncomputable def azDynamics_Kbar (D Γ α : ℝ) : ℝ := (D / Γ) ^ (1 / α)

theorem azDynamics_Kbar_pos {D Γ α : ℝ} (hD : 0 < D) (hΓ : 0 < Γ) : 0 < azDynamics_Kbar D Γ α :=
  Real.rpow_pos_of_pos (div_pos hD hΓ) _

theorem azDynamics_savings_Kbar {D Γ α : ℝ} (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) :
    Γ * azDynamics_Kbar D Γ α ^ α = D := by
  unfold azDynamics_Kbar
  rw [one_div, Real.rpow_inv_rpow (div_pos hD hΓ).le hα.ne']
  field_simp

/-- At `K̄` all sectors open: `n*[K̄] = 1`. -/
theorem azDynamics_nK_Kbar {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hΓ : 0 < Γ) (hα : 0 < α) :
    azDynamics_nK q Q D γ Γ α (azDynamics_Kbar D Γ α) = 1 := by
  unfold azDynamics_nK
  rw [azDynamics_savings_Kbar hD hΓ hα, azModel_nStar_eq_one_iff hq hqQ hγ1 hD hD]

/-- Under (17.54), `K̄ < K^SS` (regions III and IV of Figure 17.4 are distinct). -/
theorem azDynamics_Kbar_lt_KQSSG {Q D Γ α : ℝ} (hQ : 0 < Q) (hD : 0 < D) (hΓ : 0 < Γ)
    (hα : 0 < α) (hα1 : α < 1) (h1754 : D < Γ ^ (1 / (1 - α)) * Q ^ (α / (1 - α))) :
    azDynamics_Kbar D Γ α < azDynamics_KQSSG Q Γ α := by
  by_contra hle
  push Not at hle
  have h1 := Real.rpow_le_rpow (azDynamics_KQSSG_pos (α := α) hQ hΓ).le hle hα.le
  have h2 := mul_le_mul_of_nonneg_left h1 hΓ.le
  rw [azDynamics_savings_KQSSG hQ hΓ hα1, azDynamics_savings_Kbar hD hΓ hα] at h2
  linarith

/-- Below `K^SS` the good branch raises capital. -/
theorem azDynamics_good_gt {Q Γ α K : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1) (hK : 0 < K)
    (hKS : K < azDynamics_KQSSG Q Γ α) : K < azDynamics_good Q Γ α K := by
  have h := Real.rpow_lt_rpow hK.le hKS (by linarith : 0 < 1 - α)
  rw [azDynamics_KQSSG_rpow hQ hΓ hα1] at h
  unfold azDynamics_good
  conv_lhs => rw [azDynamics_split (α := α) hK]
  have := Real.rpow_pos_of_pos hK α
  nlinarith

/-- Above `K^SS` the good branch lowers capital (region IV). -/
theorem azDynamics_good_lt {Q Γ α K : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1) (hK : 0 < K)
    (hKS : azDynamics_KQSSG Q Γ α < K) : azDynamics_good Q Γ α K < K := by
  have h := Real.rpow_lt_rpow (azDynamics_KQSSG_pos hQ hΓ).le hKS (by linarith : 0 < 1 - α)
  rw [azDynamics_KQSSG_rpow hQ hΓ hα1] at h
  unfold azDynamics_good
  conv_rhs => rw [azDynamics_split (α := α) hK]
  have := Real.rpow_pos_of_pos hK α
  nlinarith

theorem azDynamics_good_mono {Q Γ α K₁ K₂ : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hK₁ : 0 ≤ K₁) (h12 : K₁ ≤ K₂) : azDynamics_good Q Γ α K₁ ≤ azDynamics_good Q Γ α K₂ := by
  unfold azDynamics_good
  have := Real.rpow_le_rpow hK₁ h12 hα.le
  have := mul_le_mul_of_nonneg_left this hΓ.le
  exact mul_le_mul_of_nonneg_left this hQ.le

/-- Iterating the good branch: `g^m(K) = (K^SS)^{1 − α^m} K^{α^m}`. -/
theorem azDynamics_good_iterate {Q Γ α K : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα1 : α < 1)
    (hK : 0 < K) (m : ℕ) :
    (azDynamics_good Q Γ α)^[m] K =
      azDynamics_KQSSG Q Γ α ^ (1 - α ^ m) * K ^ (α ^ m) := by
  have hS := azDynamics_KQSSG_pos (α := α) hQ hΓ
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold azDynamics_good
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hS _).le (Real.rpow_pos_of_pos hK _).le,
      ← Real.rpow_mul hS.le, ← Real.rpow_mul hK.le]
    have e : Q * Γ = azDynamics_KQSSG Q Γ α ^ (1 - α) := (azDynamics_KQSSG_rpow hQ hΓ hα1).symm
    calc Q * (Γ * (azDynamics_KQSSG Q Γ α ^ ((1 - α ^ m) * α) * K ^ (α ^ m * α)))
        = (Q * Γ) * (azDynamics_KQSSG Q Γ α ^ ((1 - α ^ m) * α) * K ^ (α ^ m * α)) := by ring
      _ = azDynamics_KQSSG Q Γ α ^ (1 - α) *
          (azDynamics_KQSSG Q Γ α ^ ((1 - α ^ m) * α) * K ^ (α ^ m * α)) := by rw [e]
      _ = azDynamics_KQSSG Q Γ α ^ ((1 - α) + (1 - α ^ m) * α) * K ^ (α ^ m * α) := by
          rw [Real.rpow_add hS]; ring
      _ = azDynamics_KQSSG Q Γ α ^ (1 - α ^ (m + 1)) * K ^ (α ^ (m + 1)) := by
          congr 2; ring

/-- Without risk the economy converges to `K^SS`: `g^m(K) → K^QSSG` for every `K > 0`
(the dynamics of region III, MS p. 682). -/
theorem azDynamics_good_iterate_tendsto {Q Γ α K : ℝ} (hQ : 0 < Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hα1 : α < 1) (hK : 0 < K) :
    Tendsto (fun m : ℕ => (azDynamics_good Q Γ α)^[m] K) atTop (𝓝 (azDynamics_KQSSG Q Γ α)) := by
  have hS := azDynamics_KQSSG_pos (α := α) hQ hΓ
  simp_rw [azDynamics_good_iterate hQ hΓ hα1 hK]
  have hp : Tendsto (fun m : ℕ => α ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα.le hα1
  have h1 : Tendsto (fun m : ℕ => azDynamics_KQSSG Q Γ α ^ (1 - α ^ m)) atTop
      (𝓝 (azDynamics_KQSSG Q Γ α ^ ((1 : ℝ) - 0))) :=
    ((Real.continuousAt_const_rpow hS.ne').tendsto).comp (tendsto_const_nhds.sub hp)
  have h2 : Tendsto (fun m : ℕ => K ^ (α ^ m)) atTop (𝓝 (K ^ (0 : ℝ))) :=
    ((Real.continuousAt_const_rpow hK.ne').tendsto).comp hp
  have := h1.mul h2
  simpa using this

/-! ## The growth decomposition (17.55) -/

/-- The low TFP realisation `q (1 − n) Q / (Q − q n)` of `σ(n)` (MS p. 683). -/
noncomputable def azDynamics_sigmaBad (q Q n : ℝ) : ℝ := q * (1 - n) / (Q - q * n) * Q

/-- Acemoglu, (17.55), MS p. 683: `log K(t+1) − log K(t) = log Γ − (1 − α) log K(t) + log σ`,
with `σ = Q` after a good draw and `σ = q (1 − n*) Q / (Q − q n*)` after a bad draw. -/
theorem equation_17_55 {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hqQ : q < Q) (hΓ : 0 < Γ)
    (hK : 0 < K) :
    log (azDynamics_good Q Γ α K) - log K = log Γ - (1 - α) * log K + log Q ∧
      (azDynamics_nK q Q D γ Γ α K < 1 →
        log (azDynamics_bad q Q D γ Γ α K) - log K =
          log Γ - (1 - α) * log K +
            log (azDynamics_sigmaBad q Q (azDynamics_nK q Q D γ Γ α K))) := by
  have hQ : 0 < Q := by linarith
  have hKa := Real.rpow_pos_of_pos hK α
  refine ⟨?_, fun hn => ?_⟩
  · unfold azDynamics_good
    rw [Real.log_mul hQ.ne' (by positivity), Real.log_mul hΓ.ne' hKa.ne', Real.log_rpow hK]
    ring
  · have hd := azModel_denom_pos hq hqQ hn.le
    have h1 : 0 < 1 - azDynamics_nK q Q D γ Γ α K := by linarith
    have hσ : 0 < azDynamics_sigmaBad q Q (azDynamics_nK q Q D γ Γ α K) := by
      unfold azDynamics_sigmaBad
      have := mul_pos hq h1
      positivity
    have e : azDynamics_bad q Q D γ Γ α K =
        azDynamics_sigmaBad q Q (azDynamics_nK q Q D γ Γ α K) * (Γ * K ^ α) := by
      unfold azDynamics_bad azDynamics_sigmaBad
      ring
    rw [e, Real.log_mul hσ.ne' (by positivity), Real.log_mul hΓ.ne' hKa.ne', Real.log_rpow hK]
    ring

/-! ## Proposition 17.11: the variance of TFP -/

/-- Acemoglu, Proposition 17.11, MS p. 684: `V_n = n (1 − n) [Q (Q − q) / (Q − q n)]²`. -/
noncomputable def azDynamics_V (q Q n : ℝ) : ℝ := n * (1 - n) * (Q * (Q - q) / (Q - q * n)) ^ 2

/-- Acemoglu, Proposition 17.11, MS p. 684: `V_n` is the variance of `σ(n)`, which takes the
value `Q` with probability `n` and `q (1 − n) Q / (Q − q n)` with probability `1 − n`, and whose
mean is `σ^e(n)` (17.52). -/
theorem proposition_17_11_variance {q Q n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    n * Q ^ 2 + (1 - n) * azDynamics_sigmaBad q Q n ^ 2 - azDynamics_sigmaE q Q n ^ 2 =
      azDynamics_V q Q n ∧
    azDynamics_sigmaE q Q n = n * Q + (1 - n) * azDynamics_sigmaBad q Q n := by
  have hd := (azModel_denom_pos hq hqQ hn1).ne'
  have hd2 : Q - n * q ≠ 0 := by rwa [mul_comm]
  refine ⟨?_, ?_⟩
  · unfold azDynamics_sigmaBad azDynamics_sigmaE azDynamics_V
    field_simp
    ring
  · unfold azDynamics_sigmaBad azDynamics_sigmaE
    ring

/-- The derivative of `V_n` in `n`:
`V'(n) = Q² (Q − q)² (Q − n (2Q − q)) / (Q − q n)³`. -/
theorem proposition_17_11_hasDerivAt {q Q n : ℝ} (hd : Q - q * n ≠ 0) :
    HasDerivAt (azDynamics_V q Q)
      (Q ^ 2 * (Q - q) ^ 2 * (Q - n * (2 * Q - q)) / (Q - q * n) ^ 3) n := by
  have ha : HasDerivAt (fun x : ℝ => x * (1 - x) * (Q * (Q - q)) ^ 2)
      ((1 * (1 - n) + n * (-1)) * (Q * (Q - q)) ^ 2) n := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) n := by
      simpa using (hasDerivAt_id n).const_sub 1
    exact ((hasDerivAt_id n).mul h1).mul_const _
  have hb : HasDerivAt (fun x : ℝ => (Q - q * x) ^ 2) (2 * (Q - q * n) * (-q)) n := by
    have h2 : HasDerivAt (fun x : ℝ => Q - q * x) (-q) n := by
      simpa using ((hasDerivAt_id n).const_mul q).const_sub Q
    simpa using h2.fun_pow 2
  have hc := ha.div hb (pow_ne_zero 2 hd)
  have e : (fun x : ℝ => x * (1 - x) * (Q * (Q - q)) ^ 2) / (fun x : ℝ => (Q - q * x) ^ 2) =
      azDynamics_V q Q := by
    funext x
    simp only [Pi.div_apply, azDynamics_V, div_pow]
    ring
  rw [e] at hc
  convert hc using 1
  field_simp
  ring

/-- Acemoglu, Proposition 17.11, MS p. 684: `V_n` is strictly increasing on `[0, Q/(2Q − q)]` and
strictly decreasing on `[Q/(2Q − q), 1]`. -/
theorem proposition_17_11_mono {q Q : ℝ} (hq : 0 < q) (hqQ : q < Q) :
    StrictMonoOn (azDynamics_V q Q) (Icc 0 (Q / (2 * Q - q))) ∧
      StrictAntiOn (azDynamics_V q Q) (Icc (Q / (2 * Q - q)) 1) := by
  have h2Q : 0 < 2 * Q - q := by linarith
  have hν1 : Q / (2 * Q - q) ≤ 1 := by rw [div_le_one h2Q]; linarith
  have hderiv : ∀ x, x ≤ 1 → HasDerivAt (azDynamics_V q Q)
      (Q ^ 2 * (Q - q) ^ 2 * (Q - x * (2 * Q - q)) / (Q - q * x) ^ 3) x :=
    fun x hx => proposition_17_11_hasDerivAt (azModel_denom_pos hq hqQ hx).ne'
  have hcont : ∀ a b : ℝ, b ≤ 1 → ContinuousOn (azDynamics_V q Q) (Icc a b) :=
    fun a b hb x hx => (hderiv x (hx.2.trans hb)).continuousAt.continuousWithinAt
  have hQq : 0 < Q ^ 2 * (Q - q) ^ 2 := by
    have : 0 < Q - q := by linarith
    have : 0 < Q := by linarith
    positivity
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont _ _ hν1)
    intro x hx
    rw [interior_Icc] at hx
    have hx1 : x ≤ 1 := hx.2.le.trans hν1
    rw [(hderiv x hx1).deriv]
    have hd := azModel_denom_pos hq hqQ hx1
    have : 0 < Q - x * (2 * Q - q) := by
      have := (lt_div_iff₀ h2Q).1 hx.2
      linarith
    positivity
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont _ _ le_rfl)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx.2.le).deriv]
    have hd := azModel_denom_pos hq hqQ hx.2.le
    have : Q - x * (2 * Q - q) < 0 := by
      have := (div_lt_iff₀ h2Q).1 hx.1
      linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hQq this) (by positivity)

/-- Acemoglu, Proposition 17.11, first bullet, MS p. 684: if `γ ≥ Q/(2Q − q)`, the variance
`V_{n*[K]}` is nonincreasing in `K` (stated as monotonicity in place of `∂V_n/∂K ≤ 0`, since
`n*[K]` has a kink at `K̄`). -/
theorem proposition_17_11_i {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hγν : Q / (2 * Q - q) ≤ γ) :
    AntitoneOn (fun K => azDynamics_V q Q (azDynamics_nK q Q D γ Γ α K)) (Ioi 0) := by
  intro K₁ hK₁ K₂ hK₂ h12
  obtain ⟨h1a, h1b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ (mem_Ioi.1 hK₁)
  obtain ⟨h2a, h2b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ (mem_Ioi.1 hK₂)
  exact (proposition_17_11_mono hq hqQ).2.antitoneOn ⟨by linarith, h1b⟩ ⟨by linarith, h2b⟩
    (azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα (mem_Ioi.1 hK₁) h12)

/-- The capital level `K̃` of Proposition 17.11 with `n*[K̃] = Q / (2Q − q)`. -/
noncomputable def azDynamics_Ktilde (q Q D γ Γ α : ℝ) : ℝ :=
  (D * (Q / (2 * Q - q) - γ) * (Q - q * (Q / (2 * Q - q))) / ((1 - γ) * (Q - q)) / Γ) ^ (1 / α)

/-- Acemoglu, Proposition 17.11, second bullet, MS p. 684: if `γ < Q/(2Q − q)`, then
`K̃ = azDynamics_Ktilde` satisfies `n*(K̃) = Q/(2Q − q) < 1`, the variance `V_{n*[K]}` is strictly
increasing on `(0, K̃]` and nonincreasing on `[K̃, ∞)`. -/
theorem proposition_17_11_ii {q Q D γ Γ α : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hΓ : 0 < Γ) (hα : 0 < α)
    (hγν : γ < Q / (2 * Q - q)) :
    azDynamics_nK q Q D γ Γ α (azDynamics_Ktilde q Q D γ Γ α) = Q / (2 * Q - q) ∧
      Q / (2 * Q - q) < 1 ∧
      StrictMonoOn (fun K => azDynamics_V q Q (azDynamics_nK q Q D γ Γ α K))
        (Ioc 0 (azDynamics_Ktilde q Q D γ Γ α)) ∧
      AntitoneOn (fun K => azDynamics_V q Q (azDynamics_nK q Q D γ Γ α K))
        (Ici (azDynamics_Ktilde q Q D γ Γ α)) := by
  set ν := Q / (2 * Q - q) with hν
  have h2Q : 0 < 2 * Q - q := by linarith
  have hν1 : ν < 1 := by rw [hν, div_lt_one h2Q]; linarith
  have hQq : 0 < Q - q := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hdν := azModel_denom_pos hq hqQ hν1.le
  set st := D * (ν - γ) * (Q - q * ν) / ((1 - γ) * (Q - q)) with hst
  have hst0 : 0 < st := by
    have : 0 < ν - γ := by linarith
    positivity
  have hKt : Γ * azDynamics_Ktilde q Q D γ Γ α ^ α = st := by
    unfold azDynamics_Ktilde
    rw [← hν, ← hst, one_div, Real.rpow_inv_rpow (div_pos hst0 hΓ).le hα.ne']
    field_simp
  -- `ν` is the equilibrium at savings `st`
  have hh : azModel_h q Q D γ st ν = 0 := by
    unfold azModel_h
    rw [hst]
    field_simp
    ring
  have heqm : azModel_IsStaticEqm q Q D γ st ν := by
    rw [azModel_isStaticEqm_iff hq hqQ hγ0 hγ1 hD hst0]
    refine Or.inr ⟨hγν.le, hν1, ?_⟩
    have := azModel_M_sub_Istar (s := st) hq hqQ hD hγ1 hγν.le hν1.le
    rw [hh, zero_div] at this
    linarith
  have hnt : azDynamics_nK q Q D γ Γ α (azDynamics_Ktilde q Q D γ Γ α) = ν := by
    unfold azDynamics_nK
    rw [hKt]
    exact ((proposition_17_8 hq hqQ hγ0 hγ1 hD hQ hst0).1 heqm).symm
  have hstD : st < D := by
    by_contra hle
    push Not at hle
    have := (azModel_nStar_eq_one_iff hq hqQ hγ1 hD hst0).2 hle
    unfold azDynamics_nK at hnt
    rw [hKt] at hnt
    linarith
  have hKt0 : 0 < azDynamics_Ktilde q Q D γ Γ α := Real.rpow_pos_of_pos (div_pos hst0 hΓ) _
  refine ⟨hnt, hν1, ?_, ?_⟩
  · intro K₁ hK₁ K₂ hK₂ h12
    have hs1 : Γ * K₁ ^ α < D := by
      have := Real.rpow_le_rpow hK₁.1.le (h12.le.trans hK₂.2) hα.le
      have := mul_le_mul_of_nonneg_left this hΓ.le
      have : Γ * K₁ ^ α < Γ * K₂ ^ α :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hK₁.1.le h12 hα) hΓ
      have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK₁.1.le
        (h12.le.trans hK₂.2) hα.le) hΓ.le
      linarith
    have hlt := azDynamics_nK_strictMono hq hqQ hγ1 hD hQ hΓ hα hK₁.1 h12 hs1
    have hle2 := azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα (hK₁.1.trans h12) hK₂.2
    rw [hnt] at hle2
    obtain ⟨h1a, _⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK₁.1
    exact (proposition_17_11_mono hq hqQ).1 ⟨by linarith, by linarith⟩ ⟨by linarith, hle2⟩ hlt
  · intro K₁ hK₁ K₂ hK₂ h12
    have hK₁0 : 0 < K₁ := lt_of_lt_of_le hKt0 hK₁
    have hle1 := azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα hKt0 hK₁
    rw [hnt] at hle1
    obtain ⟨_, h1b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ hK₁0
    obtain ⟨_, h2b⟩ := azDynamics_nK_mem (α := α) hq hqQ hγ1 hD hΓ (lt_of_lt_of_le hK₁0 h12)
    have h12' := azDynamics_nK_mono hq hqQ hγ1 hD hQ hΓ hα hK₁0 h12
    exact (proposition_17_11_mono hq hqQ).2.antitoneOn ⟨hle1, h1b⟩ ⟨hle1.trans h12', h2b⟩ h12'

end AZDynamics

end Acemoglu.StochasticGrowth
