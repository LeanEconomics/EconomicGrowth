/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import Mathlib

/-! # Acemoglu Ch. 17.6.1–17.6.2: the Acemoglu–Zilibotti static equilibrium

The environment and the static equilibrium of the Acemoglu–Zilibotti (1997) model of risk,
diversification and growth (Acemoglu, *Introduction to Modern Economic Growth*, MS pp. 670–679).

* `azModel_M` is the minimum-size requirement (17.36); `azModel_Istar`, `azModel_Xstar` are the
  balanced risky investment (17.49) and the safe investment (17.48).
* `equation_17_48`, `equation_17_49`, `equation_17_48_unique`: the reduced portfolio problem
  (17.46)–(17.47) is solved uniquely by (17.48)–(17.49); `azModel_portfolio_goodCapital`: the
  good-state capital is `Q s`.
* `exercise_17_23`, `exercise_17_23_balanced`: the portfolio problem over functions `I(j)` on an
  open set `J` (17.40)–(17.43): (17.48)–(17.49) is optimal, and every optimum is balanced
  almost everywhere on `J`.
* `equation_17_45`, `azModel_household_optimum`: log utility gives the saving rule (17.45), and
  the whole household problem (17.40)–(17.44) is solved by (17.45), (17.48), (17.49).
* `exercise_17_24`, `azModel_freeEntry_openSet_eq`: a free-entry open set is an initial interval.
* `azModel_isStaticEqm_iff`: the static equilibria are `n = 1` (when `s ≥ D`) and the roots of
  `I*(n) = M(n)` in `[γ, 1)`.
* `equation_17_50`, `proposition_17_8`, `exercise_17_25`, `exercise_17_26`: under
  `Q ≥ (2 − γ) q` the static equilibrium is unique and given by (17.50).
* `azModel_unique_iff`: uniqueness for every level of savings holds iff `Q ≥ (2 − γ) q`;
  `azModel_multiple_eqm_at_D` gives two equilibria otherwise.
* `azModel_nStar_mono`, `azModel_nStar_strictMono`: `n*` is increasing in savings (MS p. 679);
  `azModel_nStar_eq_one_iff`: all sectors open exactly when `s ≥ D`.
* `azModel_portfolioMax_one_strictMono`, `azModel_eqm_oldUtility_strictMono`: more open
  sectors give higher ex ante utility (MS p. 679).
* `proposition_17_8_saving`, `proposition_17_8_saving_printed_false`: the saving rule of
  Prop 17.8 is `β (1 − α) K^α / (1 + β)`, not the printed `β (1 − α) K / (1 + β)`.
-/

namespace Acemoglu.StochasticGrowth

open Real MeasureTheory Set

section AZStatic

/-! ## Two elementary inequalities for logarithms -/

/-- The tangent-line bound for `log` used throughout the Acemoglu–Zilibotti model:
`log a ≤ log b + a / b − 1` for `a, b > 0`. -/
theorem azModel_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : log a ≤ log b + a / b - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  linarith

/-- The strict tangent-line bound: `log a < log b + a / b − 1` for `a ≠ b`. -/
theorem azModel_log_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    log a < log b + a / b - 1 := by
  have hne : a / b ≠ 1 := by
    intro h
    exact hab ((div_eq_one_iff_eq hb.ne').1 h)
  have h := Real.log_lt_sub_one_of_pos (div_pos ha hb) hne
  rw [Real.log_div ha.ne' hb.ne'] at h
  linarith

/-! ## Environment (17.36) and the household portfolio (17.46)–(17.49) -/

/-- Acemoglu, equation (17.36), MS p. 672: the minimum size requirement of sector `j`,
`M(j) = max {0, D (j − γ) / (1 − γ)}`. -/
noncomputable def azModel_M (D γ j : ℝ) : ℝ := max 0 (D / (1 - γ) * (j - γ))

/-- Acemoglu, equation (17.49), MS p. 678: the balanced investment in each open sector,
`I*(n) = (Q − q) s / (Q − q n)`. -/
noncomputable def azModel_Istar (q Q n s : ℝ) : ℝ := (Q - q) / (Q - q * n) * s

/-- Acemoglu, equation (17.48), MS p. 678: the safe investment `X* = (1 − n) Q s / (Q − q n)`. -/
noncomputable def azModel_Xstar (q Q n s : ℝ) : ℝ := (1 - n) * Q / (Q - q * n) * s

/-- Acemoglu, objective (17.46), MS p. 677: expected utility of second-period consumption when
the sectors `[0, n]` are open, `n log (R_G (q X + Q I)) + (1 − n) log (R_B q X)`. -/
noncomputable def azModel_portfolioValue (q Q RG RB n X I : ℝ) : ℝ :=
  n * log (RG * (q * X + Q * I)) + (1 - n) * log (RB * (q * X))

/-- The optimal value of (17.46)–(17.47) at savings `s`:
`n log (R_G Q s) + (1 − n) log (R_B q X*)`. -/
noncomputable def azModel_portfolioMax (q Q RG RB n s : ℝ) : ℝ :=
  n * log (RG * (Q * s)) + (1 - n) * log (RB * (q * azModel_Xstar q Q n s))

theorem azModel_denom_pos {q Q n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    0 < Q - q * n := by nlinarith

/-- Acemoglu, MS p. 678: under (17.48)–(17.49) the capital stock in a good state is `Q s`,
`q X* + Q I* = Q s`. -/
theorem azModel_portfolio_goodCapital {q Q n s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    q * azModel_Xstar q Q n s + Q * azModel_Istar q Q n s = Q * s := by
  have hd := (azModel_denom_pos hq hqQ hn1).ne'
  unfold azModel_Xstar azModel_Istar
  field_simp
  ring

/-- The portfolio (17.48)–(17.49) exhausts savings: `X* + n I* = s`. -/
theorem azModel_portfolio_budget {q Q n s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    azModel_Xstar q Q n s + n * azModel_Istar q Q n s = s := by
  have hd := (azModel_denom_pos hq hqQ hn1).ne'
  unfold azModel_Xstar azModel_Istar
  have h : (1 - n) * Q / (Q - q * n) * s + n * ((Q - q) / (Q - q * n) * s) =
      s * ((Q - q * n) / (Q - q * n)) := by ring
  rw [h, div_self hd, mul_one]

theorem azModel_Xstar_pos {q Q n s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n < 1) (hs : 0 < s) :
    0 < azModel_Xstar q Q n s := by
  have hd := azModel_denom_pos hq hqQ hn1.le
  unfold azModel_Xstar
  have h1 : 0 < 1 - n := by linarith
  exact mul_pos (div_pos (mul_pos h1 (by linarith)) hd) hs

theorem azModel_Istar_pos {q Q n s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) (hs : 0 < s) :
    0 < azModel_Istar q Q n s := by
  have hd := azModel_denom_pos hq hqQ hn1
  unfold azModel_Istar
  have : 0 < Q - q := by linarith
  positivity

theorem azModel_portfolioMax_eq {q Q RG RB n s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n ≤ 1) :
    azModel_portfolioMax q Q RG RB n s =
      azModel_portfolioValue q Q RG RB n (azModel_Xstar q Q n s) (azModel_Istar q Q n s) := by
  unfold azModel_portfolioMax azModel_portfolioValue
  rw [azModel_portfolio_goodCapital hq hqQ hn1]

/-- The key identity behind (17.48)–(17.49): the tangent-line weights add up to the share of
savings used, `n (q X + Q T) / (Q s) + (1 − n) X / X* = (X + T) / s`. -/
theorem azModel_weights_identity {q Q n s X T : ℝ} (hq : 0 < q) (hqQ : q < Q) (hn1 : n < 1)
    (hs : 0 < s) :
    (n * (q * X) + Q * T) / (Q * s) + (1 - n) * (q * X / (q * azModel_Xstar q Q n s)) =
      (X + T) / s := by
  have hd := azModel_denom_pos hq hqQ hn1.le
  have h1 : 0 < 1 - n := by linarith
  have hQ : 0 < Q := by linarith
  unfold azModel_Xstar
  field_simp
  ring

/-- Acemoglu, equation (17.48), MS p. 678: the safe investment `X*` together with `I*` maximises
(17.46) subject to (17.47) (prices `R_G, R_B > 0` taken as given, `0 < n < 1`). Any portfolio with
`X > 0`, positive good-state capital and `X + n I ≤ s` does no better. -/
theorem equation_17_48 {q Q RG RB n s X I : ℝ} (hq : 0 < q) (hqQ : q < Q) (hRG : 0 < RG)
    (hRB : 0 < RB) (hn0 : 0 ≤ n) (hn1 : n < 1) (hs : 0 < s) (hX : 0 < X)
    (hG : 0 < q * X + Q * I) (hbud : X + n * I ≤ s) :
    azModel_portfolioValue q Q RG RB n X I ≤ azModel_portfolioMax q Q RG RB n s := by
  have hQ : 0 < Q := by linarith
  have hXs := azModel_Xstar_pos hq hqQ hn1 hs
  have h1 := azModel_log_le (mul_pos hRG hG) (mul_pos hRG (mul_pos hQ hs))
  have h2 := azModel_log_le (mul_pos hRB (mul_pos hq hX)) (mul_pos hRB (mul_pos hq hXs))
  have hw := azModel_weights_identity (X := X) (T := n * I) hq hqQ hn1 hs
  have key : n * (RG * (q * X + Q * I) / (RG * (Q * s))) +
      (1 - n) * (RB * (q * X) / (RB * (q * azModel_Xstar q Q n s))) = (X + n * I) / s := by
    rw [← hw, mul_div_mul_left _ _ hRG.ne', mul_div_mul_left _ _ hRB.ne']
    ring
  have hle : (X + n * I) / s ≤ 1 := (div_le_one hs).2 hbud
  have h1' := mul_le_mul_of_nonneg_left h1 hn0
  have h2' := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - n)
  unfold azModel_portfolioValue azModel_portfolioMax
  nlinarith

/-- Acemoglu, equation (17.48), MS p. 678, uniqueness: a portfolio doing at least as well as
(17.48)–(17.49) coincides with it (`0 < n < 1`). -/
theorem equation_17_48_unique {q Q RG RB n s X I : ℝ} (hq : 0 < q) (hqQ : q < Q) (hRG : 0 < RG)
    (hRB : 0 < RB) (hn0 : 0 < n) (hn1 : n < 1) (hs : 0 < s) (hX : 0 < X)
    (hG : 0 < q * X + Q * I) (hbud : X + n * I ≤ s)
    (hopt : azModel_portfolioMax q Q RG RB n s ≤ azModel_portfolioValue q Q RG RB n X I) :
    X = azModel_Xstar q Q n s ∧ I = azModel_Istar q Q n s := by
  have hQ : 0 < Q := by linarith
  have hXs := azModel_Xstar_pos hq hqQ hn1 hs
  have ha := mul_pos hRG hG
  have hb := mul_pos hRG (mul_pos hQ hs)
  have ha' := mul_pos hRB (mul_pos hq hX)
  have hb' := mul_pos hRB (mul_pos hq hXs)
  have hw := azModel_weights_identity (X := X) (T := n * I) hq hqQ hn1 hs
  have key : n * (RG * (q * X + Q * I) / (RG * (Q * s))) +
      (1 - n) * (RB * (q * X) / (RB * (q * azModel_Xstar q Q n s))) = (X + n * I) / s := by
    rw [← hw, mul_div_mul_left _ _ hRG.ne', mul_div_mul_left _ _ hRB.ne']
    ring
  have hle : (X + n * I) / s ≤ 1 := (div_le_one hs).2 hbud
  have h1 := mul_le_mul_of_nonneg_left (azModel_log_le ha hb) hn0.le
  have h2 := mul_le_mul_of_nonneg_left (azModel_log_le ha' hb') (by linarith : (0 : ℝ) ≤ 1 - n)
  unfold azModel_portfolioValue azModel_portfolioMax at hopt
  have hB : RB * (q * X) = RB * (q * azModel_Xstar q Q n s) := by
    by_contra hne
    have h2s := mul_lt_mul_of_pos_left (azModel_log_lt ha' hb' hne) (by linarith : (0 : ℝ) < 1 - n)
    nlinarith
  have hXeq : X = azModel_Xstar q Q n s := by
    have := mul_left_cancel₀ hRB.ne' hB
    exact mul_left_cancel₀ hq.ne' this
  have hGeq : RG * (q * X + Q * I) = RG * (Q * s) := by
    by_contra hne
    have h1s := mul_lt_mul_of_pos_left (azModel_log_lt ha hb hne) hn0
    nlinarith
  refine ⟨hXeq, ?_⟩
  have h3 := mul_left_cancel₀ hRG.ne' hGeq
  have h4 := azModel_portfolio_goodCapital (s := s) hq hqQ hn1.le
  rw [hXeq] at h3
  have : Q * I = Q * azModel_Istar q Q n s := by linarith
  exact mul_left_cancel₀ hQ.ne' this

/-- Acemoglu, equation (17.49), MS p. 678: the demand for each open asset `I*(n)` is strictly
increasing in the measure `n` of open sectors (for `s > 0`). -/
theorem equation_17_49 {q Q s n n' : ℝ} (hq : 0 < q) (hqQ : q < Q) (hs : 0 < s)
    (hnn' : n < n') (hn' : n' ≤ 1) :
    azModel_Istar q Q n s < azModel_Istar q Q n' s := by
  have hd := azModel_denom_pos hq hqQ (hnn'.le.trans hn')
  have hd' := azModel_denom_pos hq hqQ hn'
  unfold azModel_Istar
  have hQq : 0 < Q - q := by linarith
  have : Q - q * n' < Q - q * n := by nlinarith
  have h := div_lt_div_of_pos_left hQq hd' this
  exact mul_lt_mul_of_pos_right h hs

/-- The `n = 1` case of (17.46)–(17.48): with all sectors open, investing all savings in the
risky sectors (`X = 0`, `I = s`) is optimal. -/
theorem equation_17_48_full {q Q RG RB s X I : ℝ} (hq : 0 < q) (hqQ : q < Q) (hRG : 0 < RG)
    (hX : 0 ≤ X) (hG : 0 < q * X + Q * I) (hbud : X + I ≤ s) :
    azModel_portfolioValue q Q RG RB 1 X I ≤ azModel_portfolioMax q Q RG RB 1 s := by
  unfold azModel_portfolioValue azModel_portfolioMax
  simp only [sub_self, zero_mul, add_zero, one_mul]
  have h : q * X + Q * I ≤ Q * s := by nlinarith
  exact Real.log_le_log (mul_pos hRG hG) (mul_le_mul_of_nonneg_left h hRG.le)

/-! ## The portfolio problem over functions `I(j)`: Exercise 17.23 -/

/-- Acemoglu, Exercise 17.23 and problem (17.40)–(17.43), MS pp. 675–678: when the open set `J`
has measure `n ∈ (0, 1)`, any measurable portfolio `I(j)` (zero outside `J`) with safe holding
`X > 0` and `X + ∫_J I ≤ s` gives expected second-period utility
`∫_J log (R_G (q X + Q I(j))) dj + (1 − n) log (R_B q X)` at most the value of the balanced
portfolio (17.48)–(17.49). -/
theorem exercise_17_23 {q Q RG RB s X : ℝ} {J : Set ℝ} {I : ℝ → ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hRG : 0 < RG) (hRB : 0 < RB) (hJ : MeasurableSet J) (hn0 : 0 < volume.real J)
    (hn1 : volume.real J < 1) (hs : 0 < s) (hX : 0 < X) (hpos : ∀ j ∈ J, 0 < q * X + Q * I j)
    (hI : IntegrableOn I J) (hlog : IntegrableOn (fun j => log (RG * (q * X + Q * I j))) J)
    (hbud : X + ∫ j in J, I j ≤ s) :
    (∫ j in J, log (RG * (q * X + Q * I j))) + (1 - volume.real J) * log (RB * (q * X)) ≤
      azModel_portfolioMax q Q RG RB (volume.real J) s := by
  set n := volume.real J with hn
  have hQ : 0 < Q := by linarith
  have hJfin : volume J ≠ ⊤ := by
    intro h
    rw [hn, Measure.real, h] at hn0
    simp at hn0
  have hXs := azModel_Xstar_pos hq hqQ hn1 hs
  have hb := mul_pos hRG (mul_pos hQ hs)
  set c0 := log (RG * (Q * s)) + q * X / (Q * s) - 1 with hc0
  have hpt : ∀ j ∈ J, log (RG * (q * X + Q * I j)) ≤ c0 + I j / s := by
    intro j hj
    have h := azModel_log_le (mul_pos hRG (hpos j hj)) hb
    have e : RG * (q * X + Q * I j) / (RG * (Q * s)) = q * X / (Q * s) + I j / s := by
      rw [mul_div_mul_left _ _ hRG.ne']
      field_simp
    rw [e] at h
    linarith
  have hc : IntegrableOn (fun _ : ℝ => c0) J := integrableOn_const hJfin
  have hint2 : IntegrableOn (fun j => c0 + I j / s) J := hc.add (hI.div_const s)
  have hmono := setIntegral_mono_on hlog hint2 hJ hpt
  have hcalc : ∫ j in J, (c0 + I j / s) = n * c0 + (∫ j in J, I j) / s := by
    rw [integral_add hc (hI.div_const s), setIntegral_const,
      integral_div, smul_eq_mul]
  rw [hcalc] at hmono
  have ha' := mul_pos hRB (mul_pos hq hX)
  have hb' := mul_pos hRB (mul_pos hq hXs)
  have h2 := mul_le_mul_of_nonneg_left (azModel_log_le ha' hb') (by linarith : (0 : ℝ) ≤ 1 - n)
  have hw := azModel_weights_identity (X := X) (T := ∫ j in J, I j) hq hqQ hn1 hs
  have hle : (X + ∫ j in J, I j) / s ≤ 1 := (div_le_one hs).2 hbud
  have e2 : RB * (q * X) / (RB * (q * azModel_Xstar q Q n s)) =
      q * X / (q * azModel_Xstar q Q n s) := mul_div_mul_left _ _ hRB.ne'
  have e3 : n * (q * X / (Q * s)) + (∫ j in J, I j) / s =
      (n * (q * X) + Q * ∫ j in J, I j) / (Q * s) := by
    field_simp
  unfold azModel_portfolioMax
  rw [e2] at h2
  nlinarith

/-- Acemoglu, Exercise 17.23, MS p. 694 (with the "almost everywhere" qualifier of footnote 4,
MS p. 675): any optimal portfolio over functions is balanced, `I(j) = I*(n)` for almost every
`j ∈ J`, with safe investment `X = X*`. -/
theorem exercise_17_23_balanced {q Q RG RB s X : ℝ} {J : Set ℝ} {I : ℝ → ℝ} (hq : 0 < q)
    (hqQ : q < Q) (hRG : 0 < RG) (hRB : 0 < RB) (hJ : MeasurableSet J)
    (hn0 : 0 < volume.real J) (hn1 : volume.real J < 1) (hs : 0 < s) (hX : 0 < X)
    (hpos : ∀ j ∈ J, 0 < q * X + Q * I j) (hI : IntegrableOn I J)
    (hlog : IntegrableOn (fun j => log (RG * (q * X + Q * I j))) J)
    (hbud : X + ∫ j in J, I j ≤ s)
    (hopt : azModel_portfolioMax q Q RG RB (volume.real J) s ≤
      (∫ j in J, log (RG * (q * X + Q * I j))) + (1 - volume.real J) * log (RB * (q * X))) :
    X = azModel_Xstar q Q (volume.real J) s ∧
      ∀ᵐ j ∂(volume.restrict J), I j = azModel_Istar q Q (volume.real J) s := by
  set n := volume.real J with hn
  have hQ : 0 < Q := by linarith
  have hJfin : volume J ≠ ⊤ := by
    intro h
    rw [hn, Measure.real, h] at hn0
    simp at hn0
  have hXs := azModel_Xstar_pos hq hqQ hn1 hs
  have hb := mul_pos hRG (mul_pos hQ hs)
  set c0 := log (RG * (Q * s)) + q * X / (Q * s) - 1 with hc0
  set g : ℝ → ℝ := fun j => c0 + I j / s - log (RG * (q * X + Q * I j)) with hg
  have hpt : ∀ j ∈ J, 0 ≤ g j := by
    intro j hj
    have h := azModel_log_le (mul_pos hRG (hpos j hj)) hb
    have e : RG * (q * X + Q * I j) / (RG * (Q * s)) = q * X / (Q * s) + I j / s := by
      rw [mul_div_mul_left _ _ hRG.ne']
      field_simp
    rw [e] at h
    simp only [hg]
    linarith
  have hc : IntegrableOn (fun _ : ℝ => c0) J := integrableOn_const hJfin
  have hint2 : IntegrableOn (fun j => c0 + I j / s) J := hc.add (hI.div_const s)
  have hgint : IntegrableOn g J := hint2.sub hlog
  have hcalc : ∫ j in J, g j = n * c0 + (∫ j in J, I j) / s -
      ∫ j in J, log (RG * (q * X + Q * I j)) := by
    simp only [hg]
    rw [integral_sub hint2 hlog, integral_add hc (hI.div_const s),
      setIntegral_const, integral_div, smul_eq_mul]
  have hg0 : 0 ≤ ∫ j in J, g j := setIntegral_nonneg hJ hpt
  have ha' := mul_pos hRB (mul_pos hq hX)
  have hb' := mul_pos hRB (mul_pos hq hXs)
  have h2 := mul_le_mul_of_nonneg_left (azModel_log_le ha' hb') (by linarith : (0 : ℝ) ≤ 1 - n)
  have hw := azModel_weights_identity (X := X) (T := ∫ j in J, I j) hq hqQ hn1 hs
  have hle : (X + ∫ j in J, I j) / s ≤ 1 := (div_le_one hs).2 hbud
  have e2 : RB * (q * X) / (RB * (q * azModel_Xstar q Q n s)) =
      q * X / (q * azModel_Xstar q Q n s) := mul_div_mul_left _ _ hRB.ne'
  have e3 : n * (q * X / (Q * s)) + (∫ j in J, I j) / s =
      (n * (q * X) + Q * ∫ j in J, I j) / (Q * s) := by
    field_simp
  unfold azModel_portfolioMax at hopt
  rw [e2] at h2
  have hB : RB * (q * X) = RB * (q * azModel_Xstar q Q n s) := by
    by_contra hne
    have h2s := mul_lt_mul_of_pos_left (azModel_log_lt ha' hb' hne) (by linarith : (0 : ℝ) < 1 - n)
    rw [e2] at h2s
    nlinarith
  have hXeq : X = azModel_Xstar q Q n s := by
    have := mul_left_cancel₀ hRB.ne' hB
    exact mul_left_cancel₀ hq.ne' this
  refine ⟨hXeq, ?_⟩
  have hgz : ∫ j in J, g j = 0 := by nlinarith
  have hae : g =ᵐ[volume.restrict J] 0 := by
    have hnn : 0 ≤ᵐ[volume.restrict J] g := by
      filter_upwards [ae_restrict_mem hJ] with j hj using hpt j hj
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hgint).1 hgz
  filter_upwards [hae, ae_restrict_mem hJ] with j hj hjJ
  have hgj : g j = 0 := hj
  simp only [hg] at hgj
  have hGeq : RG * (q * X + Q * I j) = RG * (Q * s) := by
    by_contra hne
    have h := azModel_log_lt (mul_pos hRG (hpos j hjJ)) hb hne
    have e : RG * (q * X + Q * I j) / (RG * (Q * s)) = q * X / (Q * s) + I j / s := by
      rw [mul_div_mul_left _ _ hRG.ne']
      field_simp
    rw [e] at h
    linarith
  have h3 := mul_left_cancel₀ hRG.ne' hGeq
  have h4 := azModel_portfolio_goodCapital (s := s) hq hqQ hn1.le
  rw [hXeq] at h3
  have : Q * I j = Q * azModel_Istar q Q n s := by linarith
  exact mul_left_cancel₀ hQ.ne' this

/-! ## Savings (17.45) and the whole household problem -/

/-- Acemoglu, equation (17.45), MS p. 677: with log utility the young save `s* = β w / (1 + β)`
whatever the (log-linear in `s`) value `log s + C` of second-period portfolio returns. -/
theorem equation_17_45 {β w s C : ℝ} (hβ : 0 < β) (hs0 : 0 < s) (hsw : s < w) :
    log (w - s) + β * (log s + C) ≤
      log (w - β / (1 + β) * w) + β * (log (β / (1 + β) * w) + C) := by
  have hw : 0 < w := by linarith
  have h1 : 0 < w - s := by linarith
  have e : w - β / (1 + β) * w = w / (1 + β) := by field_simp; ring
  rw [e]
  have hb1 : 0 < w / (1 + β) := by positivity
  have hb2 : 0 < β / (1 + β) * w := by positivity
  have k1 := azModel_log_le h1 hb1
  have k2 := mul_le_mul_of_nonneg_left (azModel_log_le hs0 hb2) hβ.le
  have e1 : (w - s) / (w / (1 + β)) + β * (s / (β / (1 + β) * w)) = 1 + β := by
    field_simp
    ring
  nlinarith

/-- Acemoglu, equation (17.45), uniqueness: any saving level doing as well as `s*` equals it. -/
theorem equation_17_45_unique {β w s C : ℝ} (hβ : 0 < β) (hs0 : 0 < s) (hsw : s < w)
    (hopt : log (w - β / (1 + β) * w) + β * (log (β / (1 + β) * w) + C) ≤
      log (w - s) + β * (log s + C)) :
    s = β / (1 + β) * w := by
  have hw : 0 < w := by linarith
  have h1 : 0 < w - s := by linarith
  have e : w - β / (1 + β) * w = w / (1 + β) := by field_simp; ring
  rw [e] at hopt
  have hb1 : 0 < w / (1 + β) := by positivity
  have hb2 : 0 < β / (1 + β) * w := by positivity
  have k1 := azModel_log_le h1 hb1
  have e1 : (w - s) / (w / (1 + β)) + β * (s / (β / (1 + β) * w)) = 1 + β := by
    field_simp
    ring
  by_contra hne
  have k2 := mul_lt_mul_of_pos_left (azModel_log_lt hs0 hb2 hne) hβ
  nlinarith

/-- The optimal portfolio value is `log s` plus a constant: `V(s) = log s + V(1)` (`n < 1`). -/
theorem azModel_portfolioMax_scale {q Q RG RB n s : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hRG : 0 < RG) (hRB : 0 < RB) (hn1 : n < 1) (hs : 0 < s) :
    azModel_portfolioMax q Q RG RB n s = log s + azModel_portfolioMax q Q RG RB n 1 := by
  have hQ : 0 < Q := by linarith
  have hX1 := azModel_Xstar_pos hq hqQ hn1 one_pos
  have eX : azModel_Xstar q Q n s = azModel_Xstar q Q n 1 * s := by
    unfold azModel_Xstar; ring
  unfold azModel_portfolioMax
  rw [eX, mul_one, show RG * (Q * s) = RG * Q * s by ring,
    show RB * (q * (azModel_Xstar q Q n 1 * s)) = RB * (q * azModel_Xstar q Q n 1) * s by ring,
    Real.log_mul (by positivity) hs.ne', Real.log_mul (by positivity) hs.ne']
  ring

/-- Acemoglu, problem (17.40)–(17.44) in the reduced form (17.46)–(17.47), MS pp. 675–678: the
plan `s* = β w / (1 + β)` (17.45) with the portfolio (17.48)–(17.49) maximises
`log c + β · [expected log second-period consumption]` over all feasible plans
(`c + s ≤ w`, `X + n I ≤ s`), for `0 ≤ n < 1`. -/
theorem azModel_household_optimum {β w q Q RG RB n c s X I : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (hqQ : q < Q) (hRG : 0 < RG) (hRB : 0 < RB) (hn0 : 0 ≤ n) (hn1 : n < 1) (hc : 0 < c)
    (hs : 0 < s) (hcs : c + s ≤ w) (hX : 0 < X) (hG : 0 < q * X + Q * I)
    (hbud : X + n * I ≤ s) :
    log c + β * azModel_portfolioValue q Q RG RB n X I ≤
      log (w - β / (1 + β) * w) + β * azModel_portfolioMax q Q RG RB n (β / (1 + β) * w) := by
  have hw : 0 < w := by linarith
  have hsw : s < w := by linarith
  have h1 := equation_17_48 hq hqQ hRG hRB hn0 hn1 hs hX hG hbud
  rw [azModel_portfolioMax_scale hq hqQ hRG hRB hn1 hs] at h1
  have h2 := equation_17_45 (C := azModel_portfolioMax q Q RG RB n 1) hβ hs hsw
  have h3 : log c ≤ log (w - s) := Real.log_le_log hc (by linarith)
  rw [azModel_portfolioMax_scale hq hqQ hRG hRB hn1 (by positivity)]
  nlinarith

/-! ## The open set: Exercise 17.24 -/

/-- The free-entry conditions on an open set `J` when households invest `Ibar` in each open
sector (MS p. 676): every open sector meets its minimum size, and any shut sector `j ∈ [0, 1]`
would raise less than `M(j)` if it were offered. -/
def azModel_IsFreeEntryOpenSet (M : ℝ → ℝ) (J : Set ℝ) (Ibar : ℝ) : Prop :=
  J ⊆ Icc 0 1 ∧ (∀ j ∈ J, M j ≤ Ibar) ∧ ∀ j ∈ Icc (0 : ℝ) 1, j ∉ J → Ibar < M j

/-- Acemoglu, Exercise 17.24, MS p. 694: with nondecreasing minimum sizes, if sector `j*` is
open then so is every sector `j ≤ j*`. -/
theorem exercise_17_24 {M : ℝ → ℝ} {J : Set ℝ} {Ibar jstar j : ℝ} (hM : Monotone M)
    (h : azModel_IsFreeEntryOpenSet M J Ibar) (hjs : jstar ∈ J) (hj0 : 0 ≤ j)
    (hj : j ≤ jstar) : j ∈ J := by
  by_contra hjJ
  have h1 := h.2.2 j ⟨hj0, le_trans hj (h.1 hjs).2⟩ hjJ
  have h2 := h.2.1 jstar hjs
  have h3 := hM hj
  linarith

/-- The free-entry open set is the set of sectors whose minimum size the balanced investment
covers. -/
theorem azModel_freeEntry_openSet_eq {M : ℝ → ℝ} {J : Set ℝ} {Ibar : ℝ}
    (h : azModel_IsFreeEntryOpenSet M J Ibar) : J = {j ∈ Icc (0 : ℝ) 1 | M j ≤ Ibar} := by
  ext j
  constructor
  · intro hj
    exact ⟨h.1 hj, h.2.1 j hj⟩
  · rintro ⟨hj, hjM⟩
    by_contra hjJ
    have := h.2.2 j hj hjJ
    linarith

theorem azModel_M_mono {D γ : ℝ} (hD : 0 ≤ D) (hγ1 : γ < 1) : Monotone (azModel_M D γ) := by
  intro a b hab
  unfold azModel_M
  have : 0 ≤ D / (1 - γ) := div_nonneg hD (by linarith)
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (by linarith) this)

theorem azModel_M_of_ge {D γ n : ℝ} (hD : 0 ≤ D) (hγ1 : γ < 1) (hn : γ ≤ n) :
    azModel_M D γ n = D / (1 - γ) * (n - γ) := by
  unfold azModel_M
  have : 0 ≤ D / (1 - γ) := div_nonneg hD (by linarith)
  exact max_eq_right (mul_nonneg this (by linarith))

theorem azModel_M_of_le {D γ n : ℝ} (hD : 0 ≤ D) (hγ1 : γ < 1) (hn : n ≤ γ) :
    azModel_M D γ n = 0 := by
  unfold azModel_M
  have : 0 ≤ D / (1 - γ) := div_nonneg hD (by linarith)
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos this (by linarith))

theorem azModel_M_one {D γ : ℝ} (hD : 0 ≤ D) (hγ1 : γ < 1) : azModel_M D γ 1 = D := by
  rw [azModel_M_of_ge hD hγ1 hγ1.le]
  field_simp [show (1 - γ) ≠ 0 by linarith]

theorem azModel_M_strict {D γ a b : ℝ} (hD : 0 < D) (hγ1 : γ < 1) (ha : γ ≤ a) (hab : a < b) :
    azModel_M D γ a < azModel_M D γ b := by
  rw [azModel_M_of_ge hD.le hγ1 ha, azModel_M_of_ge hD.le hγ1 (ha.trans hab.le)]
  have : 0 < D / (1 - γ) := div_pos hD (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) this

theorem azModel_M_nonneg (D γ j : ℝ) : 0 ≤ azModel_M D γ j := le_max_left _ _

/-- Just above a sector whose minimum size is strictly covered, there is a further sector whose
minimum size is still covered (continuity of (17.36)). -/
theorem azModel_exists_above {D γ n I : ℝ} (hD : 0 < D) (hγ1 : γ < 1) (hn : γ ≤ n)
    (hn1 : n < 1) (hlt : azModel_M D γ n < I) :
    ∃ j, n < j ∧ j ≤ 1 ∧ azModel_M D γ j ≤ I := by
  set δ := min (1 - n) ((1 - γ) * (I - azModel_M D γ n) / D) with hδ
  have h1γ : 0 < 1 - γ := by linarith
  have hδpos : 0 < δ := lt_min (by linarith) (div_pos (mul_pos h1γ (by linarith)) hD)
  refine ⟨n + δ, by linarith, by linarith [min_le_left (1 - n) ((1 - γ) *
    (I - azModel_M D γ n) / D)], ?_⟩
  have hI0 : 0 ≤ I := (azModel_M_nonneg D γ n).trans hlt.le
  rw [azModel_M_of_ge hD.le hγ1 (by linarith)]
  have hMn := azModel_M_of_ge hD.le hγ1 hn
  have hδle : δ ≤ (1 - γ) * (I - azModel_M D γ n) / D := min_le_right _ _
  have : D / (1 - γ) * δ ≤ I - azModel_M D γ n := by
    calc D / (1 - γ) * δ ≤ D / (1 - γ) * ((1 - γ) * (I - azModel_M D γ n) / D) :=
          mul_le_mul_of_nonneg_left hδle (div_nonneg hD.le h1γ.le)
      _ = I - azModel_M D γ n := by field_simp
  rw [hMn] at this
  nlinarith

/-! ## Static equilibrium and Proposition 17.8 -/

/-- Acemoglu, static equilibrium (MS p. 676) in reduced form: the open set is `[0, n]` (Exercise
17.24), households hold the balanced portfolio `I*(n)` of (17.49), and the free-entry conditions
hold for the minimum sizes (17.36). -/
def azModel_IsStaticEqm (q Q D γ s n : ℝ) : Prop :=
  n ∈ Icc (0 : ℝ) 1 ∧ azModel_IsFreeEntryOpenSet (azModel_M D γ) (Icc 0 n) (azModel_Istar q Q n s)

/-- The excess-supply function of Figure 17.2 cleared of denominators:
`h(n) = D (n − γ)(Q − q n) − (1 − γ)(Q − q) s`. -/
noncomputable def azModel_h (q Q D γ s n : ℝ) : ℝ :=
  D * (n - γ) * (Q - q * n) - (1 - γ) * (Q - q) * s

/-- `M(n) − I*(n) = h(n) / ((1 − γ)(Q − q n))` on `[γ, 1]`. -/
theorem azModel_M_sub_Istar {q Q D γ s n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hD : 0 < D)
    (hγ1 : γ < 1) (hn : γ ≤ n) (hn1 : n ≤ 1) :
    azModel_M D γ n - azModel_Istar q Q n s =
      azModel_h q Q D γ s n / ((1 - γ) * (Q - q * n)) := by
  have hd := (azModel_denom_pos hq hqQ hn1).ne'
  have h1γ : (1 - γ) ≠ 0 := by linarith
  rw [azModel_M_of_ge hD.le hγ1 hn]
  unfold azModel_Istar azModel_h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub_div _ _ h1γ hd]
  ring

/-- Characterisation of the static equilibria (no condition on `Q` versus `(2 − γ) q`): either
all sectors are open, which requires `s ≥ D`, or `n ∈ [γ, 1)` solves `M(n) = I*(n)`. -/
theorem azModel_isStaticEqm_iff {q Q D γ s n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hs : 0 < s) :
    azModel_IsStaticEqm q Q D γ s n ↔
      (n = 1 ∧ D ≤ s) ∨ (γ ≤ n ∧ n < 1 ∧ azModel_M D γ n = azModel_Istar q Q n s) := by
  constructor
  · rintro ⟨⟨hn0, hn1⟩, _, hle, hgt⟩
    rcases hn1.lt_or_eq with hn1 | hn1
    · right
      have hIpos := azModel_Istar_pos (n := n) hq hqQ hn1.le hs
      have hγn : γ ≤ n := by
        by_contra hlt
        push Not at hlt
        have := hgt γ ⟨hγ0, hγ1.le⟩ (fun h => by linarith [h.2])
        rw [azModel_M_of_le hD.le hγ1 le_rfl] at this
        linarith
      refine ⟨hγn, hn1, le_antisymm (hle n ⟨hn0, le_rfl⟩) ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hnj, hj1, hjM⟩ := azModel_exists_above hD hγ1 hγn hn1 hlt
      have := hgt j ⟨by linarith, hj1⟩ (fun h => by linarith [h.2])
      linarith
    · left
      refine ⟨hn1, ?_⟩
      have := hle 1 ⟨zero_le_one, hn1.ge⟩
      subst hn1
      rw [azModel_M_one hD.le hγ1] at this
      unfold azModel_Istar at this
      rwa [mul_one, div_self (by linarith : Q - q ≠ 0), one_mul] at this
  · rintro (⟨rfl, hDs⟩ | ⟨hγn, hn1, hMI⟩)
    · refine ⟨⟨zero_le_one, le_rfl⟩, fun _ h => h, fun j hj => ?_, fun j hj hjn => absurd hj hjn⟩
      have h1 := azModel_M_mono hD.le hγ1 hj.2
      rw [azModel_M_one hD.le hγ1] at h1
      unfold azModel_Istar
      rw [mul_one, div_self (by linarith : Q - q ≠ 0), one_mul]
      linarith
    · refine ⟨⟨hγ0.trans hγn, hn1.le⟩, fun j hj => ⟨hj.1, hj.2.trans hn1.le⟩,
        fun j hj => ?_, fun j hj hjn => ?_⟩
      · rw [← hMI]
        exact azModel_M_mono hD.le hγ1 hj.2
      · have hnj : n < j := by
          by_contra h
          push Not at h
          exact hjn ⟨hj.1, h⟩
        rw [← hMI]
        exact azModel_M_strict hD hγ1 hγn hnj

/-- Under `Q ≥ (2 − γ) q`, `h` is strictly increasing on `[γ, 1]` (the demand curve `I*(n)` of
Figure 17.2 crosses `M(n)` at most once). -/
theorem azModel_h_strict {q Q D γ s a b : ℝ} (hq : 0 < q) (hD : 0 < D)
    (hQ : (2 - γ) * q ≤ Q) (hab : a < b) (hb1 : b ≤ 1) :
    azModel_h q Q D γ s a < azModel_h q Q D γ s b := by
  have e : azModel_h q Q D γ s b - azModel_h q Q D γ s a =
      D * (b - a) * (Q + q * γ - q * (a + b)) := by unfold azModel_h; ring
  have h1 : 0 < Q + q * γ - q * (a + b) := by nlinarith
  have h2 : 0 < D * (b - a) * (Q + q * γ - q * (a + b)) :=
    mul_pos (mul_pos hD (by linarith)) h1
  linarith

theorem azModel_h_one {q Q D γ s : ℝ} :
    azModel_h q Q D γ s 1 = (1 - γ) * (Q - q) * (D - s) := by
  unfold azModel_h; ring

/-- The smaller root of the quadratic `q n² − (Q + q γ) n + (D⁻¹ (Q − q)(1 − γ) s + γ Q) = 0`,
the right-hand side of (17.50) with `s = Γ K^α`. -/
noncomputable def azModel_nStarFormula (q Q D γ s : ℝ) : ℝ :=
  ((Q + q * γ) - √((Q + q * γ) ^ 2 - 4 * q * (D⁻¹ * (Q - q) * (1 - γ) * s + γ * Q))) / (2 * q)

/-- Acemoglu, (17.50), MS p. 679: the equilibrium measure of open sectors as a function of
savings `s = Γ K^α`: the formula when `s < D`, and `1` otherwise. -/
noncomputable def azModel_nStar (q Q D γ s : ℝ) : ℝ :=
  if s < D then azModel_nStarFormula q Q D γ s else 1

/-- For `0 < s < D` the formula (17.50) is a root of `h` lying in `(γ, 1)`. -/
theorem azModel_nStarFormula_root {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hs : 0 < s) (hsD : s < D) :
    γ < azModel_nStarFormula q Q D γ s ∧ azModel_nStarFormula q Q D γ s < 1 ∧
      azModel_h q Q D γ s (azModel_nStarFormula q Q D γ s) = 0 := by
  set b := Q + q * γ with hb
  set c := D⁻¹ * (Q - q) * (1 - γ) * s + γ * Q with hc
  set disc := b ^ 2 - 4 * q * c with hdisc
  have hsD' : D⁻¹ * s < 1 := by rw [inv_mul_lt_iff₀ hD]; linarith
  have hQq : 0 < Q - q := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hDs : 0 < D⁻¹ * s := by positivity
  have hcb : c < b - q := by
    have : D⁻¹ * (Q - q) * (1 - γ) * s = (D⁻¹ * s) * ((Q - q) * (1 - γ)) := by ring
    nlinarith [mul_pos hQq h1γ]
  have hcγ : γ * Q < c := by
    have : 0 < D⁻¹ * (Q - q) * (1 - γ) * s := by positivity
    linarith
  have hdisc_gt : (b - 2 * q) ^ 2 < disc := by nlinarith
  have hdisc_pos : 0 < disc := lt_of_le_of_lt (sq_nonneg _) hdisc_gt
  set S := √disc with hS
  have hS2 : S ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hf : azModel_nStarFormula q Q D γ s = (b - S) / (2 * q) := rfl
  rw [hf]
  have h2q : 0 < 2 * q := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ h2q]
    have hpos : 0 < Q - q * γ := by nlinarith
    have : S < Q - q * γ := by
      rw [hS, Real.sqrt_lt' hpos]
      nlinarith
    nlinarith
  · rw [div_lt_one h2q]
    have : b - 2 * q < S := by
      rcases lt_or_ge (b - 2 * q) 0 with h | h
      · linarith
      · rw [hS, Real.lt_sqrt h]
        exact hdisc_gt
    linarith
  · have hr : 4 * q * (q * ((b - S) / (2 * q)) ^ 2 - b * ((b - S) / (2 * q)) + c) =
        S ^ 2 - (b ^ 2 - 4 * q * c) := by
      field_simp
      ring
    rw [hS2, hdisc, sub_self] at hr
    have hr' : q * ((b - S) / (2 * q)) ^ 2 - b * ((b - S) / (2 * q)) + c = 0 := by
      have h4q : (4 * q) ≠ 0 := by positivity
      exact (mul_eq_zero.1 hr).resolve_left h4q
    have hDD : D * D⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
    unfold azModel_h
    linear_combination (-D) * hr' + ((Q - q) * (1 - γ) * s) * hDD

/-- At `s = D` the formula (17.50) equals `1` (under `Q ≥ (2 − γ) q`), so (17.50) may be used on
the closed range `K ≤ D^{1/α} Γ^{−1/α}` as printed. -/
theorem azModel_nStarFormula_at_D {q Q D γ : ℝ} (hq : 0 < q) (hD : 0 < D)
    (hQ : (2 - γ) * q ≤ Q) : azModel_nStarFormula q Q D γ D = 1 := by
  unfold azModel_nStarFormula
  have hDD : D⁻¹ * (Q - q) * (1 - γ) * D = (Q - q) * (1 - γ) := by
    field_simp
  rw [hDD]
  have e : (Q + q * γ) ^ 2 - 4 * q * ((Q - q) * (1 - γ) + γ * Q) = (Q + q * γ - 2 * q) ^ 2 := by
    ring
  rw [e, Real.sqrt_sq (by nlinarith)]
  field_simp
  ring

theorem azModel_nStar_ge {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hs : 0 < s) :
    γ < azModel_nStar q Q D γ s ∧ azModel_nStar q Q D γ s ≤ 1 := by
  unfold azModel_nStar
  split_ifs with hsD
  · obtain ⟨h1, h2, _⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs hsD
    exact ⟨h1, h2.le⟩
  · exact ⟨hγ1, le_rfl⟩

/-- `n* = 1` exactly when savings cover the largest minimum size, `s ≥ D`. -/
theorem azModel_nStar_eq_one_iff {q Q D γ s : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ1 : γ < 1)
    (hD : 0 < D) (hs : 0 < s) : azModel_nStar q Q D γ s = 1 ↔ D ≤ s := by
  unfold azModel_nStar
  split_ifs with hsD
  · obtain ⟨_, h2, _⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs hsD
    constructor
    · intro h; linarith
    · intro h; linarith
  · exact ⟨fun _ => not_lt.1 hsD, fun _ => rfl⟩

/-- Acemoglu, Proposition 17.8, MS p. 679: if `Q ≥ (2 − γ) q`, then for given savings
`s = Γ K^α > 0` there is a unique static equilibrium, with open set `[0, n*]` and `n*` given by
(17.50) (`azModel_nStar`). -/
theorem proposition_17_8 {q Q D γ s n : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) :
    azModel_IsStaticEqm q Q D γ s n ↔ n = azModel_nStar q Q D γ s := by
  rw [azModel_isStaticEqm_iff hq hqQ hγ0 hγ1 hD hs]
  unfold azModel_nStar
  split_ifs with hsD
  · obtain ⟨hr1, hr2, hr3⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs hsD
    set r := azModel_nStarFormula q Q D γ s
    constructor
    · rintro (⟨_, hDs⟩ | ⟨hγn, hn1, hMI⟩)
      · linarith
      · have hh : azModel_h q Q D γ s n = 0 := by
          have := azModel_M_sub_Istar (s := s) hq hqQ hD hγ1 hγn hn1.le
          rw [hMI, sub_self] at this
          have hden : 0 < (1 - γ) * (Q - q * n) :=
            mul_pos (by linarith) (azModel_denom_pos hq hqQ hn1.le)
          exact (div_eq_zero_iff.1 this.symm).resolve_right hden.ne'
        rcases lt_trichotomy n r with h | h | h
        · have := azModel_h_strict (s := s) hq hD hQ h hr2.le
          linarith
        · exact h
        · have := azModel_h_strict (s := s) hq hD hQ h hn1.le
          linarith
    · rintro rfl
      right
      refine ⟨hr1.le, hr2, ?_⟩
      have := azModel_M_sub_Istar (s := s) hq hqQ hD hγ1 hr1.le hr2.le
      rw [hr3, zero_div] at this
      linarith
  · push Not at hsD
    constructor
    · rintro (⟨h1, _⟩ | ⟨hγn, hn1, hMI⟩)
      · exact h1
      · exfalso
        have hh : azModel_h q Q D γ s n = 0 := by
          have := azModel_M_sub_Istar (s := s) hq hqQ hD hγ1 hγn hn1.le
          rw [hMI, sub_self] at this
          have hden : 0 < (1 - γ) * (Q - q * n) :=
            mul_pos (by linarith) (azModel_denom_pos hq hqQ hn1.le)
          exact (div_eq_zero_iff.1 this.symm).resolve_right hden.ne'
        have h1 := azModel_h_strict (s := s) hq hD hQ hn1 le_rfl
        rw [azModel_h_one] at h1
        have : (1 - γ) * (Q - q) * (D - s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
    · rintro rfl
      exact Or.inl ⟨rfl, hsD⟩

/-- Acemoglu, Exercise 17.25, MS p. 694: `Q ≥ (2 − γ) q` is sufficient for the curves (17.36)
and (17.49) of Figure 17.2 to determine a unique equilibrium. -/
theorem exercise_17_25 {q Q D γ s n n' : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s)
    (h : azModel_IsStaticEqm q Q D γ s n) (h' : azModel_IsStaticEqm q Q D γ s n') : n = n' := by
  rw [proposition_17_8 hq hqQ hγ0 hγ1 hD hQ hs] at h h'
  rw [h, h']

/-- Without `Q ≥ (2 − γ) q` the static equilibrium need not be unique: at `s = D` both `n = 1`
and `n = Q / q − 1 + γ < 1` are equilibria (MS pp. 678–679, multiple equilibria). -/
theorem azModel_multiple_eqm_at_D {q Q D γ : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : Q < (2 - γ) * q) :
    azModel_IsStaticEqm q Q D γ D 1 ∧ azModel_IsStaticEqm q Q D γ D (Q / q - 1 + γ) ∧
      Q / q - 1 + γ < 1 := by
  have hn1 : Q / q - 1 + γ < 1 := by
    have : Q / q < 2 - γ := by rw [div_lt_iff₀ hq]; linarith
    linarith
  have hγn : γ ≤ Q / q - 1 + γ := by
    have : 1 ≤ Q / q := by rw [le_div_iff₀ hq]; linarith
    linarith
  refine ⟨(azModel_isStaticEqm_iff hq hqQ hγ0 hγ1 hD hD).2 (Or.inl ⟨rfl, le_rfl⟩),
    (azModel_isStaticEqm_iff hq hqQ hγ0 hγ1 hD hD).2 (Or.inr ⟨hγn, hn1, ?_⟩), hn1⟩
  have := azModel_M_sub_Istar (s := D) hq hqQ hD hγ1 hγn hn1.le
  have hh : azModel_h q Q D γ D (Q / q - 1 + γ) = 0 := by
    unfold azModel_h
    field_simp
    ring
  rw [hh, zero_div] at this
  linarith

/-- Uniqueness of the static equilibrium for every level of savings holds exactly when
`Q ≥ (2 − γ) q` (the book's sufficient condition, MS p. 678, is also necessary). -/
theorem azModel_unique_iff {q Q D γ : ℝ} (hq : 0 < q) (hqQ : q < Q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hD : 0 < D) :
    (∀ s, 0 < s → ∀ n n', azModel_IsStaticEqm q Q D γ s n → azModel_IsStaticEqm q Q D γ s n' →
      n = n') ↔ (2 - γ) * q ≤ Q := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2, h3⟩ := azModel_multiple_eqm_at_D hq hqQ hγ0 hγ1 hD hlt
    have := h D hD _ _ h1 h2
    linarith
  · intro hQ s hs n n' h h'
    exact exercise_17_25 hq hqQ hγ0 hγ1 hD hQ hs h h'

/-- Acemoglu, Exercise 17.26, MS p. 694, part (i): if fewer sectors than `n*` are open, some
shut sector would meet its minimum size if offered (a profitable deviation for an
intermediary). -/
theorem exercise_17_26_i {q Q D γ s n : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s)
    (hn : n < azModel_nStar q Q D γ s) :
    ∃ j, n < j ∧ j ≤ 1 ∧ azModel_M D γ j ≤ azModel_Istar q Q n s := by
  obtain ⟨_, hle1⟩ := azModel_nStar_ge hq hqQ hγ1 hD hs
  have hn1 : n < 1 := lt_of_lt_of_le hn hle1
  have hIpos := azModel_Istar_pos (n := n) hq hqQ hn1.le hs
  rcases lt_or_ge n γ with hγn | hγn
  · refine ⟨γ, hγn, hγ1.le, ?_⟩
    rw [azModel_M_of_le hD.le hγ1 le_rfl]
    exact hIpos.le
  · apply azModel_exists_above hD hγ1 hγn hn1
    have hneg : azModel_h q Q D γ s n < 0 := by
      unfold azModel_nStar at hn
      split_ifs at hn with hsD
      · obtain ⟨_, hr2, hr3⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs hsD
        have := azModel_h_strict (s := s) hq hD hQ hn hr2.le
        linarith
      · push Not at hsD
        have h1 := azModel_h_strict (s := s) hq hD hQ hn le_rfl
        rw [azModel_h_one] at h1
        have : (1 - γ) * (Q - q) * (D - s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
    have := azModel_M_sub_Istar (s := s) hq hqQ hD hγ1 hγn hn1.le
    have hden : 0 < (1 - γ) * (Q - q * n) :=
      mul_pos (by linarith) (azModel_denom_pos hq hqQ hn1.le)
    have : azModel_h q Q D γ s n / ((1 - γ) * (Q - q * n)) < 0 := div_neg_of_neg_of_pos hneg hden
    linarith

/-- Acemoglu, Exercise 17.26, MS p. 694, part (ii): if more sectors than `n*` were open, the
marginal open sector could not meet its minimum size (feasibility fails). -/
theorem exercise_17_26_ii {q Q D γ s n : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs : 0 < s) (hn1 : n ≤ 1)
    (hn : azModel_nStar q Q D γ s < n) :
    azModel_Istar q Q n s < azModel_M D γ n := by
  obtain ⟨hge, _⟩ := azModel_nStar_ge hq hqQ hγ1 hD hs
  have hγn : γ ≤ n := by linarith
  unfold azModel_nStar at hn
  split_ifs at hn with hsD
  · obtain ⟨_, _, hr3⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs hsD
    have hpos := azModel_h_strict (s := s) hq hD hQ hn hn1
    rw [hr3] at hpos
    have := azModel_M_sub_Istar (s := s) hq hqQ hD hγ1 hγn hn1
    have hden : 0 < (1 - γ) * (Q - q * n) :=
      mul_pos (by linarith) (azModel_denom_pos hq hqQ hn1)
    have : 0 < azModel_h q Q D γ s n / ((1 - γ) * (Q - q * n)) := div_pos hpos hden
    linarith
  · linarith

/-- The threshold of (17.50): `Γ K^α ≤ D ↔ K ≤ D^{1/α} Γ^{−1/α}`. -/
theorem azModel_threshold_iff {Γ D α K : ℝ} (hΓ : 0 < Γ) (hD : 0 < D) (hα : 0 < α)
    (hK : 0 ≤ K) : Γ * K ^ α ≤ D ↔ K ≤ D ^ (1 / α) * Γ ^ (-1 / α) := by
  have e : D ^ (1 / α) * Γ ^ (-1 / α) = (D / Γ) ^ α⁻¹ := by
    rw [Real.div_rpow hD.le hΓ.le, neg_div, Real.rpow_neg hΓ.le, one_div, div_eq_mul_inv]
  rw [e, Real.le_rpow_inv_iff_of_pos hK (div_nonneg hD.le hΓ.le) hα, le_div_iff₀ hΓ, mul_comm]

/-- Acemoglu, equation (17.50), MS p. 679: with `s*(t) = Γ K(t)^α`, `n*[K]` is given by the
quadratic-root formula when `K ≤ D^{1/α} Γ^{−1/α}` and equals `1` when
`K > D^{1/α} Γ^{−1/α}` (under `Q ≥ (2 − γ) q`). -/
theorem equation_17_50 {q Q D γ Γ α K : ℝ} (hq : 0 < q) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q)
    (hΓ : 0 < Γ) (hα : 0 < α) (hK : 0 ≤ K) :
    (K ≤ D ^ (1 / α) * Γ ^ (-1 / α) →
      azModel_nStar q Q D γ (Γ * K ^ α) = azModel_nStarFormula q Q D γ (Γ * K ^ α)) ∧
    (D ^ (1 / α) * Γ ^ (-1 / α) < K → azModel_nStar q Q D γ (Γ * K ^ α) = 1) := by
  constructor
  · intro hle
    rw [← azModel_threshold_iff hΓ hD hα hK] at hle
    unfold azModel_nStar
    split_ifs with hlt
    · rfl
    · have heq : Γ * K ^ α = D := le_antisymm hle (not_lt.1 hlt)
      rw [heq, azModel_nStarFormula_at_D hq hD hQ]
  · intro hlt
    have : ¬ Γ * K ^ α ≤ D := by
      rw [azModel_threshold_iff hΓ hD hα hK]
      exact not_le.2 hlt
    unfold azModel_nStar
    rw [ite_eq_right (fun h => this h.le)]

/-- `n*` is nondecreasing in savings (MS p. 679: "n*[K] is increasing in K"). -/
theorem azModel_nStar_mono {q Q D γ s₁ s₂ : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂) :
    azModel_nStar q Q D γ s₁ ≤ azModel_nStar q Q D γ s₂ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ h12
  obtain ⟨_, hle⟩ := azModel_nStar_ge hq hqQ hγ1 hD hs₁
  by_cases h2 : s₂ < D
  · have h1 : s₁ < D := lt_of_le_of_lt h12 h2
    obtain ⟨_, hr12, hr13⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs₁ h1
    obtain ⟨_, hr22, hr23⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs₂ h2
    unfold azModel_nStar
    rw [ite_eq_left h1, ite_eq_left h2]
    by_contra hlt
    push Not at hlt
    have := azModel_h_strict (s := s₁) hq hD hQ hlt hr12.le
    have e : azModel_h q Q D γ s₁ (azModel_nStarFormula q Q D γ s₂) =
        azModel_h q Q D γ s₂ (azModel_nStarFormula q Q D γ s₂) + (1 - γ) * (Q - q) * (s₂ - s₁) := by
      unfold azModel_h; ring
    have : 0 ≤ (1 - γ) * (Q - q) * (s₂ - s₁) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · unfold azModel_nStar at hle ⊢
    rw [ite_eq_right h2]
    exact hle

/-- `n*` is strictly increasing in savings below the full-diversification threshold `D`. -/
theorem azModel_nStar_strictMono {q Q D γ s₁ s₂ : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hγ1 : γ < 1) (hD : 0 < D) (hQ : (2 - γ) * q ≤ Q) (hs₁ : 0 < s₁) (h12 : s₁ < s₂)
    (h1 : s₁ < D) : azModel_nStar q Q D γ s₁ < azModel_nStar q Q D γ s₂ := by
  have hs₂ : 0 < s₂ := hs₁.trans h12
  obtain ⟨_, hr12, hr13⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs₁ h1
  unfold azModel_nStar
  rw [ite_eq_left h1]
  split_ifs with h2
  · obtain ⟨_, hr22, hr23⟩ := azModel_nStarFormula_root hq hqQ hγ1 hD hs₂ h2
    by_contra hle
    push Not at hle
    have e : azModel_h q Q D γ s₁ (azModel_nStarFormula q Q D γ s₂) =
        azModel_h q Q D γ s₂ (azModel_nStarFormula q Q D γ s₂) + (1 - γ) * (Q - q) * (s₂ - s₁) := by
      unfold azModel_h; ring
    have hp : 0 < (1 - γ) * (Q - q) * (s₂ - s₁) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    rcases hle.lt_or_eq with hlt | heq
    · have := azModel_h_strict (s := s₁) hq hD hQ hlt hr12.le
      linarith
    · rw [heq] at e hr23
      linarith
  · exact hr12

/-! ## Ranking of multiple equilibria -/

/-- More open sectors raise the household's optimal expected log return (prices normalised,
`R_G = R_B = 1`): the value of (17.46)–(17.47) is strictly increasing in `n ∈ [0, 1]`
(MS p. 679, "safety in numbers"). -/
theorem azModel_portfolioMax_one_strictMono {q Q n n' s : ℝ} (hq : 0 < q) (hqQ : q < Q)
    (hs : 0 < s) (hn0 : 0 ≤ n) (hnn' : n < n') (hn' : n' ≤ 1) :
    azModel_portfolioMax q Q 1 1 n s < azModel_portfolioMax q Q 1 1 n' s := by
  have hQ : 0 < Q := by linarith
  have hn1 : n < 1 := lt_of_lt_of_le hnn' hn'
  have hn'0 : 0 < n' := lt_of_le_of_lt hn0 hnn'
  set X := azModel_Xstar q Q n s with hXdef
  set I := azModel_Istar q Q n s with hIdef
  have hX := azModel_Xstar_pos hq hqQ hn1 hs
  have hI := azModel_Istar_pos (n := n) hq hqQ hn1.le hs
  have hbud := azModel_portfolio_budget (s := s) hq hqQ hn1.le
  have hqX : 0 < q * X := mul_pos hq hX
  -- the upper bound at `n'` for the feasible portfolio `(X, n I / n')`
  have hG' : 0 < q * X + Q * (n * I / n') := by positivity
  have hbud' : X + n' * (n * I / n') ≤ s := by
    rw [show n' * (n * I / n') = n * I by field_simp]
    linarith
  have hupper : azModel_portfolioValue q Q 1 1 n' X (n * I / n') ≤
      azModel_portfolioMax q Q 1 1 n' s := by
    rcases hn'.lt_or_eq with hlt | heq
    · exact equation_17_48 hq hqQ one_pos one_pos hn'0.le hlt hs hX hG' hbud'
    · subst heq
      exact equation_17_48_full hq hqQ one_pos hX.le hG' (by linarith)
  rw [azModel_portfolioMax_eq hq hqQ hn1.le]
  rcases hn0.lt_or_eq with hnpos | hnz
  · -- strict concavity of `log`
    have hw1 : 0 < n / n' := div_pos hnpos hn'0
    have hw2 : 0 < 1 - n / n' := by rw [sub_pos, div_lt_one hn'0]; exact hnn'
    have hne : q * X + Q * I ≠ q * X := by
      intro h; have : Q * I = 0 := by linarith
      exact (mul_pos hQ hI).ne' this
    have hcc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 (by positivity : 0 < q * X + Q * I))
      (Set.mem_Ioi.2 hqX) hne hw1 hw2 (by ring)
    simp only [smul_eq_mul] at hcc
    have hmix : n / n' * (q * X + Q * I) + (1 - n / n') * (q * X) = q * X + Q * (n * I / n') := by
      field_simp
      ring
    rw [hmix] at hcc
    have hval : n * log (q * X + Q * I) + (n' - n) * log (q * X) <
        n' * log (q * X + Q * (n * I / n')) := by
      have := mul_lt_mul_of_pos_left hcc hn'0
      have e : n' * (n / n' * log (q * X + Q * I) + (1 - n / n') * log (q * X)) =
          n * log (q * X + Q * I) + (n' - n) * log (q * X) := by
        field_simp
      linarith
    unfold azModel_portfolioValue at hupper ⊢
    simp only [one_mul] at hupper ⊢
    nlinarith
  · -- `n = 0`: the all-safe portfolio is strictly improvable once some sector opens
    subst hnz
    have hX0 : azModel_Xstar q Q 0 s = s := by
      unfold azModel_Xstar
      simp [hQ.ne']
    unfold azModel_portfolioValue
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    rw [hX0]
    rcases hn'.lt_or_eq with hlt | heq
    · have hbound : azModel_portfolioValue q Q 1 1 n' s 0 ≤ azModel_portfolioMax q Q 1 1 n' s :=
        equation_17_48 hq hqQ one_pos one_pos hn'0.le hlt hs hs (by simpa using mul_pos hq hs)
          (by simp)
      have hv : azModel_portfolioValue q Q 1 1 n' s 0 = log (q * s) := by
        unfold azModel_portfolioValue; simp only [mul_zero, add_zero, one_mul]; ring
      rcases hbound.lt_or_eq with hlt' | heq'
      · linarith
      · exfalso
        have := (equation_17_48_unique hq hqQ one_pos one_pos hn'0 hlt hs hs
          (by simpa using mul_pos hq hs) (by simp) heq'.ge).2
        have hI' := azModel_Istar_pos (n := n') hq hqQ hlt.le hs
        linarith
    · subst heq
      unfold azModel_portfolioMax
      simp only [sub_self, zero_mul, add_zero, one_mul]
      exact Real.log_lt_log (mul_pos hq hs) (mul_lt_mul_of_pos_right hqQ hs)

/-- In equilibrium the old consume their capital income, `c₂ = R K' = α K'^α` (17.39), so
ex ante utility of second-period consumption is `log α + α V(n)`, with `V` the normalised
portfolio value. -/
theorem azModel_eqm_oldUtility_eq {α q Q n s : ℝ} (hα : 0 < α) (hq : 0 < q) (hqQ : q < Q)
    (hs : 0 < s) (hn1 : n ≤ 1) :
    n * log (α * (Q * s) ^ α) + (1 - n) * log (α * (q * azModel_Xstar q Q n s) ^ α) =
      log α + α * azModel_portfolioMax q Q 1 1 n s := by
  have hQ : 0 < Q := by linarith
  unfold azModel_portfolioMax
  simp only [one_mul]
  rw [Real.log_mul hα.ne' (by positivity), Real.log_rpow (by positivity)]
  rcases hn1.lt_or_eq with hlt | heq
  · have hX := azModel_Xstar_pos hq hqQ hlt hs
    rw [Real.log_mul hα.ne' (by positivity), Real.log_rpow (by positivity)]
    ring
  · subst heq
    simp only [sub_self, zero_mul, add_zero, one_mul]

/-- Acemoglu, MS p. 679: when there are multiple equilibria, the one with more active sectors
gives higher ex ante utility (for given savings `s`, equilibrium returns (17.39)). -/
theorem azModel_eqm_oldUtility_strictMono {α q Q n n' s : ℝ} (hα : 0 < α) (hq : 0 < q)
    (hqQ : q < Q) (hs : 0 < s) (hn0 : 0 ≤ n) (hnn' : n < n') (hn' : n' ≤ 1) :
    n * log (α * (Q * s) ^ α) + (1 - n) * log (α * (q * azModel_Xstar q Q n s) ^ α) <
      n' * log (α * (Q * s) ^ α) + (1 - n') * log (α * (q * azModel_Xstar q Q n' s) ^ α) := by
  rw [azModel_eqm_oldUtility_eq hα hq hqQ hs (hnn'.le.trans hn'),
    azModel_eqm_oldUtility_eq hα hq hqQ hs hn']
  have := azModel_portfolioMax_one_strictMono hq hqQ hs hn0 hnn' hn'
  nlinarith

/-! ## Saving rule of Proposition 17.8 (misprint) -/

/-- Acemoglu, Proposition 17.8, MS p. 679, corrected: equilibrium savings are
`s*(t) = β (1 − α) K(t)^α / (1 + β) = Γ K(t)^α`, from (17.45) with the wage
`w = (1 − α) K^α` of (17.38). -/
theorem proposition_17_8_saving (α β K : ℝ) :
    β / (1 + β) * ((1 - α) * K ^ α) = (1 - α) * β / (1 + β) * K ^ α := by ring

/-- Acemoglu, Proposition 17.8, MS p. 679: the printed saving rule `β (1 − α) K(t) / (1 + β)`
(with `K` in place of `K^α`) is not the equilibrium saving rule: at `α = 1/2`, `β = 1`, `K = 4`
the two differ. -/
theorem proposition_17_8_saving_printed_false :
    ¬ ∀ α β K : ℝ, 0 < α → α < 1 → 0 < β → 0 < K →
      β / (1 + β) * ((1 - α) * K ^ α) = β * (1 - α) * K / (1 + β) := by
  intro h
  have h4 := h (1 / 2) 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e] at h4
  norm_num at h4

end AZStatic

end Acemoglu.StochasticGrowth
