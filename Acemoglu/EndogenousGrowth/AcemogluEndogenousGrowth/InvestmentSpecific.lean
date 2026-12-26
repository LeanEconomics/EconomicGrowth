/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AKMMGrowth.AKGrowth
import AKMMGrowth.ISTCOptimality
import AcemogluNeoclassicalGrowth.Household

/-! # The two-sector AK model (Acemoglu, §11.3)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 11, §11.3 (MS pp. 426–429), Rebelo's
two-sector model: consumption `C = B K_C^α L^{1−α}` (11.27), investment `I = A K_I` (11.28),
`K̇ = I − δK`, `K_C = (1 − κ)K`, `K_I = κK`, the consumption good the numeraire.

* A household certificate for exponential paths with a constant return and an arbitrary wage
  path (`investSpecific_household_exp`, from the Chapter 8 `household_sufficiency`).
* Firms: the marginal products in the consumption sector (`investSpecific_mpk`,
  `investSpecific_mpl`); the capital allocation `κ ∈ (0, 1)` maximises the value of output iff
  returns are equalised, (11.29) (`equation_11_29`).
* Growth of the relative price, consumption and the wage along any path of `K_C`
  (`investSpecific_price_growth`, `investSpecific_output_growth`, `investSpecific_wage_growth`);
  (11.30) on a path with constant `κ` (`equation_11_30`).
* (11.31): wealth `p_I k / p_C` in consumption units earns `r_I/p_I + ṗ_I/p_I − ṗ_C/p_C`
  (`equation_11_31`), and on the BGP `r_C = A − δ − (1 − α)g_K` (`equation_11_31_bgp`).
* (11.32)–(11.34) (`equation_11_32`, `equation_11_33_34`, `investSpecific_denom_pos`); the
  Euler equation forces `K̇_C/K_C = g_K` at every date, not only on a BGP
  (`investSpecific_euler_every_t`).
* Proposition 11.4, corrected: with `α(1 − θ)(A − δ) < ρ` (bounded utility, `κ < 1`) and
  `g_K > −δ` (`κ > 0`), the path with `κ = (g_K + δ)/A` from `t = 0` is an equilibrium: firms
  optimise, the household optimises (catching-up, against all plans with the no-Ponzi
  condition), consumption and the wage grow at `αg_K`, capital at `g_K` (`proposition_11_4`);
  every path satisfying the household's Euler equation and transversality condition is this
  one (`proposition_11_4_unique`, through AKMM `ak_footnote_24_unique`). Without the bound the
  claimed growth rate of capital is infeasible (`proposition_11_4_printed_false`).
* Capital deepening `K/C` grows at `(1 − α)g_K` (`investSpecific_capital_deepening`); growth
  falls with `ρ` (`investSpecific_growth_anti_rho`).
-/

namespace Acemoglu.EndogenousGrowth

open Real Filter Topology Set
open Acemoglu.NeoclassicalGrowth

section InvestSpecificHousehold

/-- `exp(bT) → 0` for `b < 0`, times any constant. -/
theorem investSpecific_const_mul_exp_tendsto {C b : ℝ} (hb : b < 0) :
    Tendsto (fun T => C * Real.exp (b * T)) atTop (𝓝 0) := by
  have h : Tendsto (fun T => Real.exp (b * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hb)
  simpa using h.const_mul C

/-- A household certificate for exponential paths (Acemoglu, §8.2 applied in §§11.3–11.4). With
a constant interest rate `r`, CRRA marginal utility `u'(c) = c^{−θ}`, the Euler equation
`θg = r − ρ` and `g < r`, the plan `a(t) = a₀e^{gt}`, `c(t) = c₀e^{gt}` is optimal (catching-up,
against every plan with the no-Ponzi-game condition) for any wage path that makes its flow
budget hold. -/
theorem investSpecific_household_exp {ρ θ r g c0 a0 : ℝ} {u w : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hc0 : 0 < c0) (heuler : θ * g = r - ρ) (hgr : g < r)
    (hbudget : ∀ t, 0 ≤ t →
      g * (a0 * Real.exp (g * t)) = r * (a0 * Real.exp (g * t)) + w t - c0 * Real.exp (g * t)) :
    HouseholdOptimal ρ 0 u (fun _ => r) w a0 (fun s => a0 * Real.exp (g * s))
      (fun s => c0 * Real.exp (g * s)) := by
  have hexp : ∀ (b : ℝ) (C : ℝ) (t : ℝ), HasDerivAt (fun s => C * Real.exp (b * s))
      (b * (C * Real.exp (b * t))) t := fun b C t => by
    have := ((hasDerivAt_id' t).const_mul b).exp.const_mul C
    convert this using 1; ring
  have hμ : ∀ t, (c0 * Real.exp (g * t)) ^ (-θ) = c0 ^ (-θ) * Real.exp ((-θ * g) * t) := by
    intro t
    rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  refine (household_sufficiency (n := 0) (r := fun _ => r) (u' := fun y => y ^ (-θ))
    (μ := fun t => c0 ^ (-θ) * Real.exp ((-θ * g) * t)) continuous_const hconc hu
    (fun y hy => Real.rpow_pos_of_pos hy _) (by simp) (fun t _ => by positivity)
    (by fun_prop) (fun t ht => ?_) (fun t _ => (hμ t).symm) (fun t _ => ?_) ?_).2
  · convert hexp g a0 t using 1
    have := hbudget t ht
    linarith
  · convert hexp (-θ * g) (c0 ^ (-θ)) t using 1
    rw [← heuler]; ring
  · have e : ∀ T, Real.exp (-(ρ - 0) * T) * (c0 ^ (-θ) * Real.exp ((-θ * g) * T)) *
        (a0 * Real.exp (g * T)) = (c0 ^ (-θ) * a0) * Real.exp ((g - r) * T) := fun T => by
      have : Real.exp (-(ρ - 0) * T) * Real.exp ((-θ * g) * T) * Real.exp (g * T) =
          Real.exp ((g - r) * T) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        linear_combination (-T) * heuler
      rw [← this]; ring
    simp only [e]
    exact investSpecific_const_mul_exp_tendsto (by linarith)

end InvestSpecificHousehold

section InvestSpecificFirms

/-- Acemoglu, (11.33), MS p. 429: the BGP growth rate of capital,
`g_K* = (A − δ − ρ)/(1 − α(1 − θ))`. -/
noncomputable def investSpecificGK (A δ ρ α θ : ℝ) : ℝ := (A - δ - ρ) / (1 - α * (1 - θ))

/-- Acemoglu, Proposition 11.4, MS p. 429: the constant share of capital in the investment
sector, `κ = (g_K + δ)/A` (so that `K̇/K = Aκ − δ = g_K`). -/
noncomputable def investSpecificKappa (A δ ρ α θ : ℝ) : ℝ := (investSpecificGK A δ ρ α θ + δ) / A

/-- Acemoglu, (11.27), MS p. 426: consumption-sector output `B K_C^α L^{1−α}`. -/
noncomputable def investSpecificOutput (B α L KC : ℝ) : ℝ := B * KC ^ α * L ^ (1 - α)

/-- Acemoglu, (11.29), MS p. 427: the relative price of investment goods with `p_C = 1`,
`p_I = αB(L/K_C)^{1−α}/A`. -/
noncomputable def investSpecificPrice (A B α L KC : ℝ) : ℝ := α * B * (L / KC) ^ (1 - α) / A

/-- Acemoglu, MS p. 429: the wage with `p_C = 1`, `w = (1 − α)B(K_C/L)^α`. -/
noncomputable def investSpecificWage (B α L KC : ℝ) : ℝ := (1 - α) * B * (KC / L) ^ α

/-- The denominator of (11.33), `1 − α(1 − θ)`, is positive for `α ∈ (0, 1)`, `θ > 0`. -/
theorem investSpecific_denom_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) :
    0 < 1 - α * (1 - θ) := by nlinarith

/-- `(L/X)^{1−α} = L^{1−α}X^{α−1}` for `L, X > 0`. -/
theorem investSpecific_rpow_ratio {α L X : ℝ} (hL : 0 < L) (hX : 0 < X) :
    (L / X) ^ (1 - α) = L ^ (1 - α) * X ^ (α - 1) := by
  rw [Real.div_rpow hL.le hX.le, show α - 1 = -(1 - α) by ring, Real.rpow_neg hX.le]
  ring

/-- Acemoglu, MS p. 429: the wage is the labour share of consumption output per worker,
`w = (1 − α)C/L`. -/
theorem investSpecific_wage_eq {B α L X : ℝ} (hL : 0 < L) (hX : 0 ≤ X) :
    investSpecificWage B α L X = (1 - α) * investSpecificOutput B α L X / L := by
  unfold investSpecificWage investSpecificOutput
  rw [Real.div_rpow hX hL.le, Real.rpow_sub hL, Real.rpow_one]
  have : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  field_simp

/-- The value of the capital in the consumption sector at the price `p_I`:
`p_I K_C = αC/A`. -/
theorem investSpecific_price_mul {A B α L X : ℝ} (hL : 0 < L) (hX : 0 < X) :
    investSpecificPrice A B α L X * X = α * investSpecificOutput B α L X / A := by
  unfold investSpecificPrice investSpecificOutput
  rw [investSpecific_rpow_ratio hL hX, Real.rpow_sub_one hX.ne']
  field_simp

/-- Acemoglu, MS p. 427: the marginal product of capital in the consumption sector, valued at
`p_C`, is `p_C αB(L/K_C)^{1−α}`. -/
theorem investSpecific_mpk {B α L pC KC : ℝ} (hL : 0 < L) (hKC : 0 < KC) :
    HasDerivAt (fun x => pC * investSpecificOutput B α L x)
      (pC * α * B * (L / KC) ^ (1 - α)) KC := by
  have h := (((hasDerivAt_id KC).rpow_const (p := α) (Or.inl hKC.ne')).const_mul (pC * B)).mul_const
    (L ^ (1 - α))
  convert h using 1
  · funext x; simp only [investSpecificOutput, id]; ring
  · rw [investSpecific_rpow_ratio hL hKC]; simp only [id]; ring

/-- Acemoglu, MS p. 429: the marginal product of labour in the consumption sector, valued at
`p_C`, is `p_C w` with `w = (1 − α)B(K_C/L)^α`. -/
theorem investSpecific_mpl {B α L pC KC : ℝ} (hL : 0 < L) (hKC : 0 ≤ KC) :
    HasDerivAt (fun l => pC * investSpecificOutput B α l KC)
      (pC * investSpecificWage B α L KC) L := by
  have h := ((hasDerivAt_id L).rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul
    (pC * B * KC ^ α)
  convert h using 1
  · funext l; simp only [investSpecificOutput, id]; ring
  · simp only [investSpecificWage, id]
    rw [Real.div_rpow hKC hL.le, show 1 - α - 1 = -α by ring, Real.rpow_neg hL.le]
    ring

/-- Acemoglu, (11.29), MS p. 427: **return equalisation**. With prices `p_I`, `p_C > 0` and an
interior share `κ ∈ (0, 1)` of capital in the investment sector, `κ` maximises the value of
output `p_I A κK + p_C B((1 − κ)K)^α L^{1−α}` over `[0, 1]` iff
`p_I A = p_C αB(L/((1 − κ)K))^{1−α}`. -/
theorem equation_11_29 {A B α L K pI pC κ : ℝ} (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : 0 < L) (hK : 0 < K) (hpC : 0 < pC) (hκ : κ ∈ Ioo 0 1) :
    IsMaxOn (fun κ' => pI * A * (κ' * K) + pC * investSpecificOutput B α L ((1 - κ') * K))
        (Icc 0 1) κ ↔
      pI * A = pC * α * B * (L / ((1 - κ) * K)) ^ (1 - α) := by
  have hX : 0 < (1 - κ) * K := mul_pos (by linarith [hκ.2]) hK
  constructor
  · intro hmax
    have hloc := hmax.isLocalMax (Icc_mem_nhds hκ.1 hκ.2)
    have h1 : HasDerivAt (fun κ' => (1 - κ') * K) (-K) κ :=
      (((hasDerivAt_id' κ).const_sub 1).mul_const K).congr_deriv (by ring)
    have hd := ((hasDerivAt_id κ).mul_const K).const_mul (pI * A) |>.add
      ((investSpecific_mpk (B := B) (α := α) (pC := pC) hL hX).comp κ h1)
    have h0 := hloc.hasDerivAt_eq_zero hd
    simp only [one_mul] at h0
    have : K * (pI * A - pC * α * B * (L / ((1 - κ) * K)) ^ (1 - α)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hK.ne'
    · linarith
  · intro hfoc κ' hκ'
    rw [Set.mem_ofPred_eq]
    have hY : 0 ≤ (1 - κ') * K := mul_nonneg (by linarith [hκ'.2]) hK.le
    have htan := AKMM.Growth.istc_rpow_tangent hα0 hα1 hX hY
    have hc : 0 ≤ pC * B * L ^ (1 - α) := by positivity
    have hp : pC * α * B * (L / ((1 - κ) * K)) ^ (1 - α) =
        pC * B * L ^ (1 - α) * (α * ((1 - κ) * K) ^ (α - 1)) := by
      rw [investSpecific_rpow_ratio hL hX]; ring
    unfold investSpecificOutput
    have := mul_le_mul_of_nonneg_left htan hc
    rw [hfoc, hp]
    linarith

/-- Acemoglu, MS p. 428: along any path of `K_C`, the relative price `p_I = αB(L/K_C)^{1−α}/A`
grows at `−(1 − α)K̇_C/K_C`. -/
theorem investSpecific_price_growth {A B α L t x' : ℝ} {X : ℝ → ℝ} (hL : 0 < L) (hX : 0 < X t)
    (hd : HasDerivAt X x' t) :
    HasDerivAt (fun s => investSpecificPrice A B α L (X s))
      (-(1 - α) * (x' / X t) * investSpecificPrice A B α L (X t)) t := by
  have hq : L / X t ≠ 0 := (div_pos hL hX).ne'
  have h1 := ((((hasDerivAt_const t L).div hd hX.ne').rpow_const (p := 1 - α)
    (Or.inl hq)).const_mul (α * B)).div_const A
  refine h1.congr_deriv ?_
  have e : (L / X t) ^ (1 - α) = (L / X t) ^ (-α) * (L / X t) := by
    rw [show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add_one hq]
  simp only [investSpecificPrice, Pi.div_apply]
  rw [e, show (1 : ℝ) - α - 1 = -α by ring]
  have hXt := hX.ne'
  field_simp
  ring

/-- Acemoglu, MS p. 428: along any path of `K_C`, consumption `C = BK_C^αL^{1−α}` grows at
`αK̇_C/K_C`. -/
theorem investSpecific_output_growth {B α L t x' : ℝ} {X : ℝ → ℝ} (hX : 0 < X t)
    (hd : HasDerivAt X x' t) :
    HasDerivAt (fun s => investSpecificOutput B α L (X s))
      (α * (x' / X t) * investSpecificOutput B α L (X t)) t := by
  have h := ((hd.rpow_const (p := α) (Or.inl hX.ne')).const_mul B).mul_const (L ^ (1 - α))
  refine h.congr_deriv ?_
  simp only [investSpecificOutput]
  rw [Real.rpow_sub_one hX.ne']
  field_simp

/-- Acemoglu, MS p. 429: along any path of `K_C`, the wage `(1 − α)B(K_C/L)^α` grows at
`αK̇_C/K_C`. -/
theorem investSpecific_wage_growth {B α L t x' : ℝ} {X : ℝ → ℝ} (hL : 0 < L) (hX : 0 < X t)
    (hd : HasDerivAt X x' t) :
    HasDerivAt (fun s => investSpecificWage B α L (X s))
      (α * (x' / X t) * investSpecificWage B α L (X t)) t := by
  have hq : X t / L ≠ 0 := (div_pos hX hL).ne'
  have h := ((hd.div_const L).rpow_const (p := α) (Or.inl hq)).const_mul ((1 - α) * B)
  refine h.congr_deriv ?_
  simp only [investSpecificWage]
  rw [Real.rpow_sub_one hq]
  have hXt := hX.ne'
  have hL' := hL.ne'
  field_simp

/-- Acemoglu, (11.30), MS p. 428: with a constant share `κ < 1` and `K̇ = g_K K`, the relative
price of investment goods falls at `ṗ_I/p_I = −(1 − α)g_K`. -/
theorem equation_11_30 {A B α L κ gK t : ℝ} {K : ℝ → ℝ} (hL : 0 < L) (hκ : κ < 1)
    (hK : 0 < K t) (hd : HasDerivAt K (gK * K t) t) :
    HasDerivAt (fun s => investSpecificPrice A B α L ((1 - κ) * K s))
      (-(1 - α) * gK * investSpecificPrice A B α L ((1 - κ) * K t)) t := by
  have hX : 0 < (1 - κ) * K t := mul_pos (by linarith) hK
  have h := investSpecific_price_growth (A := A) (B := B) (α := α)
    (X := fun s => (1 - κ) * K s) hL hX (hd.const_mul (1 - κ))
  refine h.congr_deriv ?_
  have h1 : (1 : ℝ) - κ ≠ 0 := (by linarith : (0 : ℝ) < 1 - κ).ne'
  have h2 := hK.ne'
  field_simp

/-- Acemoglu, (11.31), MS p. 428: **the return in consumption units**. A household holding `k`
units of capital, earning `r_I` per unit (in currency) and saving `p_C(w − c)`, so that
`p_I k̇ = r_I k + p_C(w − c)`, has wealth `a = p_I k/p_C` in consumption units with
`ȧ = r_C a + w − c`, `r_C = r_I/p_I + ṗ_I/p_I − ṗ_C/p_C`. -/
theorem equation_11_31 {t rI w c pI' pC' : ℝ} {pI pC k : ℝ → ℝ} (hpI : 0 < pI t)
    (hpC : 0 < pC t) (hdpI : HasDerivAt pI pI' t) (hdpC : HasDerivAt pC pC' t)
    (hk : HasDerivAt k ((rI * k t + pC t * (w - c)) / pI t) t) :
    HasDerivAt (fun s => pI s * k s / pC s)
      ((rI / pI t + pI' / pI t - pC' / pC t) * (pI t * k t / pC t) + w - c) t := by
  have h := (hdpI.mul hk).div hdpC hpC.ne'
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  have := hpI.ne'
  have := hpC.ne'
  field_simp
  ring

/-- Acemoglu, MS p. 428: on the BGP, with `p_C = 1`, `r_I/p_I = A − δ` and (11.30), the
consumption-denominated return is `r_C = A − δ − (1 − α)g_K`. -/
theorem equation_11_31_bgp {A δ α gK rI pI pI' : ℝ} (hrI : rI / pI = A - δ)
    (h30 : pI' / pI = -(1 - α) * gK) :
    rI / pI + pI' / pI - 0 = A - δ - (1 - α) * gK := by
  rw [hrI, h30]; ring

/-- Acemoglu, (11.32), MS p. 428: the Euler equation `θg_C = r_C − ρ` with
`r_C = A − δ − (1 − α)g_K` gives `g_C = (A − δ − (1 − α)g_K − ρ)/θ`. -/
theorem equation_11_32 {A δ ρ θ α gK gC rC : ℝ} (hθ : 0 < θ) (heuler : θ * gC = rC - ρ)
    (hrC : rC = A - δ - (1 - α) * gK) :
    gC = (A - δ - (1 - α) * gK - ρ) / θ := by
  rw [eq_div_iff hθ.ne', ← hrC, ← heuler]; ring

/-- Acemoglu, (11.33)–(11.34), MS p. 429: `g_C = αg_K` (from (11.27) with constant `κ`) and the
Euler equation (11.32) give `g_K* = (A − δ − ρ)/(1 − α(1 − θ))` and `g_C* = αg_K*`. -/
theorem equation_11_33_34 {A δ ρ θ α gK gC : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hgC : gC = α * gK) (heuler : θ * gC = A - δ - (1 - α) * gK - ρ) :
    gK = investSpecificGK A δ ρ α θ ∧ gC = α * investSpecificGK A δ ρ α θ := by
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  have hgK : gK = investSpecificGK A δ ρ α θ := by
    unfold investSpecificGK
    rw [eq_div_iff hD.ne']
    rw [hgC] at heuler
    linarith
  exact ⟨hgK, by rw [hgC, hgK]⟩

/-- Acemoglu, §11.3, MS p. 428 (sharpened): the Euler equation holds at every date, and with
(11.27), (11.29) and (11.31) it forces `K̇_C/K_C = g_K*` at every date, not only on a BGP. -/
theorem investSpecific_euler_every_t {A B α L δ ρ θ t x' p' : ℝ} {X : ℝ → ℝ} (hA : 0 < A)
    (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hL : 0 < L) (hX : 0 < X t)
    (hd : HasDerivAt X x' t) (hp : HasDerivAt (fun s => investSpecificPrice A B α L (X s)) p' t)
    (heuler : HasDerivAt (fun s => investSpecificOutput B α L (X s))
      (investSpecificOutput B α L (X t) *
        ((A - δ + p' / investSpecificPrice A B α L (X t)) - ρ) / θ) t) :
    x' = investSpecificGK A δ ρ α θ * X t := by
  have hp' := hp.unique (investSpecific_price_growth (A := A) (B := B) (α := α) hL hX hd)
  have hP : 0 < investSpecificPrice A B α L (X t) := by
    unfold investSpecificPrice; positivity
  have hY : 0 < investSpecificOutput B α L (X t) := by
    unfold investSpecificOutput; positivity
  have hy := heuler.unique (investSpecific_output_growth (B := B) (α := α) (L := L) hX hd)
  rw [hp', mul_div_assoc, mul_div_cancel_right₀ _ hP.ne'] at hy
  have hg : θ * (α * (x' / X t)) = A - δ - (1 - α) * (x' / X t) - ρ := by
    field_simp at hy
    have hXt := hX.ne'
    field_simp
    linarith
  have := (equation_11_33_34 (gK := x' / X t) hα0 hα1 hθ rfl hg).1
  rw [← this]
  field_simp

end InvestSpecificFirms

section InvestSpecificProposition

/-- Consumption output along an exponential path of `K_C`: `C(X₀e^{gt}) = C(X₀)e^{αgt}`. -/
theorem investSpecific_output_exp {B α L X0 g t : ℝ} (hX0 : 0 ≤ X0) :
    investSpecificOutput B α L (X0 * Real.exp (g * t)) =
      investSpecificOutput B α L X0 * Real.exp (α * g * t) := by
  unfold investSpecificOutput
  rw [Real.mul_rpow hX0 (Real.exp_pos _).le, ← Real.exp_mul,
    show g * t * α = α * g * t by ring]
  ring

/-- The relative price along an exponential path of `K_C`:
`p_I(X₀e^{gt}) = p_I(X₀)e^{−(1−α)gt}`. -/
theorem investSpecific_price_exp {A B α L X0 g t : ℝ} (hL : 0 < L) (hX0 : 0 < X0) :
    investSpecificPrice A B α L (X0 * Real.exp (g * t)) =
      investSpecificPrice A B α L X0 * Real.exp (-(1 - α) * g * t) := by
  unfold investSpecificPrice
  have e : L / (X0 * Real.exp (g * t)) = (L / X0) * Real.exp (-g * t) := by
    rw [neg_mul, Real.exp_neg]; field_simp
  rw [e, Real.mul_rpow (div_pos hL hX0).le (Real.exp_pos _).le, ← Real.exp_mul,
    show -g * t * (1 - α) = -(1 - α) * g * t by ring]
  ring

/-- Acemoglu, Proposition 11.4, MS p. 429: under `α(1 − θ)(A − δ) < ρ` and `g_K* > −δ`, the
share `κ = (g_K* + δ)/A` lies in `(0, 1)`, `Aκ = g_K* + δ` and `A(1 − κ) = A − δ − g_K* > 0`. -/
theorem investSpecific_kappa_facts {A δ ρ α θ : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (hbound : α * (1 - θ) * (A - δ) < ρ) (hpos : -δ < investSpecificGK A δ ρ α θ) :
    investSpecificKappa A δ ρ α θ ∈ Ioo 0 1 ∧
      A * investSpecificKappa A δ ρ α θ = investSpecificGK A δ ρ α θ + δ ∧
      A * (1 - investSpecificKappa A δ ρ α θ) = A - δ - investSpecificGK A δ ρ α θ ∧
      0 < A - δ - investSpecificGK A δ ρ α θ := by
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  set g := investSpecificGK A δ ρ α θ with hg
  have hgD : g * (1 - α * (1 - θ)) = A - δ - ρ := by
    rw [hg]; unfold investSpecificGK; exact div_mul_cancel₀ _ hD.ne'
  have hm : 0 < A - δ - g := by
    have h : (A - δ - g) * (1 - α * (1 - θ)) = ρ - α * (1 - θ) * (A - δ) := by
      rw [sub_mul, hgD]; ring
    have : 0 < (A - δ - g) * (1 - α * (1 - θ)) := by rw [h]; linarith
    exact (pos_iff_pos_of_mul_pos this).mpr hD
  have hAκ : A * investSpecificKappa A δ ρ α θ = g + δ := by
    unfold investSpecificKappa; rw [← hg]; field_simp
  refine ⟨⟨?_, ?_⟩, hAκ, by linear_combination (-1 : ℝ) * hAκ, hm⟩
  · unfold investSpecificKappa; rw [← hg]; exact div_pos (by linarith) hA
  · unfold investSpecificKappa; rw [← hg, div_lt_one hA]; linarith

/-- Acemoglu, Proposition 11.4, MS p. 429, **corrected** (existence). Let `α ∈ (0, 1)`,
`A, B, θ, L, K(0) > 0`, `α(1 − θ)(A − δ) < ρ` (bounded utility; equivalently `κ < 1`) and
`g_K* > −δ` (`κ > 0`). The path `K(t) = K(0)e^{g_K* t}` with the constant share
`κ = (g_K* + δ)/A` from `t = 0`, `C = B((1 − κ)K)^αL^{1−α}`, `p_I` from (11.29) and
`w = (1 − α)B((1 − κ)K/L)^α` is an equilibrium with the consumption good the numeraire:
`K̇ = AκK − δK`; at every date `κ` maximises the value of output (return equalisation) and the
wage is the marginal product of labour; `ṗ_I/p_I = −(1 − α)g_K*` (11.30), so (11.31) gives
`r_C = A − δ − (1 − α)g_K*`; consumption and the wage grow at `αg_K*` (11.34); and the
household (per-capita wealth `p_I K/L`, consumption `C/L`) is optimal at the return `r_C` and
the wage path `w`, against every plan with the no-Ponzi-game condition. -/
theorem proposition_11_4 {A B α δ ρ θ L K0 : ℝ} {u : ℝ → ℝ} (hA : 0 < A) (hB : 0 < B)
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hL : 0 < L) (hK0 : 0 < K0)
    (hbound : α * (1 - θ) * (A - δ) < ρ) (hpos : -δ < investSpecificGK A δ ρ α θ)
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y) :
    let gK := investSpecificGK A δ ρ α θ
    let κ := investSpecificKappa A δ ρ α θ
    let K := fun t => K0 * Real.exp (gK * t)
    let C := fun t => investSpecificOutput B α L ((1 - κ) * K t)
    let pI := fun t => investSpecificPrice A B α L ((1 - κ) * K t)
    let w := fun t => investSpecificWage B α L ((1 - κ) * K t)
    κ ∈ Ioo 0 1 ∧ (∀ t, HasDerivAt K (A * (κ * K t) - δ * K t) t) ∧
      (∀ t, IsMaxOn (fun κ' => pI t * A * (κ' * K t) +
        1 * investSpecificOutput B α L ((1 - κ') * K t)) (Icc 0 1) κ) ∧
      (∀ t, HasDerivAt (fun l => 1 * investSpecificOutput B α l ((1 - κ) * K t)) (1 * w t) L) ∧
      (∀ t, HasDerivAt pI (-(1 - α) * gK * pI t) t) ∧
      (∀ t, HasDerivAt C (α * gK * C t) t) ∧ (∀ t, HasDerivAt w (α * gK * w t) t) ∧
      HouseholdOptimal ρ 0 u (fun _ => A - δ - (1 - α) * gK) w (pI 0 * K 0 / L)
        (fun t => pI t * K t / L) (fun t => C t / L) := by
  intro gK κ K C pI w
  obtain ⟨hκ, hAκ, hA1κ, hm⟩ : κ ∈ Ioo 0 1 ∧ A * κ = gK + δ ∧ A * (1 - κ) = A - δ - gK ∧
      0 < A - δ - gK := investSpecific_kappa_facts hA hα0 hα1 hθ hbound hpos
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  have hgD : gK * (1 - α * (1 - θ)) = A - δ - ρ := by
    simp only [gK]; unfold investSpecificGK; exact div_mul_cancel₀ _ hD.ne'
  have h1κ : 0 < 1 - κ := by linarith [hκ.2]
  have hKd : ∀ t, HasDerivAt K (gK * K t) t := fun t =>
    (((hasDerivAt_id' t).const_mul gK).exp.const_mul K0).congr_deriv (by simp only [K]; ring)
  have hKpos : ∀ t, 0 < K t := fun t => mul_pos hK0 (Real.exp_pos _)
  have hX : ∀ t, 0 < (1 - κ) * K t := fun t => mul_pos h1κ (hKpos t)
  have hXd : ∀ t, HasDerivAt (fun s => (1 - κ) * K s) ((1 - κ) * (gK * K t)) t :=
    fun t => (hKd t).const_mul (1 - κ)
  have hratio : ∀ t, (1 - κ) * (gK * K t) / ((1 - κ) * K t) = gK := fun t => by
    have := (hKpos t).ne'; have := h1κ.ne'; field_simp
  refine ⟨hκ, fun t => (hKd t).congr_deriv (by linear_combination (-(K t)) * hAκ),
    fun t => (equation_11_29 hB hα0 hα1 hL (hKpos t) one_pos hκ).mpr ?_,
    fun t => investSpecific_mpl (pC := 1) hL (hX t).le,
    fun t => equation_11_30 hL hκ.2 (hKpos t) (hKd t),
    fun t => ?_, fun t => ?_, ?_⟩
  · change investSpecificPrice A B α L ((1 - κ) * K t) * A = _
    unfold investSpecificPrice
    rw [div_mul_cancel₀ _ hA.ne', one_mul]
  · have h := investSpecific_output_growth (B := B) (α := α) (L := L)
      (X := fun s => (1 - κ) * K s) (hX t) (hXd t)
    rw [hratio t] at h
    exact h
  · have h := investSpecific_wage_growth (B := B) (α := α)
      (X := fun s => (1 - κ) * K s) hL (hX t) (hXd t)
    rw [hratio t] at h
    exact h
  · set Y0 := investSpecificOutput B α L ((1 - κ) * K0)
    have hC : ∀ t, C t = Y0 * Real.exp ((α * gK) * t) := fun t => by
      simp only [C, K]
      rw [show (1 - κ) * (K0 * Real.exp (gK * t)) = ((1 - κ) * K0) * Real.exp (gK * t) by ring,
        investSpecific_output_exp (mul_pos h1κ hK0).le]
    have hC0 : C 0 = Y0 := by rw [hC 0]; simp
    have hpK : ∀ t, pI t * K t = α * C t / (A * (1 - κ)) := fun t => by
      have h : pI t * ((1 - κ) * K t) = α * C t / A := investSpecific_price_mul hL (hX t)
      have := h1κ.ne'; have := hA.ne'
      calc pI t * K t = pI t * ((1 - κ) * K t) / (1 - κ) := by field_simp
        _ = α * C t / (A * (1 - κ)) := by rw [h]; field_simp
    have hw : ∀ t, w t = (1 - α) * C t / L := fun t => investSpecific_wage_eq hL (hX t).le
    have ha : (fun t => pI t * K t / L) =
        fun s => (pI 0 * K 0 / L) * Real.exp ((α * gK) * s) := by
      funext s
      rw [hpK s, hpK 0, hC s, hC0]
      ring
    have hc : (fun t => C t / L) = fun s => (C 0 / L) * Real.exp ((α * gK) * s) := by
      funext s
      rw [hC s, hC0]
      ring
    have hY0 : 0 < Y0 := by
      simp only [Y0, investSpecificOutput]
      exact mul_pos (mul_pos hB (Real.rpow_pos_of_pos (mul_pos h1κ hK0) α))
        (Real.rpow_pos_of_pos hL _)
    have ha0 : (pI 0 * K 0 / L) * (A * (1 - κ)) = α * (C 0 / L) := by
      rw [hpK 0]
      have := hA.ne'; have := h1κ.ne'; have := hL.ne'
      field_simp
    rw [ha, hc]
    refine investSpecific_household_exp hconc hu (by rw [hC0]; exact div_pos hY0 hL)
      (by linear_combination hgD) (by linarith) (fun t _ => ?_)
    rw [hw t, hC t, hC0]
    set E := Real.exp ((α * gK) * t)
    linear_combination (pI 0 * K 0 / L * E) * hA1κ - E * ha0 - (α * E / L) * hC0

/-- Acemoglu, Proposition 11.4 and MS p. 429 ("no transitional dynamics"), **uniqueness** among
paths satisfying the household's first-order conditions. Let `K_C = X > 0` and
`K̇ = (A − δ)K − AX` (that is, `K̇ = AκK − δK` with `X = (1 − κ)K`), let `p_I` be given by
(11.29) and let the Euler equation `Ċ/C = (r_C − ρ)/θ` hold at every date with
`r_C = A − δ + ṗ_I/p_I` (11.31). If the transversality condition `e^{−ρT}u'(c)a → 0` holds for
`c = C/L` and `a = p_I K/L`, then `K(t) = K(0)e^{g_K* t}` and `κ(t) = κ` for all `t ≥ 0`. -/
theorem proposition_11_4_unique {A B α δ ρ θ L : ℝ} {K X X' p' : ℝ → ℝ} (hA : 0 < A)
    (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (hL : 0 < L)
    (hbound : α * (1 - θ) * (A - δ) < ρ)
    (hX : ∀ t, 0 ≤ t → 0 < X t) (hXd : ∀ t, 0 ≤ t → HasDerivAt X (X' t) t)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K ((A - δ) * K t - A * X t) t)
    (hp : ∀ t, 0 ≤ t → HasDerivAt (fun s => investSpecificPrice A B α L (X s)) (p' t) t)
    (heuler : ∀ t, 0 ≤ t → HasDerivAt (fun s => investSpecificOutput B α L (X s))
      (investSpecificOutput B α L (X t) *
        ((A - δ + p' t / investSpecificPrice A B α L (X t)) - ρ) / θ) t)
    (htvc : Tendsto (fun T => Real.exp (-ρ * T) * (investSpecificOutput B α L (X T) / L) ^ (-θ) *
      (investSpecificPrice A B α L (X T) * K T / L)) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → K t = K 0 * Real.exp (investSpecificGK A δ ρ α θ * t) ∧
      X t = (1 - investSpecificKappa A δ ρ α θ) * K t := by
  set g := investSpecificGK A δ ρ α θ with hg
  have hD := investSpecific_denom_pos hα0 hα1 hθ
  have hgD : g * (1 - α * (1 - θ)) = A - δ - ρ := by
    rw [hg]; unfold investSpecificGK; exact div_mul_cancel₀ _ hD.ne'
  have hX'eq : ∀ t, 0 ≤ t → X' t = g * X t := fun t ht =>
    investSpecific_euler_every_t hA hB hα0 hα1 hθ hL (hX t ht) (hXd t ht) (hp t ht) (heuler t ht)
  have hXexp : ∀ t, 0 ≤ t → X t = Real.exp (g * t) * X 0 := fun t ht =>
    SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt rfl
      (fun s hs => (hXd s hs).congr_deriv (hX'eq s hs)) ht
  have hX0 : 0 < X 0 := hX 0 le_rfl
  have hakG : AKMM.Growth.akG A δ ρ (1 - α * (1 - θ)) = g := rfl
  have hK' : ∀ t, 0 ≤ t → HasDerivAt K ((A - δ) * K t -
      Real.exp ((0 + AKMM.Growth.akG A δ ρ (1 - α * (1 - θ))) * t) * (A * X 0)) t :=
    fun t ht => (hK t ht).congr_deriv (by rw [hXexp t ht, hakG, zero_add]; ring)
  have hbound' : A - δ - ρ < (1 - α * (1 - θ)) * (A - δ - 0) := by nlinarith
  set Q := investSpecificOutput B α L (X 0) / L
  set P := investSpecificPrice A B α L (X 0)
  have hQ : 0 < Q := by
    simp only [Q, investSpecificOutput]
    exact div_pos (mul_pos (mul_pos hB (Real.rpow_pos_of_pos hX0 α))
      (Real.rpow_pos_of_pos hL _)) hL
  have hP : 0 < P := by simp only [P, investSpecificPrice]; positivity
  set M := Q ^ (-θ) * (P / L)
  have hM : 0 < M := by positivity
  have hform : ∀ T, 0 ≤ T → Real.exp (-ρ * T) * (investSpecificOutput B α L (X T) / L) ^ (-θ) *
      (investSpecificPrice A B α L (X T) * K T / L) =
      M * (Real.exp (-(A - δ) * T) * K T) := fun T hT => by
    rw [hXexp T hT, mul_comm (Real.exp (g * T)), investSpecific_output_exp hX0.le,
      investSpecific_price_exp hL hX0,
      show investSpecificOutput B α L (X 0) * Real.exp (α * g * T) / L =
        Q * Real.exp (α * g * T) by simp only [Q]; ring,
      Real.mul_rpow hQ.le (Real.exp_pos _).le, ← Real.exp_mul]
    have e : Real.exp (-ρ * T) * Real.exp (α * g * T * -θ) * Real.exp (-(1 - α) * g * T) =
        Real.exp (-(A - δ) * T) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linear_combination (-T) * hgD
    rw [← e]
    simp only [M]
    ring
  have htvc' : Tendsto (fun T => (A * X 0) ^ (-(1 - α * (1 - θ))) *
      Real.exp (-(A - δ) * T) * K T) atTop (𝓝 0) := by
    have h := htvc.const_mul ((A * X 0) ^ (-(1 - α * (1 - θ))) / M)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [hform T hT]
    field_simp
  obtain ⟨hc0K, hKt⟩ := AKMM.Growth.ak_footnote_24_unique (n := 0) hD (mul_pos hA hX0)
    hbound' hK' htvc'
  rw [hakG] at hc0K hKt
  intro t ht
  have hKt' : K t = K 0 * Real.exp (g * t) := by rw [hKt t ht, zero_add]
  refine ⟨hKt', ?_⟩
  rw [hXexp t ht, hKt']
  unfold investSpecificKappa
  rw [← hg]
  have := hA.ne'
  field_simp
  linear_combination hc0K

/-- Acemoglu, Proposition 11.4, MS p. 429, **as printed** (no bound on `ρ`): the claim that
capital grows at (11.33) from any `K(0)` fails. With `A = 1`, `δ = 0`, `ρ = 2/5`, `α = 1/2`,
`θ = 1/10` (so `A − δ − ρ > 0`, but `α(1 − θ)(A − δ) ≥ ρ`), `g_K* = 12/11`, while
`K̇/K = Aκ − δ` for a share `κ ∈ [0, 1]`: no feasible allocation grows at `g_K*`. -/
theorem proposition_11_4_printed_false :
    0 < (1 : ℝ) - 0 - 2 / 5 ∧
      ¬ ∃ κ ∈ Icc (0 : ℝ) 1, 1 * κ - 0 = investSpecificGK 1 0 (2 / 5) (1 / 2) (1 / 10) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨κ, ⟨_, h1⟩, h⟩
  unfold investSpecificGK at h
  norm_num at h
  linarith

/-- Acemoglu, MS p. 429: **continuous capital deepening**. If `K` grows at `g_K` and `C` at
`αg_K`, then `K/C` grows at `(1 − α)g_K`. -/
theorem investSpecific_capital_deepening {α gK t : ℝ} {K C : ℝ → ℝ} (hC : C t ≠ 0)
    (hK : HasDerivAt K (gK * K t) t) (hCd : HasDerivAt C (α * gK * C t) t) :
    HasDerivAt (fun s => K s / C s) ((1 - α) * gK * (K t / C t)) t :=
  (hK.div hCd hC).congr_deriv (by field_simp)

/-- Acemoglu, MS p. 429: a lower discount rate raises the equilibrium growth rate: `g_K*` is
strictly decreasing in `ρ`. -/
theorem investSpecific_growth_anti_rho {A δ α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) :
    StrictAnti (fun ρ => investSpecificGK A δ ρ α θ) := by
  intro ρ₁ ρ₂ h
  unfold investSpecificGK
  exact div_lt_div_of_pos_right (by linarith) (investSpecific_denom_pos hα0 hα1 hθ)

end InvestSpecificProposition

end Acemoglu.EndogenousGrowth
