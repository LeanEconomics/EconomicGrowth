import AKMMGrowth.QualityPlanner
import MWGMarketPower.Bertrand
import AKMMGrowth.ISTCBGP
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.StrongLaw
import AcemogluNeoclassicalGrowth.Household
import AKMMGrowth.QualityLadders
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import AKMMGrowth.RomerPlanner
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Order.MonotoneConvergence
import MWGMarketPower.BertrandCosts
import LeanEconomics.FixedPoint.Kakutani
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The baseline quality-ladder model: technology, prices and research incentives

Acemoglu, *Introduction to Modern Economic Growth*, §14.1.1–14.1.2 (MS pp. 506–511), and
Exercises 14.1, 14.2 and 14.7 (MS pp. 555–556). Machine lines `ν ∈ [0, 1]` have qualities on a
ladder `q = λ^n q(0)` (14.2); output is `Y = (1−β)⁻¹(∫ q x^{1−β})L^β` (14.3); machines of quality
`q` cost `ψq`, with `ψ = 1 − β`. The static block reuses AKMM's quality-ladder chapter (AKMM
writes `φ` for `β` and has a productivity `A`, here `A = 1`).

* (14.2): one innovation moves a line one rung up the ladder (`equation_14_2`).
* (14.3): the Dixit–Stiglitz form of output (`equation_14_3`).
* (14.4): the final-good producer's first-order condition and the iso-elastic demand
  (`equation_14_4`, `qualityLadder_final_good_deriv`), from AKMM `eq_13_63`.
* (14.6)–(14.7) and the profit `π = βqL`: the monopolist's quantity, price and profit
  (`equation_14_6_7`), from AKMM `eq_13_65`.
* (14.8)–(14.11): output, machine spending and the wage, and the resource constraint in the
  form `C + Z = κQ` (`equation_14_8`, `equation_14_10`, `equation_14_11`,
  `qualityLadder_resource_iff`).
* Exercise 14.7: the drastic-innovation condition (14.5) is exactly the condition under which the
  monopoly price undercuts the previous vintage sold at marginal cost (in quality-adjusted
  units), and then the monopoly price is the best feasible price (`exercise_14_7`), from AKMM
  `eq_13_A_26`, `eq_13_64`, `eq_13_A_27`.
* Free entry (14.13) and Exercise 14.1 (1), Arrow's replacement effect: when entrants are
  indifferent, any incumbent R&D loses money (`qualityLadder_free_entry_foc`, `exercise_14_1_1`),
  from AKMM `quality_research_foc`, `quality_arrow_replacement`.
* Exercise 14.1 (2), **false as printed**: with an R&D advantage `φ`, the incumbent does no R&D iff
  `φ ≤ λ/(λ−1)` (`exercise_14_1_2`); for larger `φ` it does (`exercise_14_1_2_printed_false`).
* Exercise 14.2: with a copying cost `ε > 0` and Bertrand competition after copying, copying
  earns `−ε < 0` (`exercise_14_2`), from MWG `proposition_12_C_1`.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology MeasureTheory

section QualityLadderStatic

/-- Acemoglu, (14.2), MS p. 506: **the quality ladder**. With `q(n) = λ^n q(0)`, each innovation
multiplies quality by `λ`, and with `λ > 1`, `q(0) > 0` quality rises strictly with every rung. -/
theorem equation_14_2 {lam q0 : ℝ} (hlam : 1 < lam) (hq0 : 0 < q0) (n : ℕ) :
    lam ^ (n + 1) * q0 = lam * (lam ^ n * q0) ∧ lam ^ n * q0 < lam ^ (n + 1) * q0 := by
  refine ⟨by ring, ?_⟩
  have h : 0 < lam ^ n * q0 := by positivity
  rw [pow_succ]
  nlinarith

/-- Acemoglu, (14.3), MS p. 507: **the Dixit–Stiglitz form**. With `ε_β = 1/β`, the exponent
`(ε_β − 1)/ε_β` is `1 − β`, and for `S = ∫ q x^{1−β} ≥ 0`,
`X̃^{1−β} = (S^{ε_β/(ε_β−1)})^{1−β} = S`, so `Y = (1−β)⁻¹X̃^{1−β}L^β` is (14.3). -/
theorem equation_14_3 {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hS : 0 ≤ S) :
    (1 / β - 1) / (1 / β) = 1 - β ∧
      (S ^ ((1 / β) / (1 / β - 1))) ^ (1 - β) = S := by
  have h1β : 0 < 1 - β := by linarith
  have e : (1 / β) / (1 / β - 1) = 1 / (1 - β) := by field_simp
  refine ⟨by field_simp, ?_⟩
  rw [e, ← Real.rpow_mul hS, one_div_mul_cancel h1β.ne', Real.rpow_one]

/-- Acemoglu, (14.3)–(14.4), MS p. 508: the final-good producer's revenue from `x > 0` units of
a machine of quality `q` at price `p` is `(1−β)⁻¹qx^{1−β}L^β − px`; its derivative in `x` is
`qx^{−β}L^β − p`. -/
theorem qualityLadder_final_good_deriv {β q L p x : ℝ} (hβ1 : β < 1) (hx : 0 < x) :
    HasDerivAt (fun y => 1 / (1 - β) * q * y ^ (1 - β) * L ^ β - p * y)
      (q * x ^ (-β) * L ^ β - p) x := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hx.ne')).const_mul
    (1 / (1 - β) * q)).mul_const (L ^ β)
  have h2 := h.sub ((hasDerivAt_id' x).const_mul p)
  convert h2 using 1
  rw [show 1 - β - 1 = -β by ring]
  field_simp

/-- Acemoglu, (14.4), MS p. 508: **machine demand**. For `x, p, q, L > 0`, the first-order
condition `qx^{−β}L^β = p` holds iff `x = (q/p)^{1/β}L` (AKMM `eq_13_63` with `A = 1`). -/
theorem equation_14_4 {β q p L x : ℝ} (hβ0 : 0 < β) (hq : 0 < q) (hp : 0 < p) (hL : 0 < L)
    (hx : 0 < x) : q * x ^ (-β) * L ^ β = p ↔ x = (q / p) ^ (1 / β) * L := by
  have h := AKMM.Growth.eq_13_63 (A := 1) hβ0 one_pos hq hp hL hx
  rw [one_mul, one_mul] at h
  rw [← h]
  constructor <;> intro h' <;> linarith [h']

/-- With `A = 1`, `ψ = 1 − β`, AKMM's monopoly quantity `X^{1/β}L` is `L`. -/
theorem qualityLadder_xmon {β L : ℝ} (hβ1 : β < 1) :
    AKMM.Growth.romerXMon 1 β (1 - β) L = L := by
  have h1β : (1 - β) ≠ 0 := by linarith
  unfold AKMM.Growth.romerXMon AKMM.Growth.romerX
  rw [one_mul, div_self h1β, Real.one_rpow, one_mul]

/-- With `A = 1`, `ψ = 1 − β`, AKMM's profit per unit of quality `π̄` is `βL`. -/
theorem qualityLadder_pibar {β L : ℝ} (hβ1 : β < 1) :
    AKMM.Growth.qlPiBar 1 β (1 - β) L = β * L := by
  have h1β : (1 - β) ≠ 0 := by linarith
  unfold AKMM.Growth.qlPiBar AKMM.Growth.romerX
  rw [one_mul, div_self h1β, Real.one_rpow]
  ring

/-- Acemoglu, (14.6)–(14.7) and the profit formula, MS p. 509: **the monopolist**. With
`ψ = 1 − β`, the holder of the best machine of quality `q > 0` maximises
`qL^βx^{1−β} − (1−β)qx` over `x ≥ 0` at `x = L` (14.7); the price is `p^x = q` (14.6), and flow
profit is `π = βqL` (AKMM `eq_13_65`). -/
theorem equation_14_6_7 {β q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q) (hL : 0 < L)
    (hx : 0 ≤ x) :
    q * L ^ β * x ^ (1 - β) - (1 - β) * q * x ≤ q * L ^ β * L ^ (1 - β) - (1 - β) * q * L ∧
      q * L ^ β * L ^ (-β) = q ∧
      q * L - (1 - β) * q * L = β * q * L := by
  have h1β : 0 < 1 - β := by linarith
  have h := AKMM.Growth.eq_13_65 (A := 1) one_pos hβ0 hβ1 h1β hq hL hx
  rw [qualityLadder_xmon hβ1, qualityLadder_pibar hβ1, one_mul] at h
  refine ⟨h.1, ?_, by ring⟩
  rw [h.2.1]
  field_simp

/-- Acemoglu, (14.8)–(14.9), MS p. 509: **output**. With `x(ν) = L` on every line,
`(1−β)⁻¹(∫_0^1 q(ν)x(ν)^{1−β}dν)L^β = QL/(1−β)` with `Q = ∫_0^1 q`. -/
theorem equation_14_8 {β L : ℝ} (hL : 0 < L) (q : ℝ → ℝ) :
    1 / (1 - β) * (∫ ν in (0 : ℝ)..1, q ν * L ^ (1 - β)) * L ^ β =
      (∫ ν in (0 : ℝ)..1, q ν) * L / (1 - β) := by
  rw [intervalIntegral.integral_mul_const]
  have : L ^ (1 - β) * L ^ β = L := by
    rw [← Real.rpow_add hL, show 1 - β + β = 1 by ring, Real.rpow_one]
  calc 1 / (1 - β) * ((∫ ν in (0 : ℝ)..1, q ν) * L ^ (1 - β)) * L ^ β
      = (∫ ν in (0 : ℝ)..1, q ν) * (L ^ (1 - β) * L ^ β) / (1 - β) := by ring
    _ = _ := by rw [this]

/-- Acemoglu, (14.10), MS p. 510: **machine spending** `X = ∫ψq x = (1−β)QL` at `x = L`. -/
theorem equation_14_10 (β L : ℝ) (q : ℝ → ℝ) :
    ∫ ν in (0 : ℝ)..1, (1 - β) * q ν * L = (1 - β) * (∫ ν in (0 : ℝ)..1, q ν) * L := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- Acemoglu, (14.11), MS p. 510: **the wage**. The marginal product of labour in
`Y = (1−β)⁻¹L^β S`, at `S = ∫ q x^{1−β} = QL^{1−β}` (every `x = L`), is `w = βQ/(1−β)`
(AKMM `eq_13_62` with `A = 1`). -/
theorem equation_14_11 {β Q L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun l => 1 / (1 - β) * l ^ β * (Q * L ^ (1 - β))) (β / (1 - β) * Q) L := by
  have h := AKMM.Growth.eq_13_62 (A := 1) (φ := β) (S := Q * L ^ (1 - β)) hL
  convert h using 1
  have : L ^ β * L ^ (1 - β) = L := by
    rw [← Real.rpow_add hL, show β + (1 - β) = 1 by ring, Real.rpow_one]
  field_simp
  rw [mul_assoc (β * Q) (L ^ β), this]

/-- Net output per unit of quality, `κ = L/(1−β) − (1−β)L = β(2−β)L/(1−β)`. -/
noncomputable def qualityLadder_kappa (β L : ℝ) : ℝ := β * (2 - β) * L / (1 - β)

/-- Acemoglu, (14.1), (14.8), (14.10), MS pp. 506–510: the resource constraint
`C + X + Z = Y` with `X = (1−β)QL` and `Y = QL/(1−β)` is `C + Z = κQ`. -/
theorem qualityLadder_resource_iff {β L Q C Z : ℝ} (hβ1 : β < 1) :
    C + (1 - β) * Q * L + Z = Q * L / (1 - β) ↔ C + Z = qualityLadder_kappa β L * Q := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have e : qualityLadder_kappa β L * Q = Q * L / (1 - β) - (1 - β) * Q * L := by
    unfold qualityLadder_kappa; field_simp; ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- The flow profit per unit of quality is below net output per unit of quality: `βL < κ`. -/
theorem qualityLadder_profit_lt_kappa {β L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) :
    β * L < qualityLadder_kappa β L := by
  have h1β : 0 < 1 - β := by linarith
  unfold qualityLadder_kappa
  rw [lt_div_iff₀ h1β]
  nlinarith [mul_pos hβ0 hL]

/-- Acemoglu, Exercise 14.7, MS p. 556: **the drastic-innovation condition**. Let the innovator
of quality `q = λq'` charge the monopoly price `ψq/(1−β)` and the previous vintage `q'` sell at
marginal cost `ψq'`. Since `qx^{1−β} = (q^{1/(1−β)}x)^{1−β}`, the two vintages are perfect
substitutes in quality-adjusted units, priced `p/q^{1/(1−β)}`. The innovator's machine is (weakly)
cheaper in those units iff (14.5) `λ ≥ (1/(1−β))^{(1−β)/β}` (AKMM `eq_13_A_26`, `eq_13_64`);
and the profit at markup `μ`, `∝ (μ−1)μ^{−1/β}`, is maximised over `[1, ∞)` at the monopoly markup
`1/(1−β)` (AKMM `eq_13_A_27`), so under (14.5) the innovator sets the unconstrained monopoly
price. -/
theorem exercise_14_7 {β ψ lam q' : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hψ : 0 < ψ) (hlam : 0 < lam)
    (hq' : 0 < q') :
    (ψ * (lam * q') / (1 - β) / (lam * q') ^ (1 / (1 - β)) ≤ ψ * q' / q' ^ (1 / (1 - β)) ↔
      (1 / (1 - β)) ^ ((1 - β) / β) ≤ lam) ∧
      ∀ μ, 1 ≤ μ → AKMM.Growth.qlMarkupProfit β μ ≤ AKMM.Growth.qlMarkupProfit β (1 / (1 - β)) := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, fun μ hμ => ?_⟩
  · rw [AKMM.Growth.eq_13_A_26 hβ1 hψ hlam hq', ← AKMM.Growth.eq_13_64 hβ0 hβ1 hlam]
    have e : ψ * (lam * q') / (1 - β) / (ψ * (lam * q')) = 1 / (1 - β) := by
      have : 0 < ψ * (lam * q') := by positivity
      field_simp
    rw [e]
  · have hm := AKMM.Growth.eq_13_A_27 hβ0 hβ1
    have h1 : (1 : ℝ) ≤ 1 / (1 - β) := by rw [le_div_iff₀ h1β]; linarith
    rcases le_total μ (1 / (1 - β)) with h | h
    · exact hm.1.monotoneOn ⟨hμ, h⟩ ⟨h1, le_rfl⟩ h
    · exact hm.2.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

/-- Acemoglu, (14.13), MS p. 510: **free entry**. Research spending `Z ≥ 0` on a line of current
quality `q` yields an innovation at rate `ηZ/q`, worth `V(λq) = λV` when `V` is linear in quality.
The objective `(ηZ/q)λV − Z` has a positive optimum iff `ηλV/q = 1`, i.e. `ηV(q) = q/λ`
(AKMM `quality_research_foc`). -/
theorem qualityLadder_free_entry_foc {η lam V q Z : ℝ} (hZ : 0 < Z) :
    (∀ Z', 0 ≤ Z' → η * Z' / q * lam * V - Z' ≤ η * Z / q * lam * V - Z) ↔
      η / q * lam * V = 1 :=
  AKMM.Growth.quality_research_foc hZ

/-- Acemoglu, Exercise 14.1 (1), MS p. 555: **Arrow's replacement effect**. When entrants are
indifferent (`ηλV/q = 1`, `V > 0`), an incumbent improving its own machine gains only
`V(λq) − V(q) = (λ−1)V`, so every positive R&D level `Z` gives the incumbent a strictly negative
return `(ηZ/q)(λ−1)V − Z < 0`: all R&D is done by entrants (AKMM `quality_arrow_replacement`). -/
theorem exercise_14_1_1 {η lam V q : ℝ} (hη : 0 < η) (hq : 0 < q) (hV : 0 < V)
    (hfoc : η / q * lam * V = 1) :
    ∀ Z, 0 < Z → η * Z / q * (lam - 1) * V - Z < 0 :=
  (AKMM.Growth.quality_arrow_replacement hη hq hV hfoc).2

/-- Acemoglu, Exercise 14.1 (2), MS p. 555, **corrected**: an incumbent whose R&D succeeds at rate
`φη/q` (`φ > 0`), facing entrants' free entry `ηλV/q = 1`, earns
`(φηZ/q)(λ−1)V − Z = Z(φ(λ−1)/λ − 1)`. Zero R&D is optimal iff `φ ≤ λ/(λ−1)`; for
`φ > λ/(λ−1)` every `Z > 0` is strictly profitable. -/
theorem exercise_14_1_2 {η lam V q φ : ℝ} (hlam : 1 < lam) (hfoc : η / q * lam * V = 1) :
    ((∀ Z, 0 ≤ Z → φ * η * Z / q * (lam - 1) * V - Z ≤ 0) ↔ φ ≤ lam / (lam - 1)) ∧
      (lam / (lam - 1) < φ → ∀ Z, 0 < Z → 0 < φ * η * Z / q * (lam - 1) * V - Z) := by
  have hl : 0 < lam - 1 := by linarith
  have hl0 : 0 < lam := by linarith
  have key : ∀ Z, φ * η * Z / q * (lam - 1) * V - Z = Z * (φ * (lam - 1) / lam - 1) := by
    intro Z
    have hV : η / q * V = 1 / lam := by
      rw [eq_div_iff hl0.ne', ← hfoc]
      ring
    have : φ * η * Z / q * (lam - 1) * V = φ * Z * (lam - 1) * (η / q * V) := by ring
    rw [this, hV]
    field_simp
  have hiff : φ * (lam - 1) / lam - 1 ≤ 0 ↔ φ ≤ lam / (lam - 1) := by
    rw [sub_nonpos, div_le_one hl0, le_div_iff₀ hl]
  refine ⟨⟨fun h => ?_, fun h Z hZ => ?_⟩, fun h Z hZ => ?_⟩
  · have h1 := h 1 zero_le_one
    rw [key, one_mul] at h1
    exact hiff.mp h1
  · rw [key]
    exact mul_nonpos_of_nonneg_of_nonpos hZ (hiff.mpr h)
  · rw [key]
    refine mul_pos hZ ?_
    by_contra hc
    exact absurd (hiff.mp (not_lt.mp hc)) (not_le.mpr h)

/-- Acemoglu, Exercise 14.1 (2), MS p. 555, **as printed is false**: "for any value of `φ` the
incumbent chooses zero R&D". With `λ = 2`, `η = q = 1`, `V = 1/2` (so `ηλV/q = 1`) and `φ = 3`,
R&D `Z = 1` earns the incumbent `3·(1/2) − 1 = 1/2 > 0`. -/
theorem exercise_14_1_2_printed_false :
    ¬ ∀ φ : ℝ, 0 < φ → ∀ Z : ℝ, 0 ≤ Z →
      φ * 1 * Z / 1 * ((2 : ℝ) - 1) * (1 / 2) - Z ≤ 0 := by
  intro h
  have := h 3 (by norm_num) 1 zero_le_one
  norm_num at this

/-- Acemoglu, Exercise 14.2, MS p. 555: **no copying with a copying cost**. Suppose a copier who
pays `ε > 0` obtains the innovator's technology (marginal cost `c > 0`) and the two then compete in
prices (Bertrand) for a demand `x` with `x(c) > 0`. Every Nash equilibrium of the price game has
both prices at `c` (MWG `proposition_12_C_1`), so the copier's profit is `0` and copying earns
`−ε < 0`: nobody copies, and the innovator keeps its monopoly as under a perpetual patent. -/
theorem exercise_14_2 {x : ℝ → ℝ} {pbar c ε : ℝ} (hx : MWG.MarketPower.IsBertrandDemand x pbar)
    (hc : 0 < c) (hxc : 0 < x c) (hε : 0 < ε) (p : Fin 2 → ℝ)
    (hne : MWG.SimultaneousMoveGames.IsNashEquilibrium
      (MWG.MarketPower.bertrandGame (Fin 2) x c) p) :
    MWG.MarketPower.bertrandProfit x c p 1 - ε < 0 := by
  have hp := (MWG.MarketPower.proposition_12_C_1 hx hc hxc).2 p hne
  have h0 : MWG.MarketPower.bertrandProfit x c p 1 = 0 := by
    unfold MWG.MarketPower.bertrandProfit
    rw [hp]
    simp
  rw [h0]
  linarith

end QualityLadderStatic

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The value of a monopolist under creative destruction, and aggregate quality

Acemoglu, §14.1.2–14.1.3 (MS pp. 510–512): the HJB equation (14.12) with replacement hazard
`z`, the free-entry consequences (14.16)–(14.18), the Euler equation (14.19), and the law of
motion of average quality (14.20).

**Values with a hazard.** The value of the leader of a line is the present value of its profit
flow discounted at `r + z`: `V(t) = ∫_t^∞ e^{−∫_t^s (r+z)} π(s) ds` (`qualityLadder_pv`), the
expected value when the probability of not yet being replaced is `e^{−∫_t^s z}`
(`qualityLadder_survival`, `qualityLadder_hazard_discount`). For continuous, time-varying `r` and
`z` this value solves (14.12) `rV − V̇ = π − zV` (`equation_14_12`), is nonnegative
(`qualityLadder_value_nonneg`), and conversely every solution of (14.12) with no bubble is the
present value (`qualityLadder_pv_of_hjb`); the proofs use the integrating factor
`e^{−∫_0 (r+z)}`.

**Free entry.** Binding free entry gives `V = q/(λη)` (14.16) and then, by (14.12), `r + z = ληβL`
on every line, so the replacement rate is common to all lines (`equation_14_16`,
`qualityLadder_common_rate`). With constant rates, the no-bubble value is (14.17)
`V = βqL/(r* + z*)` (AKMM `quality_value`), and together they give (14.18) (`equation_14_17`,
`equation_14_18`). The Euler equation on a balanced path gives (14.19) (`equation_14_19`).

**Aggregate quality (programme decision 6).** The book's "`Q` is nonstochastic" is an exact law
of large numbers over a continuum of independently innovating lines, which is not available in
Mathlib. We formalise `Q` as the *expected* quality of one line: if the number of innovations by
`t` is Poisson with mean `∫_0^t z` (Mathlib's `poissonMeasure`), then
`E[q(t)] = q(0)e^{(λ−1)∫_0^t z}` (`qualityLadder_expected_quality`, via AKMM
`quality_single_ladder`), which solves `Q̇ = (λ−1)zQ`, and on a balanced path `g = (λ−1)z*`
(14.20) (`equation_14_20`). The exact-LLN claim for a continuum is the Prop
`qualityLadder_ExactLLN`, with a proved (deterministic) instance
(`qualityLadder_exactLLN_deterministic`); for countably many i.i.d. lines the strong law of large
numbers holds and the average quality converges almost surely to `q(0)e^{(λ−1)m}`
(`qualityLadder_lines_strong_law`, from Mathlib's `strong_law_ae`). The continuum version is
deferred.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory ProbabilityTheory

section QualityLadderValue

/-- Acemoglu, (14.12), MS p. 510: the truncated present value
`∫_t^T exp(−∫_t^s d) π(s) ds` of a flow `π` at the effective discount rate `d`; for the leader
of a line, `d = r + z` (interest plus replacement hazard). -/
noncomputable def qualityLadder_pv (d prof : ℝ → ℝ) (t T : ℝ) : ℝ :=
  ∫ s in t..T, Real.exp (-∫ τ in t..s, d τ) * prof s

/-- The cumulative integral `D(u) = ∫_0^u d` has derivative `d u`. -/
theorem qualityLadder_cum_hasDerivAt {d : ℝ → ℝ} (hd : Continuous d) (u : ℝ) :
    HasDerivAt (fun x => ∫ τ in (0 : ℝ)..x, d τ) (d u) u :=
  (hd.integral_hasStrictDerivAt 0 u).hasDerivAt

/-- `∫_t^s d = D(s) − D(t)`. -/
theorem qualityLadder_integral_split {d : ℝ → ℝ} (hd : Continuous d) (t s : ℝ) :
    ∫ τ in t..s, d τ = (∫ τ in (0 : ℝ)..s, d τ) - ∫ τ in (0 : ℝ)..t, d τ :=
  (intervalIntegral.integral_interval_sub_left (hd.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _)).symm

/-- The discounted integrand `e^{−D(s)}π(s)` is continuous. -/
theorem qualityLadder_disc_continuous {d prof : ℝ → ℝ} (hd : Continuous d)
    (hprof : Continuous prof) :
    Continuous fun s => Real.exp (-∫ τ in (0 : ℝ)..s, d τ) * prof s := by
  have hD : Continuous fun x => ∫ τ in (0 : ℝ)..x, d τ :=
    continuous_iff_continuousAt.mpr fun u => (qualityLadder_cum_hasDerivAt hd u).continuousAt
  exact (hD.neg.rexp).mul hprof

/-- The present value through the integrating factor:
`∫_t^T e^{−∫_t^s d}π = e^{D(t)}(F(T) − F(t))` with `F = ∫_0 e^{−D}π`. -/
theorem qualityLadder_pv_eq {d prof : ℝ → ℝ} (hd : Continuous d)
    (hprof : Continuous prof) (t T : ℝ) :
    qualityLadder_pv d prof t T = Real.exp (∫ τ in (0 : ℝ)..t, d τ) *
      ((∫ s in (0 : ℝ)..T, Real.exp (-∫ τ in (0 : ℝ)..s, d τ) * prof s) -
        ∫ s in (0 : ℝ)..t, Real.exp (-∫ τ in (0 : ℝ)..s, d τ) * prof s) := by
  unfold qualityLadder_pv
  have hc := qualityLadder_disc_continuous hd hprof
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [qualityLadder_integral_split hd t s, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- If `V(t)` is the present value for every `t ≥ 0`, then
`V(t) = e^{D(t)}(V(0) − ∫_0^t e^{−D}π)` for `t ≥ 0`. -/
theorem qualityLadder_value_formula {d prof V : ℝ → ℝ} (hd : Continuous d) (hprof : Continuous prof)
    (hV : ∀ t, 0 ≤ t → Tendsto (qualityLadder_pv d prof t) atTop (𝓝 (V t))) {t : ℝ} (ht : 0 ≤ t) :
    V t = Real.exp (∫ τ in (0 : ℝ)..t, d τ) *
      (V 0 - ∫ s in (0 : ℝ)..t, Real.exp (-∫ τ in (0 : ℝ)..s, d τ) * prof s) := by
  set F := fun u => ∫ s in (0 : ℝ)..u, Real.exp (-∫ τ in (0 : ℝ)..s, d τ) * prof s
  have hF : Tendsto F atTop (𝓝 (V 0)) := by
    refine (hV 0 le_rfl).congr fun T => ?_
    rw [qualityLadder_pv_eq hd hprof]
    simp only [intervalIntegral.integral_same, Real.exp_zero, sub_zero, one_mul, F]
  have h1 : Tendsto (qualityLadder_pv d prof t) atTop
      (𝓝 (Real.exp (∫ τ in (0 : ℝ)..t, d τ) * (V 0 - F t))) := by
    refine ((hF.sub_const (F t)).const_mul (Real.exp (∫ τ in (0 : ℝ)..t, d τ))).congr
      fun T => ?_
    rw [qualityLadder_pv_eq hd hprof]
  exact tendsto_nhds_unique (hV t ht) h1

/-- Acemoglu, (14.12), MS p. 510, with time-varying continuous `r` and `z`: **the HJB equation
with creative destruction**. If `V(t)` is the present value of the continuous profit flow `π`
discounted at `r + z`, for every `t ≥ 0`, then `r(t)V(t) − V̇(t) = π(t) − z(t)V(t)` (the
derivative from the right at `t = 0`, two-sided for `t > 0`). -/
theorem equation_14_12 {r z prof V : ℝ → ℝ} (hr : Continuous r) (hz : Continuous z)
    (hprof : Continuous prof)
    (hV : ∀ t, 0 ≤ t → Tendsto (qualityLadder_pv (fun s => r s + z s) prof t) atTop (𝓝 (V t)))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt V ((r t + z t) * V t - prof t) (Ici t) t ∧
      (0 < t → HasDerivAt V ((r t + z t) * V t - prof t) t) := by
  set d := fun s => r s + z s with hddef
  have hd : Continuous d := hr.add hz
  set D := fun x => ∫ τ in (0 : ℝ)..x, d τ
  set F := fun u => ∫ s in (0 : ℝ)..u, Real.exp (-D s) * prof s
  set W := fun u => Real.exp (D u) * (V 0 - F u)
  have hW : HasDerivAt W (d t * W t - prof t) t := by
    have hDd := qualityLadder_cum_hasDerivAt hd t
    have hFd : HasDerivAt F (Real.exp (-D t) * prof t) t :=
      ((qualityLadder_disc_continuous hd hprof).integral_hasStrictDerivAt 0 t).hasDerivAt
    have h := hDd.exp.mul (hFd.const_sub (V 0))
    convert h using 1
    simp only [W]
    rw [show Real.exp (D t) * -(Real.exp (-D t) * prof t) =
      -(Real.exp (D t) * Real.exp (-D t)) * prof t by ring, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
    ring
  have hVW : ∀ u, 0 ≤ u → V u = W u := fun u hu => qualityLadder_value_formula hd hprof hV hu
  refine ⟨?_, fun htp => ?_⟩
  · rw [hVW t ht]
    exact hW.hasDerivWithinAt.congr_of_mem (fun u hu => hVW u (ht.trans hu))
      (Set.mem_Ici.mpr le_rfl)
  · have hev : V =ᶠ[𝓝 t] W := by
      filter_upwards [lt_mem_nhds htp] with u hu using hVW u hu.le
    rw [hVW t ht]
    exact hW.congr_of_eventuallyEq hev

/-- Acemoglu, (14.12), MS p. 510, the same equation in the book's arrangement
`rV − V̇ = π − zV`. -/
theorem equation_14_12_book {r z prof V : ℝ → ℝ} {t Vdot : ℝ}
    (h : Vdot = (r t + z t) * V t - prof t) : r t * V t - Vdot = prof t - z t * V t := by
  rw [h]; ring

/-- With `π ≥ 0`, the present value is nonnegative. -/
theorem qualityLadder_value_nonneg {d prof V : ℝ → ℝ} (hprof0 : ∀ s, 0 ≤ prof s)
    (hV : ∀ t, 0 ≤ t → Tendsto (qualityLadder_pv d prof t) atTop (𝓝 (V t))) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ V t := by
  refine ge_of_tendsto (hV t ht) ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  exact intervalIntegral.integral_nonneg hT fun s _ => mul_nonneg (Real.exp_pos _).le (hprof0 s)

/-- Acemoglu, (14.12), MS p. 510: **the converse of the HJB equation**. If `V` solves
`V̇ = dV − π` on `[0, ∞)` and has no bubble, `exp(−∫_t^T d)V(T) → 0` for each `t ≥ 0`, then
`V(t)` is the present value of `π` discounted at `d`. -/
theorem qualityLadder_pv_of_hjb {d prof V : ℝ → ℝ} (hd : Continuous d) (hprof : Continuous prof)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (d t * V t - prof t) t)
    (hnb : ∀ t, 0 ≤ t → Tendsto (fun T => Real.exp (-∫ τ in t..T, d τ) * V T) atTop (𝓝 0))
    {t : ℝ} (ht : 0 ≤ t) : Tendsto (qualityLadder_pv d prof t) atTop (𝓝 (V t)) := by
  have key : ∀ T, t ≤ T →
      qualityLadder_pv d prof t T = V t - Real.exp (-∫ τ in t..T, d τ) * V T := by
    intro T hT
    have hG : ∀ s ∈ uIcc t T, HasDerivAt (fun x => -(Real.exp (-∫ τ in t..x, d τ) * V x))
        (Real.exp (-∫ τ in t..s, d τ) * prof s) s := by
      intro s hs
      rw [uIcc_of_le hT] at hs
      have hI : HasDerivAt (fun x => ∫ τ in t..x, d τ) (d s) s :=
        (hd.integral_hasStrictDerivAt t s).hasDerivAt
      have h := (hI.neg.exp.mul (hV s (ht.trans hs.1))).neg
      convert h using 1
      simp only [Pi.neg_apply]
      ring
    have hcont : Continuous fun s => Real.exp (-∫ τ in t..s, d τ) * prof s := by
      have : Continuous fun x => ∫ τ in t..x, d τ :=
        continuous_iff_continuousAt.mpr fun u =>
          (hd.integral_hasStrictDerivAt t u).hasDerivAt.continuousAt
      exact this.neg.rexp.mul hprof
    unfold qualityLadder_pv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable _ _)]
    simp
    ring
  have h := (hnb t ht).const_sub (V t)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop t] with T hT using (key T hT).symm

/-- Acemoglu, MS p. 510: **survival**. The probability that the leader at `t` has not been
replaced by `s`, `S(s) = e^{−∫_t^s z}`, solves the hazard equation `Ṡ = −zS` with `S(t) = 1`. -/
theorem qualityLadder_survival {z : ℝ → ℝ} (hz : Continuous z) (t s : ℝ) :
    HasDerivAt (fun x => Real.exp (-∫ τ in t..x, z τ)) (-z s * Real.exp (-∫ τ in t..s, z τ)) s ∧
      Real.exp (-∫ τ in t..t, z τ) = 1 := by
  refine ⟨?_, by simp⟩
  have h := ((hz.integral_hasStrictDerivAt t s).hasDerivAt.neg).exp
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- Acemoglu, MS p. 510: **the hazard enters as a discount**. The expected discounted profit at
`s`, `e^{−∫_t^s r}·e^{−∫_t^s z}·π(s)` (interest discount times survival probability), equals the
integrand `e^{−∫_t^s (r+z)}π(s)` of `qualityLadder_pv`. -/
theorem qualityLadder_hazard_discount {r z : ℝ → ℝ} (hr : Continuous r) (hz : Continuous z)
    (prof t s : ℝ) :
    Real.exp (-∫ τ in t..s, r τ) * Real.exp (-∫ τ in t..s, z τ) * prof =
      Real.exp (-∫ τ in t..s, (r τ + z τ)) * prof := by
  rw [intervalIntegral.integral_add (hr.intervalIntegrable _ _) (hz.intervalIntegrable _ _),
    ← Real.exp_add]
  ring_nf

/-- Acemoglu, (14.16), MS p. 512: **binding free entry fixes the value**. If
`ηV = λ⁻¹q` (14.13) with `η > 0`, then `V = q/(λη)`; it is constant while the incumbent's
quality `q` is unchanged, so `V̇ = 0`. -/
theorem equation_14_16 {η lam q V : ℝ} (hη : 0 < η) (hlam : 0 < lam) (h : η * V = lam⁻¹ * q) :
    V = q / (lam * η) := by
  field_simp
  field_simp at h
  linarith

/-- Acemoglu, MS p. 512: **a common replacement rate**. On a line of quality `q > 0` whose value
solves (14.12) with profit `βqL`, if free entry binds from `t` on, `V(s) = q/(λη)` for `s ≥ t`,
then `r(t) + z(t) = ληβL`: the replacement rate `z(t) = ληβL − r(t)` does not depend on the line
or its quality. -/
theorem qualityLadder_common_rate {η lam β L q t : ℝ} {r z V : ℝ → ℝ} (hη : 0 < η)
    (hlam : 0 < lam) (hq : 0 < q)
    (hV : HasDerivWithinAt V ((r t + z t) * V t - β * q * L) (Ici t) t)
    (hfe : ∀ s, t ≤ s → V s = q / (lam * η)) :
    r t + z t = lam * η * β * L := by
  have hc : HasDerivWithinAt V 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (q / (lam * η))).congr_of_mem
      (fun y hy => hfe y hy) (Set.mem_Ici.mpr le_rfl)
  have h := (uniqueDiffWithinAt_Ici t).eq_deriv _ hV hc
  rw [hfe t le_rfl] at h
  field_simp at h
  have hq' : q ≠ 0 := hq.ne'
  have : q * (r t + z t) = q * (lam * η * β * L) := by linarith
  exact mul_left_cancel₀ hq' this

/-- Acemoglu, (14.17), MS p. 512: **the value on a balanced path**. With constant `r*` and `z*`
(`r* + z* > 0`), the solution of (14.12) with profit `βqL` and no bubble is
`V = βqL/(r* + z*)` (AKMM `quality_value`). -/
theorem equation_14_17 {rs zs β q L : ℝ} {V : ℝ → ℝ} (hrz : 0 < rs + zs)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V ((rs + zs) * V t - β * q * L) t)
    (hnb : Tendsto (fun T => Real.exp (-(rs + zs) * T) * V T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → V t = β * q * L / (rs + zs) :=
  AKMM.Growth.quality_value hrz hV hnb

/-- Acemoglu, (14.18), MS p. 512: combining (14.16) and (14.17), `r* + z* = ληβL`. -/
theorem equation_14_18 {rs zs β q L η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hq : 0 < q)
    (hrz : 0 < rs + zs) (h : β * q * L / (rs + zs) = q / (lam * η)) :
    rs + zs = lam * η * β * L := by
  field_simp at h
  linarith

/-- Acemoglu, (14.14) and (14.19), MS pp. 511–512: **the Euler equation on a balanced path**. If
consumption `C(t) = C₀e^{gt}` (`C₀ > 0`) satisfies `Ċ = C(r − ρ)/θ` at some `t` with a constant
interest rate `r*`, then `r* = θg + ρ`. -/
theorem equation_14_19 {C0 g rs ρ θ t : ℝ} (hC0 : 0 < C0) (hθ : 0 < θ)
    (h : HasDerivAt (fun s => C0 * Real.exp (g * s))
      (C0 * Real.exp (g * t) * ((rs - ρ) / θ)) t) : rs = θ * g + ρ := by
  have h2 : HasDerivAt (fun s => C0 * Real.exp (g * s)) (C0 * Real.exp (g * t) * g) t := by
    have := (((hasDerivAt_id' t).const_mul g).exp).const_mul C0
    convert this using 1; ring
  have e := h.unique h2
  have hpos : 0 < C0 * Real.exp (g * t) := by positivity
  have : (rs - ρ) / θ = g := mul_left_cancel₀ hpos.ne' e
  field_simp at this
  linarith

/-- Acemoglu, MS p. 512: **expected quality of one line**. If the number of innovations on a line
is Poisson with mean `m ≥ 0` (Mathlib's `poissonMeasure`), the expected quality is
`E[q(0)λ^N] = q(0)e^{(λ−1)m}` (AKMM `quality_single_ladder`). -/
theorem qualityLadder_expected_quality (m : NNReal) (q0 lam : ℝ) :
    ∫ n, q0 * lam ^ n ∂(poissonMeasure m) = q0 * Real.exp ((lam - 1) * m) := by
  rw [integral_poissonMeasure]
  have h := (AKMM.Growth.quality_single_ladder (z := (m : ℝ)) (lam := lam) (q0 := q0)
    (t := 1)).1
  simp only [mul_one] at h
  rw [← h]
  simp only [smul_eq_mul]

/-- Acemoglu, (14.20), MS p. 512: **the law of motion of (expected) quality**. If innovations on
a line arrive with continuous intensity `z ≥ 0`, so that the number by `t ≥ 0` is Poisson with
mean `∫_0^t z`, then the expected quality is `Q(t) = Q(0)e^{(λ−1)∫_0^t z}`, which satisfies
`Q̇ = (λ−1)zQ`; with a constant rate `z*` it grows at `g* = (λ−1)z*`. -/
theorem equation_14_20 {z : ℝ → ℝ} (hz : Continuous z) (hz0 : ∀ s, 0 ≤ s → 0 ≤ z s)
    (Q0 lam : ℝ) :
    (∀ t, 0 ≤ t → ∫ n, Q0 * lam ^ n ∂(poissonMeasure (∫ s in (0 : ℝ)..t, z s).toNNReal) =
      Q0 * Real.exp ((lam - 1) * ∫ s in (0 : ℝ)..t, z s)) ∧
    (∀ t, HasDerivAt (fun u => Q0 * Real.exp ((lam - 1) * ∫ s in (0 : ℝ)..u, z s))
      ((lam - 1) * z t * (Q0 * Real.exp ((lam - 1) * ∫ s in (0 : ℝ)..t, z s))) t) ∧
    (∀ zs t : ℝ, Q0 * Real.exp ((lam - 1) * ∫ _ in (0 : ℝ)..t, zs) =
      Q0 * Real.exp ((lam - 1) * zs * t)) := by
  refine ⟨fun t ht => ?_, fun t => ?_, fun zs t => ?_⟩
  · rw [qualityLadder_expected_quality, Real.coe_toNNReal _
      (intervalIntegral.integral_nonneg ht fun s hs => hz0 s hs.1)]
  · have h := (((qualityLadder_cum_hasDerivAt hz t).const_mul (lam - 1)).exp).const_mul Q0
    convert h using 1
    ring
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring_nf

/-- Acemoglu, MS p. 511, the claim "`Q` is nonstochastic" as a proposition: for a family of line
qualities `q(ν, ω)`, `ν ∈ [0, 1]`, on a probability space, average quality `∫_0^1 q(ν, ω)dν` equals
its expectation for almost every `ω` (an exact law of large numbers over the continuum of lines,
not available in Mathlib: deferred). -/
def qualityLadder_ExactLLN {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ → Ω → ℝ) :
    Prop :=
  ∀ᵐ ω ∂P, ∫ ν in (0 : ℝ)..1, q ν ω = ∫ ν in (0 : ℝ)..1, ∫ ω', q ν ω' ∂P

/-- A proved instance of `qualityLadder_ExactLLN`: when line qualities are deterministic (for
example with no research, `z ≡ 0`, so `N ≡ 0`), average quality is nonstochastic. -/
theorem qualityLadder_exactLLN_deterministic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : ℝ → ℝ) : qualityLadder_ExactLLN P (fun ν _ => f ν) := by
  refine Filter.Eventually.of_forall fun ω => ?_
  simp

/-- Acemoglu, MS p. 511, **countably many lines**: if lines `i = 0, 1, …` have pairwise
independent innovation counts `N_i`, each Poisson with mean `m`, and `λ > 0`, then the average
quality of the first `n` lines, `(1/n)∑_{i<n} q(0)λ^{N_i}`, converges almost surely to the
expected quality `q(0)e^{(λ−1)m}` (Mathlib's strong law `strong_law_ae`). -/
theorem qualityLadder_lines_strong_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam) (q0 : ℝ) (m : NNReal) (N : ℕ → Ω → ℕ)
    (hN : ∀ i, Measurable (N i)) (hlaw : ∀ i, P.map (N i) = poissonMeasure m)
    (hind : Pairwise fun i j => IndepFun (N i) (N j) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, q0 * lam ^ (N i ω))
      atTop (𝓝 (q0 * Real.exp ((lam - 1) * m))) := by
  set f : ℕ → ℝ := fun n => q0 * lam ^ n with hfdef
  have hf : Measurable f := measurable_of_countable f
  set X : ℕ → Ω → ℝ := fun i ω => f (N i ω) with hXdef
  have hfint : Integrable f (poissonMeasure m) := by
    rw [integrable_poissonMeasure_iff]
    have hs := (Real.summable_pow_div_factorial (lam * m)).mul_left (Real.exp (-m) * |q0|)
    refine hs.congr fun n => ?_
    simp only [hfdef, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hlam, mul_pow]
    ring
  have hint : Integrable (X 0) P := by
    have h := (integrable_map_measure (μ := P) (f := N 0) hf.aestronglyMeasurable
      (hN 0).aemeasurable).mp (by rw [hlaw 0]; exact hfint)
    exact h
  have hid : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    (IdentDistrib.mk (hN i).aemeasurable (hN 0).aemeasurable (by rw [hlaw i, hlaw 0])).comp hf
  have hindX : Pairwise (Function.onFun (fun a b => IndepFun a b P) X) :=
    fun i j hij => (hind hij).comp hf hf
  have hlim := strong_law_ae X hint hindX hid
  have hE : ∫ ω, X 0 ω ∂P = q0 * Real.exp ((lam - 1) * m) := by
    have : ∫ ω, X 0 ω ∂P = ∫ n, f n ∂(P.map (N 0)) :=
      (integral_map (hN 0).aemeasurable hf.aestronglyMeasurable).symm
    rw [this, hlaw 0]
    exact qualityLadder_expected_quality m q0 lam
  rw [hE] at hlim
  filter_upwards [hlim] with ω hω
  simpa [smul_eq_mul, hXdef, hfdef] using hω

end QualityLadderValue

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The baseline quality-ladder model: equilibrium, balanced growth, no transitional dynamics

Acemoglu, §14.1.2–14.1.3 (MS pp. 510–513), Propositions 14.1–14.2 and Exercises 14.3–14.4
(MS pp. 555–556).

**The equilibrium** (`QualityLadderEquilibrium`) is stated per unit of quality, with the static
allocation (14.6)–(14.11) substituted: `Q` (average quality), `C`, the common replacement rate
`z` (continuous; the R&D spending is `Z = zQ/η`), the interest rate `r` (continuous) and the
value per unit of quality `v = V/q`. On `[0, ∞)`: `Q̇ = (λ−1)zQ` (14.20); `z ≥ 0`; the resource
constraint (14.1) as `C + zQ/η = κQ` (`qualityLadder_resource_iff`); the Euler equation (14.14)
with `C > 0`; the value is the present value of the profit flow `βL` discounted at `r + z`
(14.12); free entry (14.13) `ληv ≤ 1` with complementary slackness; the TVC (14.15)
`e^{−∫r}·vQ → 0`.

* **Free entry binds at every date** when `ρ < ληβL` (`qualityLadder_free_entry_binds`): where
  `ληv < 1` there is no research, so `C = κQ` is locally constant and `r = ρ`
  (`qualityLadder_rate_no_entry`), and then `v̇ = ρv − βL` drives `v` below zero (a barrier
  argument, as in our Chapter 13 proof). Then `r + z = ληβL` (14.18) at every date
  (`qualityLadder_rate_of_entry`).
* **No transitional dynamics**: with `r + z = ληβL`, the ratio `w = Q/C` solves the *linear*
  equation `ẇ = B c*(w − 1/c*)` with `B c* > 0`. If `w(0) < 1/c*`, `w` turns negative; if
  `w(0) > 1/c*`, `∫ C/Q` stays bounded and the market value `e^{−∫r}Q/(λη)` stays bounded away
  from `0`, against the TVC. Hence `w ≡ 1/c*` (`qualityLadder_path_of_entry`).
* The balanced path is an equilibrium (`qualityLadder_bgp_equilibrium`).
* Proposition 14.1 (`proposition_14_1`), Proposition 14.2 (`proposition_14_2`), (14.21)
  (`equation_14_21`), Exercise 14.3 (household optimality via Chapter 8's
  `household_sufficiency`, and the TVC criterion, `exercise_14_3`, `qualityLadder_tvc_iff`),
  Exercise 14.4 (`exercise_14_4`).
* **(14.22) is sufficient, not necessary**: the TVC holds iff `(1−θ)(λ−1)ηβL < ρ`, which the
  printed `(1−θ)ληβL < ρ` implies (`equation_14_22_sufficient`); at `β = θ = 1/2`, `λ = 2`,
  `η = L = 1`, `ρ = 3/10` the printed condition fails while the equilibrium exists
  (`equation_14_22_not_necessary`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory

section QualityLadderEquilibrium

/-- Acemoglu, §14.1.2, MS pp. 510–511: **an equilibrium of the baseline quality-ladder model**,
per unit of quality (see the module docstring for the conditions). -/
structure QualityLadderEquilibrium (β lam η L ρ θ Q0 : ℝ) (Q C z r v : ℝ → ℝ) : Prop where
  init : Q 0 = Q0
  r_cont : Continuous r
  z_cont : Continuous z
  qdot : ∀ t, 0 ≤ t → HasDerivAt Q ((lam - 1) * z t * Q t) t
  z_nonneg : ∀ t, 0 ≤ t → 0 ≤ z t
  resource : ∀ t, 0 ≤ t → C t + z t * Q t / η = qualityLadder_kappa β L * Q t
  c_pos : ∀ t, 0 ≤ t → 0 < C t
  euler : ∀ t, 0 ≤ t → HasDerivAt C (C t * ((r t - ρ) / θ)) t
  value : ∀ t, 0 ≤ t →
    Tendsto (qualityLadder_pv (fun s => r s + z s) (fun _ => β * L) t) atTop (𝓝 (v t))
  free_entry : ∀ t, 0 ≤ t → lam * η * v t ≤ 1
  slack : ∀ t, 0 ≤ t → (lam * η * v t - 1) * z t = 0
  tvc : Tendsto (fun t => Real.exp (-∫ s in (0 : ℝ)..t, r s) * (Q t * v t)) atTop (𝓝 0)

/-- Acemoglu, (14.21), MS p. 513: the BGP growth rate `g* = (ληβL − ρ)/(θ + (λ−1)⁻¹)`. -/
noncomputable def qualityLadder_g (β lam η L ρ θ : ℝ) : ℝ :=
  (lam * η * β * L - ρ) / (θ + 1 / (lam - 1))

/-- Acemoglu, Proposition 14.1, MS p. 513: the BGP rate of innovation `z* = g*/(λ−1)`. -/
noncomputable def qualityLadder_z (β lam η L ρ θ : ℝ) : ℝ :=
  qualityLadder_g β lam η L ρ θ / (lam - 1)

/-- Acemoglu, (14.19), MS p. 512: the BGP interest rate `r* = θg* + ρ`. -/
noncomputable def qualityLadder_r (β lam η L ρ θ : ℝ) : ℝ := θ * qualityLadder_g β lam η L ρ θ + ρ

/-- The BGP consumption–quality ratio `c* = κ − z*/η`. -/
noncomputable def qualityLadder_c (β lam η L ρ θ : ℝ) : ℝ :=
  qualityLadder_kappa β L - qualityLadder_z β lam η L ρ θ / η

/-- The identities of the balanced path: `((λ−1)θ + 1)z* = ληβL − ρ`, `g* = (λ−1)z*` and
`r* + z* = ληβL`. -/
theorem qualityLadder_bgp_identities {β lam η L ρ θ : ℝ} (hlam : 1 < lam) (hθ : 0 < θ) :
    ((lam - 1) * θ + 1) * qualityLadder_z β lam η L ρ θ = lam * η * β * L - ρ ∧
      qualityLadder_g β lam η L ρ θ = (lam - 1) * qualityLadder_z β lam η L ρ θ ∧
      qualityLadder_r β lam η L ρ θ + qualityLadder_z β lam η L ρ θ = lam * η * β * L := by
  have hl : 0 < lam - 1 := by linarith
  have hd : 0 < θ + 1 / (lam - 1) := by positivity
  have h1 : ((lam - 1) * θ + 1) * qualityLadder_z β lam η L ρ θ = lam * η * β * L - ρ := by
    unfold qualityLadder_z qualityLadder_g
    field_simp
  have h2 : qualityLadder_g β lam η L ρ θ = (lam - 1) * qualityLadder_z β lam η L ρ θ := by
    unfold qualityLadder_z; field_simp
  refine ⟨h1, h2, ?_⟩
  unfold qualityLadder_r
  rw [h2]
  linarith

/-- Acemoglu, (14.18)–(14.21), MS pp. 512–513: if `r* + z* = ληβL`, `r* = θg* + ρ` and
`g* = (λ−1)z*`, then `g*` is (14.21) and `z* = g*/(λ−1)` (AKMM `eq_13_66`). -/
theorem equation_14_21 {β lam η L ρ θ rs zs gs : ℝ} (hlam : 1 < lam) (hθ : 0 < θ)
    (h18 : rs + zs = lam * η * (β * L)) (h19 : rs = θ * gs + ρ) (h20 : gs = (lam - 1) * zs) :
    gs = qualityLadder_g β lam η L ρ θ ∧ zs = qualityLadder_z β lam η L ρ θ ∧
      rs = qualityLadder_r β lam η L ρ θ := by
  have h := AKMM.Growth.eq_13_66 hlam hθ h18 h19 h20
  have hg : gs = qualityLadder_g β lam η L ρ θ := by
    rw [h.1]; unfold qualityLadder_g; ring_nf
  have hl : (lam - 1) ≠ 0 := by linarith
  refine ⟨hg, ?_, by rw [h19, hg]; rfl⟩
  unfold qualityLadder_z
  rw [← hg, h20]
  field_simp

/-- The TVC on the balanced path: `g* < r*` iff `(1−θ)(λ−1)ηβL < ρ`. -/
theorem qualityLadder_tvc_iff {β lam η L ρ θ : ℝ} (hlam : 1 < lam) (hθ : 0 < θ) :
    qualityLadder_g β lam η L ρ θ < qualityLadder_r β lam η L ρ θ ↔
      (1 - θ) * (lam - 1) * (η * β * L) < ρ := by
  obtain ⟨h1, h2, -⟩ := qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  have hl : 0 < lam - 1 := by linarith
  set zs := qualityLadder_z β lam η L ρ θ
  have hD : 0 < (lam - 1) * θ + 1 := by positivity
  unfold qualityLadder_r
  rw [h2]
  constructor
  · intro h
    have : (1 - θ) * (lam - 1) * zs < ρ := by linarith
    have e : (1 - θ) * (lam - 1) * (((lam - 1) * θ + 1) * zs) <
        ρ * ((lam - 1) * θ + 1) := by nlinarith
    rw [h1] at e
    nlinarith
  · intro h
    have e : (1 - θ) * (lam - 1) * (lam * η * β * L - ρ) < ρ * ((lam - 1) * θ + 1) := by
      nlinarith
    rw [← h1] at e
    have : (1 - θ) * (lam - 1) * zs < ρ := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith

/-- Acemoglu, (14.22), MS p. 513: the printed condition `ρ > (1−θ)ληβL` implies the TVC
condition `ρ > (1−θ)(λ−1)ηβL` (for `ρ > 0`, `λ > 1`, `ηβL > 0`). -/
theorem equation_14_22_sufficient {β lam η L ρ θ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ)
    (hK : 0 < η * β * L) (h : (1 - θ) * (lam * η * β * L) < ρ) :
    (1 - θ) * (lam - 1) * (η * β * L) < ρ := by
  rcases le_total θ 1 with hθ | hθ
  · have : (1 - θ) * (lam - 1) * (η * β * L) ≤ (1 - θ) * (lam * η * β * L) := by
      have : 0 ≤ (1 - θ) * (η * β * L) := mul_nonneg (by linarith) hK.le
      nlinarith
    linarith
  · have : (1 - θ) * (lam - 1) * (η * β * L) ≤ 0 := by
      have : 0 ≤ (lam - 1) * (η * β * L) := mul_nonneg (by linarith) hK.le
      nlinarith
    linarith

/-- On the balanced path `z* < ηβL` (from the TVC condition), so `c* = κ − z*/η > 0`. -/
theorem qualityLadder_c_pos {β lam η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ) :
    qualityLadder_z β lam η L ρ θ < η * β * L ∧ 0 < qualityLadder_c β lam η L ρ θ := by
  obtain ⟨h1, -, -⟩ := qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  have hl : 0 < lam - 1 := by linarith
  have hD : 0 < (lam - 1) * θ + 1 := by positivity
  have hz : qualityLadder_z β lam η L ρ θ < η * β * L := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hD.le
    nlinarith
  refine ⟨hz, ?_⟩
  unfold qualityLadder_c
  have hk := qualityLadder_profit_lt_kappa hβ0 hβ1 hL
  have : qualityLadder_z β lam η L ρ θ / η < β * L := by
    rw [div_lt_iff₀ hη]; linarith
  linarith

/-- In an equilibrium the value per unit of quality solves (14.12) (from `equation_14_12`). -/
theorem qualityLadder_hjb {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt v ((r t + z t) * v t - β * L) (Ici t) t ∧
      (0 < t → HasDerivAt v ((r t + z t) * v t - β * L) t) :=
  equation_14_12 hE.r_cont hE.z_cont continuous_const hE.value ht

/-- In an equilibrium, average quality is `Q(t) = Q(0)e^{(λ−1)∫_0^t z} > 0`. -/
theorem qualityLadder_Q_formula {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) (hQ0 : 0 < Q0) {t : ℝ}
    (ht : 0 ≤ t) :
    Q t = Q0 * Real.exp (∫ s in (0 : ℝ)..t, (lam - 1) * z s) ∧ 0 < Q t := by
  have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun s => (lam - 1) * z s)
    (continuous_const.mul hE.z_cont) (y := Q) (fun s hs => hE.qdot s hs) ht
  rw [hE.init] at h
  exact ⟨h, by rw [h]; positivity⟩

/-- Acemoglu, §14.1.3, MS p. 511: **where free entry is slack there is no research and the
interest rate is `ρ`**. If `ληv(t) < 1`, then by continuity there is no research just after `t`,
`C = κQ` with `Q` locally constant, `Ċ(t) = 0`, and (14.14) gives `r(t) = ρ`. -/
theorem qualityLadder_rate_no_entry {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) (hθ : 0 < θ) {t : ℝ}
    (ht : 0 ≤ t) (hlt : lam * η * v t < 1) : r t = ρ ∧ z t = 0 := by
  have hVc : ContinuousWithinAt v (Ici t) t := (qualityLadder_hjb hE ht).1.continuousWithinAt
  have hev : ∀ᶠ s in 𝓝[≥] t, lam * η * v s < 1 :=
    (hVc.const_mul (lam * η)).eventually_lt_const hlt
  have hZ : ∀ᶠ s in 𝓝[≥] t, z s = 0 := by
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hst
    rcases mul_eq_zero.mp (hE.slack s (ht.trans hst)) with h | h
    · linarith
    · exact h
  have hZt : z t = 0 := hZ.self_of_nhdsWithin (Set.mem_Ici.mpr le_rfl)
  have hCeq : C =ᶠ[𝓝[≥] t] fun s => qualityLadder_kappa β L * Q s := by
    filter_upwards [hZ, self_mem_nhdsWithin] with s hs hst
    have := hE.resource s (ht.trans hst)
    rw [hs, zero_mul, zero_div, add_zero] at this
    exact this
  have hCt : C t = qualityLadder_kappa β L * Q t := by
    have := hE.resource t ht
    rw [hZt, zero_mul, zero_div, add_zero] at this
    exact this
  have h1 : HasDerivWithinAt C (qualityLadder_kappa β L * ((lam - 1) * z t * Q t)) (Ici t) t :=
    ((hE.qdot t ht).const_mul _).hasDerivWithinAt.congr_of_eventuallyEq hCeq hCt
  have h2 := (uniqueDiffWithinAt_Ici t).eq_deriv _ (hE.euler t ht).hasDerivWithinAt h1
  rw [hZt, mul_zero, zero_mul, mul_zero] at h2
  refine ⟨?_, hZt⟩
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (hE.c_pos t ht).ne'
  · rcases div_eq_zero_iff.mp h with h' | h'
    · linarith
    · exact absurd h' hθ.ne'

/-- Acemoglu, §14.1.3, MS pp. 511–512: **free entry binds at every date**. If `ρ < ληβL`, every
equilibrium has `ληv(t) = 1` for all `t ≥ 0`. If `ληv(t₁) < 1`, then wherever free entry is
slack, `r = ρ` and `z = 0`, so `v̇ = ρv − βL < 0`; a barrier argument keeps `v` below `v(t₁)`,
and then `v` falls at a rate bounded away from zero, becoming negative, while `v ≥ 0`. -/
theorem qualityLadder_free_entry_binds {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) (hlam : 0 < lam) (hη : 0 < η)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hprof : 0 < β * L) (hgrow : ρ < lam * η * β * L) :
    ∀ t, 0 ≤ t → lam * η * v t = 1 := by
  have hle : 0 < lam * η := mul_pos hlam hη
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ v t := fun t ht =>
    qualityLadder_value_nonneg (fun _ => hprof.le) hE.value ht
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hne⟩ := hcon
  have hlt1 : lam * η * v t1 < 1 := lt_of_le_of_ne (hE.free_entry t1 ht1) hne
  have hcont : ∀ b, ContinuousOn v (Icc t1 b) := fun b x hx => by
    rcases eq_or_lt_of_le (ht1.trans hx.1) with h0 | hpos
    · refine ((qualityLadder_hjb hE (ht1.trans hx.1)).1.continuousWithinAt).mono fun y hy => ?_
      rw [← h0]
      exact Set.mem_Ici.mpr (ht1.trans hy.1)
    · exact ((qualityLadder_hjb hE (ht1.trans hx.1)).2 hpos).continuousAt.continuousWithinAt
  set ε := 1 / (lam * η) - v t1 with hεdef
  have hε : 0 < ε := by
    have : v t1 < 1 / (lam * η) := by rw [lt_div_iff₀' hle]; exact hlt1
    linarith
  have hprofbd : ρ * (1 / (lam * η)) < β * L := by
    rw [mul_one_div, div_lt_iff₀ hle]
    linarith
  have hslack : ∀ s, 0 ≤ s → v s < 1 / (lam * η) → r s = ρ ∧ z s = 0 := fun s hs h =>
    qualityLadder_rate_no_entry hE hθ hs (by rwa [lt_div_iff₀' hle] at h)
  have hstay : ∀ x, t1 ≤ x → v x ≤ 1 / (lam * η) - ε := by
    intro x hx
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f' := fun s => (r s + z s) * v s - β * L)
      (hcont x) (fun s hs => (qualityLadder_hjb hE (ht1.trans hs.1)).1)
      (B := fun _ => 1 / (lam * η) - ε) (B' := fun _ => 0) (by simp [hεdef])
      (fun _ => hasDerivAt_const _ _) ?_ (right_mem_Icc.mpr hx)
    intro s hs heq
    have hs0 : 0 ≤ s := ht1.trans hs.1
    have heq' : v s = 1 / (lam * η) - ε := heq
    obtain ⟨hr, hz⟩ := hslack s hs0 (by linarith)
    rw [hr, hz, heq']
    nlinarith
  set δ := β * L - ρ * (1 / (lam * η) - ε) with hδdef
  have hδ : 0 < δ := by nlinarith
  have hdec : ∀ x, t1 ≤ x → v x ≤ v t1 - δ * (x - t1) := by
    intro x hx
    refine image_le_of_deriv_right_le_deriv_boundary
      (f' := fun s => (r s + z s) * v s - β * L)
      (hcont x) (fun s hs => (qualityLadder_hjb hE (ht1.trans hs.1)).1)
      (B := fun y => v t1 - δ * (y - t1)) (B' := fun _ => -δ) (by simp) (by fun_prop)
      (fun s _ => ?_) (fun s hs => ?_) (right_mem_Icc.mpr hx)
    · have := ((hasDerivAt_id' s).sub_const t1).const_mul δ |>.const_sub (v t1)
      simpa using this.hasDerivWithinAt
    · have hs0 : 0 ≤ s := ht1.trans hs.1
      have hVs := hstay s hs.1
      obtain ⟨hr, hz⟩ := hslack s hs0 (by linarith)
      rw [hr, hz]
      nlinarith
  have hx : t1 ≤ t1 + v t1 / δ + 1 := by
    have : 0 ≤ v t1 / δ := div_nonneg (hV0 t1 ht1) hδ.le
    linarith
  have h1 := hdec _ hx
  have h2 := hV0 _ (ht1.trans hx)
  have h3 : δ * (t1 + v t1 / δ + 1 - t1) = v t1 + δ := by field_simp; ring
  linarith

/-- Acemoglu, (14.16)–(14.18), MS p. 512: **if free entry binds at every date, then
`r + z = ληβL`** at every date: `v ≡ 1/(λη)` is constant, so (14.12) gives `(r + z)v = βL`. -/
theorem qualityLadder_rate_of_entry {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) (hlam : 0 < lam) (hη : 0 < η)
    (hent : ∀ t, 0 ≤ t → lam * η * v t = 1) {t : ℝ} (ht : 0 ≤ t) :
    r t + z t = lam * η * β * L := by
  have hVv : ∀ s, 0 ≤ s → v s = 1 / (lam * η) := fun s hs => by
    rw [eq_div_iff (mul_pos hlam hη).ne', mul_comm]; exact hent s hs
  have hc : HasDerivWithinAt v 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (1 / (lam * η))).congr_of_mem
      (fun y hy => hVv y (ht.trans hy)) (Set.mem_Ici.mpr le_rfl)
  have h := (uniqueDiffWithinAt_Ici t).eq_deriv _ (qualityLadder_hjb hE ht).1 hc
  rw [hVv t ht] at h
  field_simp at h
  linarith

/-- Acemoglu, Proposition 14.2 and Exercise 14.4, MS pp. 513, 556: **the equilibrium path once
free entry binds**. If `ληv ≡ 1` on `[0, ∞)` and the TVC condition holds, then `C = c*Q`,
`z ≡ z*`, `r ≡ r*` and `Q(t) = Q(0)e^{g*t}`. The ratio `w = Q/C` solves
`ẇ = Bc*(w − 1/c*)`, `B = η(λ − 1 + 1/θ)`; `w(0) < 1/c*` would make `w` negative, and
`w(0) > 1/c*` would keep `e^{−∫r}Q` bounded away from `0`, against the TVC. -/
theorem qualityLadder_path_of_entry {β lam η L ρ θ Q0 : ℝ} {Q C z r v : ℝ → ℝ}
    (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 1 < lam) (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (hent : ∀ t, 0 ≤ t → lam * η * v t = 1)
    (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ) :
    ∀ t, 0 ≤ t → C t = qualityLadder_c β lam η L ρ θ * Q t ∧
      z t = qualityLadder_z β lam η L ρ θ ∧ r t = qualityLadder_r β lam η L ρ θ ∧
      Q t = Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t) := by
  have hl : 0 < lam - 1 := by linarith
  have hlam0 : 0 < lam := by linarith
  obtain ⟨hid1, hid2, hid3⟩ :=
    qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  obtain ⟨-, hcs⟩ := qualityLadder_c_pos hβ0 hβ1 hlam hη hL hθ htvc
  set K := qualityLadder_kappa β L with hKdef
  set zs := qualityLadder_z β lam η L ρ θ with hzsdef
  set cs := qualityLadder_c β lam η L ρ θ with hcsdef
  set B := η * (lam - 1 + 1 / θ) with hBdef
  have hB : 0 < B := by positivity
  have hA : 0 < B * cs := mul_pos hB hcs
  have hcsK : cs = K - zs / η := rfl
  have hQ : ∀ t, 0 ≤ t → 0 < Q t := fun t ht => (qualityLadder_Q_formula hE hQ0 ht).2
  have hrz : ∀ t, 0 ≤ t → r t + z t = lam * η * β * L := fun t ht =>
    qualityLadder_rate_of_entry hE hlam0 hη hent ht
  have hzeq : ∀ t, 0 ≤ t → z t = η * (K - C t / Q t) := fun t ht => by
    have h := hE.resource t ht
    have hQt := hQ t ht
    field_simp
    field_simp at h
    linarith
  -- the linear equation for `f = Q/C − 1/c*`
  set f := fun s => Q s / C s - 1 / cs with hfdef
  have hf : ∀ t, 0 ≤ t → HasDerivAt f (B * cs * f t) t := by
    intro t ht
    have hCt := hE.c_pos t ht
    have hQt := hQ t ht
    have h := ((hE.qdot t ht).div (hE.euler t ht) hCt.ne').sub_const (1 / cs)
    convert h using 1
    have hr : r t = lam * η * β * L - η * (K - C t / Q t) := by
      have := hrz t ht; rw [hzeq t ht] at this; linarith
    have hcs' : zs = η * (K - cs) := by rw [hcsK]; field_simp; ring
    rw [hr, hzeq t ht]
    have e1 : ((lam - 1) * (η * (K - C t / Q t)) * Q t * C t - Q t * (C t *
        ((lam * η * β * L - η * (K - C t / Q t) - ρ) / θ))) / C t ^ 2 =
        Q t / C t * ((lam - 1 + 1 / θ) * η * K - (lam * η * β * L - ρ) / θ) -
          (lam - 1 + 1 / θ) * η := by
      field_simp
      ring
    rw [e1]
    have e2 : (lam - 1 + 1 / θ) * η * K - (lam * η * β * L - ρ) / θ =
        η * (lam - 1 + 1 / θ) * cs := by
      rw [← hid1, hcs']
      field_simp
      ring
    rw [e2]
    simp only [hfdef, hBdef]
    field_simp
  have hfsol : ∀ T, 0 ≤ T → f T = f 0 * Real.exp (B * cs * T) := by
    intro T hT
    have h := Acemoglu.NeoclassicalGrowth.household_linear_ode (b := fun _ => B * cs)
      continuous_const (y := f) hf hT
    rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T]
  have hf0 : f 0 = 0 := by
    rcases lt_trichotomy (f 0) 0 with hneg | h0 | hpos
    · -- `Q/C` would turn negative
      exfalso
      set T := (1 / cs) / (-f 0 * (B * cs)) with hTdef
      have hT : 0 ≤ T := by
        have : 0 < -f 0 * (B * cs) := mul_pos (by linarith) hA
        positivity
      have hexp : B * cs * T + 1 ≤ Real.exp (B * cs * T) := Real.add_one_le_exp _
      have hBT : B * cs * T = (1 / cs) / (-f 0) := by
        simp only [hTdef]
        have : -f 0 ≠ 0 := by linarith
        field_simp
      have h1 : f T ≤ f 0 * (B * cs * T + 1) := by
        rw [hfsol T hT]; exact mul_le_mul_of_nonpos_left hexp hneg.le
      have h2 : f 0 * (B * cs * T + 1) = -(1 / cs) + f 0 := by
        rw [hBT]
        have : f 0 ≠ 0 := hneg.ne
        field_simp
      have h3 : 0 < Q T / C T := div_pos (hQ T hT) (hE.c_pos T hT)
      have h4 : f T = Q T / C T - 1 / cs := rfl
      linarith
    · exact h0
    · -- the market value stays bounded away from zero, against the TVC
      exfalso
      set A := B * cs
      set K' := lam * η / (f 0 * A) with hK'def
      have hK' : 0 < K' := by positivity
      have hratio : ∀ t, 0 ≤ t → C t / Q t ≤ Real.exp (-A * t) / f 0 := by
        intro t ht
        have hw : f 0 * Real.exp (A * t) ≤ Q t / C t := by
          have h := hfsol t ht
          have : Q t / C t = f t + 1 / cs := by simp only [hfdef]; ring
          rw [this, h]
          have : 0 < 1 / cs := by positivity
          linarith
        have hpos : 0 < f 0 * Real.exp (A * t) := by positivity
        have hinv := one_div_le_one_div_of_le hpos hw
        rw [one_div_div] at hinv
        calc C t / Q t ≤ 1 / (f 0 * Real.exp (A * t)) := hinv
          _ = Real.exp (-A * t) / f 0 := by
            rw [neg_mul, Real.exp_neg]; field_simp
      set M := fun t => Real.exp (-∫ s in (0 : ℝ)..t, r s) * Q t with hMdef
      set Φ := fun t => M t * Real.exp (-K' * Real.exp (-A * t)) with hΦdef
      have hMd : ∀ t, 0 ≤ t → HasDerivAt M (M t * ((lam - 1) * z t - r t)) t := by
        intro t ht
        have h := ((qualityLadder_cum_hasDerivAt hE.r_cont t).neg.exp).mul (hE.qdot t ht)
        convert h using 1
        simp only [hMdef, Pi.neg_apply]
        ring
      have hΦd : ∀ t, 0 ≤ t → HasDerivAt Φ
          (Φ t * ((lam - 1) * z t - r t + K' * A * Real.exp (-A * t))) t := by
        intro t ht
        have he : HasDerivAt (fun s => Real.exp (-A * s)) (-A * Real.exp (-A * t)) t := by
          have := ((hasDerivAt_id' t).const_mul (-A)).exp
          convert this using 1; ring
        have h := (hMd t ht).mul ((he.const_mul (-K')).exp)
        convert h using 1
        simp only [hΦdef]
        ring
      have hΦmono : MonotoneOn Φ (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t ht => (hΦd t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hΦd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hΦd t ht0).deriv]
        have hΦpos : 0 < Φ t := by
          simp only [hΦdef, hMdef]
          have := hQ t ht0
          positivity
        refine mul_nonneg hΦpos.le ?_
        have hz1 : (lam - 1) * z t - r t = lam * η * (K - C t / Q t) - lam * η * β * L := by
          have := hrz t ht0; rw [hzeq t ht0] at this ⊢; linarith
        have hK'A : K' * A = lam * η / f 0 := by
          simp only [hK'def]; field_simp
        rw [hz1, hK'A]
        have hb := hratio t ht0
        have hκ : β * L < K := qualityLadder_profit_lt_kappa hβ0 hβ1 hL
        have hle : lam * η * (C t / Q t) ≤ lam * η / f 0 * Real.exp (-A * t) := by
          calc lam * η * (C t / Q t) ≤ lam * η * (Real.exp (-A * t) / f 0) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = lam * η / f 0 * Real.exp (-A * t) := by ring
        nlinarith [mul_pos (mul_pos hlam0 hη) (sub_pos.mpr hκ)]
      have hlow : ∀ t, 0 ≤ t → Q0 * Real.exp (-K') ≤ M t := by
        intro t ht
        have h1 := hΦmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
        have hΦ0 : Φ 0 = Q0 * Real.exp (-K') := by
          simp only [hΦdef, hMdef, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
            one_mul, mul_zero, mul_one, hE.init]
        have hle1 : Real.exp (-K' * Real.exp (-A * t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := Real.exp_pos (-A * t)
          nlinarith
        have hMpos : 0 < M t := by simp only [hMdef]; have := hQ t ht; positivity
        have : Φ t ≤ M t := by
          simp only [hΦdef]
          calc M t * Real.exp (-K' * Real.exp (-A * t)) ≤ M t * 1 :=
                mul_le_mul_of_nonneg_left hle1 hMpos.le
            _ = M t := mul_one _
        linarith
      have hvv : ∀ t, 0 ≤ t → v t = 1 / (lam * η) := fun t ht => by
        rw [eq_div_iff (mul_pos hlam0 hη).ne', mul_comm]; exact hent t ht
      set δ := Q0 * Real.exp (-K') / (lam * η) with hδdef
      have hδ : 0 < δ := by positivity
      have hev := (hE.tvc.eventually (gt_mem_nhds hδ))
      obtain ⟨T, hT⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
      have hlowT := hlow T hT.2
      have : δ ≤ Real.exp (-∫ s in (0 : ℝ)..T, r s) * (Q T * v T) := by
        rw [hvv T hT.2]
        have e : Real.exp (-∫ s in (0 : ℝ)..T, r s) * (Q T * (1 / (lam * η))) =
            M T / (lam * η) := by simp only [hMdef]; ring
        rw [e, hδdef]
        exact div_le_div_of_nonneg_right hlowT (mul_pos hlam0 hη).le
      linarith [hT.1]
  have hall : ∀ t, 0 ≤ t → C t = cs * Q t ∧ z t = zs := by
    intro t ht
    have hft : f t = 0 := by rw [hfsol t ht, hf0, zero_mul]
    have hCt := hE.c_pos t ht
    have hQt := hQ t ht
    have hwt : Q t / C t = 1 / cs := by simp only [hfdef] at hft; linarith
    have hC : C t = cs * Q t := by
      field_simp at hwt
      linarith
    refine ⟨hC, ?_⟩
    rw [hzeq t ht, hC, mul_div_assoc, div_self hQt.ne', mul_one, hcsK]
    field_simp
    ring
  intro t ht
  obtain ⟨hC, hz⟩ := hall t ht
  refine ⟨hC, hz, ?_, ?_⟩
  · have := hrz t ht
    rw [hz] at this
    linarith
  · rw [(qualityLadder_Q_formula hE hQ0 ht).1]
    congr 1
    rw [intervalIntegral.integral_congr (g := fun _ => (lam - 1) * zs) (fun s hs => by
      rw [uIcc_of_le ht] at hs
      simp only [(hall s hs.1).2]), intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      hid2]
    ring_nf

/-- On the balanced path, `z* > 0` and `g* > 0` when `ρ < ληβL`. -/
theorem qualityLadder_g_pos {β lam η L ρ θ : ℝ} (hlam : 1 < lam) (hθ : 0 < θ)
    (hgrow : ρ < lam * η * β * L) :
    0 < qualityLadder_z β lam η L ρ θ ∧ 0 < qualityLadder_g β lam η L ρ θ := by
  obtain ⟨h1, h2, -⟩ := qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  have hl : 0 < lam - 1 := by linarith
  have hD : 0 < (lam - 1) * θ + 1 := by positivity
  have hz : 0 < qualityLadder_z β lam η L ρ θ := by
    by_contra hc
    push Not at hc
    nlinarith
  exact ⟨hz, by rw [h2]; positivity⟩

/-- Acemoglu, §14.1.3, MS pp. 511–513: **the balanced growth path is an equilibrium**. Under
`ρ < ληβL` and the TVC condition `(1−θ)(λ−1)ηβL < ρ`, the path `Q = Q(0)e^{g*t}`, `C = c*Q`,
`z ≡ z*`, `r ≡ r*`, `v ≡ 1/(λη)` satisfies every equilibrium condition. -/
theorem qualityLadder_bgp_equilibrium {β lam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 1 < lam) (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (hgrow : ρ < lam * η * β * L) (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ) :
    QualityLadderEquilibrium β lam η L ρ θ Q0
      (fun t => Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t))
      (fun t => qualityLadder_c β lam η L ρ θ * (Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t)))
      (fun _ => qualityLadder_z β lam η L ρ θ) (fun _ => qualityLadder_r β lam η L ρ θ)
      (fun _ => 1 / (lam * η)) := by
  have hlam0 : 0 < lam := by linarith
  have hle : 0 < lam * η := mul_pos hlam0 hη
  obtain ⟨hid1, hid2, hid3⟩ :=
    qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  obtain ⟨-, hcs⟩ := qualityLadder_c_pos hβ0 hβ1 hlam hη hL hθ htvc
  obtain ⟨hzpos, -⟩ := qualityLadder_g_pos (β := β) (η := η) (L := L) hlam hθ hgrow
  have hgr := (qualityLadder_tvc_iff (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ).mpr htvc
  set g := qualityLadder_g β lam η L ρ θ with hgdef
  set zs := qualityLadder_z β lam η L ρ θ with hzsdef
  set rs := qualityLadder_r β lam η L ρ θ with hrsdef
  set cs := qualityLadder_c β lam η L ρ θ with hcsdef
  have hexpd : ∀ t, HasDerivAt (fun s => Real.exp (g * s)) (g * Real.exp (g * t)) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g).exp
    convert this using 1; ring
  have hd : rs + zs = lam * η * β * L := hid3
  have hdpos : 0 < rs + zs := by rw [hd]; positivity
  refine ⟨by simp, continuous_const, continuous_const, fun t _ => ?_, fun t _ => hzpos.le,
    fun t _ => ?_, fun t _ => by positivity, fun t _ => ?_, fun t ht => ?_, fun t _ => ?_,
    fun t _ => ?_, ?_⟩
  · convert (hexpd t).const_mul Q0 using 1
    rw [hid2]; ring
  · simp only [hcsdef, qualityLadder_c]
    field_simp
    ring
  · convert (hexpd t).const_mul (cs * Q0) using 1
    · funext s; ring
    · simp only [hrsdef, qualityLadder_r]
      field_simp
      ring
  · refine qualityLadder_pv_of_hjb (d := fun s => rs + zs) (prof := fun _ => β * L)
      (V := fun _ => 1 / (lam * η)) continuous_const continuous_const
      (fun s _ => ?_) (fun s _ => ?_) ht
    · have : (rs + zs) * (1 / (lam * η)) - β * L = 0 := by rw [hd]; field_simp; ring
      rw [this]
      exact hasDerivAt_const s _
    · have h : Tendsto (fun T => 1 / (lam * η) * Real.exp ((-(rs + zs)) * T) *
          Real.exp ((rs + zs) * s)) atTop (𝓝 0) := by
        have := ((AKMM.Growth.istc_exp_tendsto_zero_iff (C := 1 / (lam * η))
          (b := -(rs + zs)) (by positivity)).mpr (by linarith)).mul_const
          (Real.exp ((rs + zs) * s))
        simpa using this
      refine h.congr fun T => ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc, ← Real.exp_add]
      ring_nf
  · rw [mul_one_div_cancel hle.ne']
  · rw [mul_one_div_cancel hle.ne', sub_self, zero_mul]
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := Q0 * (1 / (lam * η)))
      (b := g - rs) (by positivity)).mpr (by linarith)
    refine h.congr fun t => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have : Real.exp (-(t * rs)) * Real.exp (g * t) = Real.exp ((g - rs) * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]
    ring

/-- Acemoglu, Proposition 14.2 and Exercise 14.4, MS pp. 513, 556, general statement: **existence
and uniqueness, no transitional dynamics**. If `0 < β < 1`, `λ > 1`, `η, L, ρ, θ > 0`,
`Q(0) > 0`, `ρ < ληβL` and `(1−θ)(λ−1)ηβL < ρ`, then an equilibrium exists, and every
equilibrium has, at every `t ≥ 0`, binding free entry `ληv = 1`, `r = r*`, `z = z*`,
`Q(t) = Q(0)e^{g*t}` and `C = c*Q`: the economy is on the balanced path from `t = 0`. -/
theorem proposition_14_2 {β lam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (hgrow : ρ < lam * η * β * L) (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ) :
    (∃ Q C z r v : ℝ → ℝ, QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) ∧
    ∀ Q C z r v : ℝ → ℝ, QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v →
      ∀ t, 0 ≤ t → lam * η * v t = 1 ∧ r t = qualityLadder_r β lam η L ρ θ ∧
        z t = qualityLadder_z β lam η L ρ θ ∧
        Q t = Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t) ∧
        C t = qualityLadder_c β lam η L ρ θ * Q t := by
  refine ⟨⟨_, _, _, _, _, qualityLadder_bgp_equilibrium hβ0 hβ1 hlam hη hL hθ hQ0 hgrow htvc⟩,
    fun Q C z r v hE t ht => ?_⟩
  have hlam0 : 0 < lam := by linarith
  have hent := qualityLadder_free_entry_binds hE hlam0 hη hρ hθ (by positivity) hgrow
  obtain ⟨hC, hz, hr, hQ⟩ :=
    qualityLadder_path_of_entry hE hβ0 hβ1 hlam hη hL hθ hQ0 hent htvc t ht
  exact ⟨hent t ht, hr, hz, hQ, hC⟩

/-- Acemoglu, Exercise 14.4, MS p. 556: Proposition 14.2 (`proposition_14_2`): from any
`Q(0) > 0` every equilibrium grows at the constant rate `g*` from `t = 0`; output
`Y = QL/(1−β)` (14.8) and consumption grow at `g*` too. -/
theorem exercise_14_4 {β lam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (hgrow : ρ < lam * η * β * L) (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ)
    {Q C z r v : ℝ → ℝ} (hE : QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v) :
    ∀ t, 0 ≤ t → Q t * L / (1 - β) = Q0 * L / (1 - β) *
        Real.exp (qualityLadder_g β lam η L ρ θ * t) ∧
      C t = C 0 * Real.exp (qualityLadder_g β lam η L ρ θ * t) := by
  intro t ht
  have h := (proposition_14_2 hβ0 hβ1 hlam hη hL hρ hθ hQ0 hgrow htvc).2 Q C z r v hE
  obtain ⟨-, -, -, hQ, hC⟩ := h t ht
  obtain ⟨-, -, -, hQ0', hC0⟩ := h 0 le_rfl
  refine ⟨by rw [hQ]; ring, ?_⟩
  rw [hC, hC0, hQ, hQ0']
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- Acemoglu, Proposition 14.1, MS p. 513: **the balanced growth path**. Under (14.22),
`ληβL > ρ > (1−θ)ληβL` (with `0 < β < 1`, `λ > 1`, `η, L, ρ, θ > 0`, `Q(0) > 0`), there is an
equilibrium on which average quality, output and consumption grow at the rate `g* > 0` of
(14.21), with rate of innovation `z* = g*/(λ−1)`, and every equilibrium is this balanced path.
(The book also maintains (14.5), which only governs the monopoly price (14.6).) -/
theorem proposition_14_1 {β lam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (h1 : ρ < lam * η * β * L) (h2 : (1 - θ) * (lam * η * β * L) < ρ) :
    0 < qualityLadder_g β lam η L ρ θ ∧
      qualityLadder_z β lam η L ρ θ = qualityLadder_g β lam η L ρ θ / (lam - 1) ∧
      QualityLadderEquilibrium β lam η L ρ θ Q0
        (fun t => Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t))
        (fun t => qualityLadder_c β lam η L ρ θ *
          (Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t)))
        (fun _ => qualityLadder_z β lam η L ρ θ) (fun _ => qualityLadder_r β lam η L ρ θ)
        (fun _ => 1 / (lam * η)) ∧
      ∀ Q C z r v : ℝ → ℝ, QualityLadderEquilibrium β lam η L ρ θ Q0 Q C z r v →
        ∀ t, 0 ≤ t → Q t = Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t) ∧
          C t = qualityLadder_c β lam η L ρ θ * Q t ∧ z t = qualityLadder_z β lam η L ρ θ := by
  have htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ :=
    equation_14_22_sufficient hlam hρ (by positivity) (by linarith)
  have hP := proposition_14_2 hβ0 hβ1 hlam hη hL hρ hθ hQ0 h1 htvc
  refine ⟨(qualityLadder_g_pos (β := β) (η := η) (L := L) hlam hθ h1).2, rfl,
    qualityLadder_bgp_equilibrium hβ0 hβ1 hlam hη hL hθ hQ0 h1 htvc,
    fun Q C z r v hE t ht => ?_⟩
  obtain ⟨-, -, hz, hQ, hC⟩ := hP.2 Q C z r v hE t ht
  exact ⟨hQ, hC, hz⟩

/-- Acemoglu, (14.22), MS p. 513: **the printed condition is not necessary**. At `β = θ = 1/2`,
`λ = 2`, `η = L = 1`, `ρ = 3/10`, the drastic condition (14.5) holds (`(1/(1−β))^{(1−β)/β} = 2`),
`ρ < ληβL = 1` and the TVC condition `(1−θ)(λ−1)ηβL = 1/4 < ρ` hold, so an equilibrium exists
(`proposition_14_2`), while the printed `ρ > (1−θ)ληβL = 1/2` fails. -/
theorem equation_14_22_not_necessary :
    (1 / (1 - 1 / 2 : ℝ)) ^ ((1 - 1 / 2 : ℝ) / (1 / 2)) ≤ 2 ∧
      (3 / 10 : ℝ) < 2 * 1 * (1 / 2) * 1 ∧
      (1 - 1 / 2 : ℝ) * (2 - 1) * (1 * (1 / 2) * 1) < 3 / 10 ∧
      ¬ ((1 - 1 / 2 : ℝ) * (2 * 1 * (1 / 2) * 1) < 3 / 10) ∧
      ∃ Q C z r v : ℝ → ℝ, QualityLadderEquilibrium (1 / 2) 2 1 1 (3 / 10) (1 / 2) 1 Q C z r v := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [show (1 - 1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, Real.rpow_one]; norm_num
  · exact (proposition_14_2 (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
      (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)).1

/-- Acemoglu, Exercise 14.3, MS p. 555: **completing the proof of Proposition 14.1**. Under
`ρ < ληβL` and the TVC condition (implied by (14.22)), with `θ ≠ 1`: the growth rate is unique
(`proposition_14_2`) and strictly positive, `g* < r*` (the TVC (14.15) on the balanced path, an
equivalence: `qualityLadder_tvc_iff`), and the household with CRRA utility, assets
`a = ∫V = Q/(λη)`, interest rate `r*` and wage income `wL = βQL/(1−β)` (14.11), satisfies the
budget `ȧ = r*a + wL − C` and the Hamiltonian conditions with its TVC, so the equilibrium
consumption plan is optimal for it (Chapter 8's `household_sufficiency`). -/
theorem exercise_14_3 {β lam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hQ0 : 0 < Q0)
    (hgrow : ρ < lam * η * β * L) (htvc : (1 - θ) * (lam - 1) * (η * β * L) < ρ) :
    0 < qualityLadder_g β lam η L ρ θ ∧
      qualityLadder_g β lam η L ρ θ < qualityLadder_r β lam η L ρ θ ∧
      Acemoglu.NeoclassicalGrowth.HouseholdOptimal ρ 0 (AKMM.ContinuousTime.crraUtility θ)
        (fun _ => qualityLadder_r β lam η L ρ θ)
        (fun t => β / (1 - β) * (Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t)) * L)
        (Q0 / (lam * η))
        (fun t => Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t) / (lam * η))
        (fun t => qualityLadder_c β lam η L ρ θ *
          (Q0 * Real.exp (qualityLadder_g β lam η L ρ θ * t))) := by
  have hlam0 : 0 < lam := by linarith
  have hle : 0 < lam * η := mul_pos hlam0 hη
  have h1β : (1 - β) ≠ 0 := by linarith
  obtain ⟨-, hid2, hid3⟩ := qualityLadder_bgp_identities (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ
  obtain ⟨-, hcs⟩ := qualityLadder_c_pos hβ0 hβ1 hlam hη hL hθ htvc
  have hgr := (qualityLadder_tvc_iff (β := β) (η := η) (L := L) (ρ := ρ) hlam hθ).mpr htvc
  have hgpos := (qualityLadder_g_pos (β := β) (η := η) (L := L) hlam hθ hgrow).2
  refine ⟨hgpos, hgr, ?_⟩
  set g := qualityLadder_g β lam η L ρ θ with hgdef
  set zs := qualityLadder_z β lam η L ρ θ with hzsdef
  set rs := qualityLadder_r β lam η L ρ θ with hrsdef
  set cs := qualityLadder_c β lam η L ρ θ with hcsdef
  set C0 := cs * Q0 with hC0def
  have hC0 : 0 < C0 := by positivity
  have hθg : θ * g = rs - ρ := by simp only [hrsdef, qualityLadder_r]; ring
  have hexpd : ∀ t, HasDerivAt (fun s => Real.exp (g * s)) (g * Real.exp (g * t)) t := fun t => by
    have := ((hasDerivAt_id' t).const_mul g).exp
    convert this using 1; ring
  have hμ : ∀ t, (cs * (Q0 * Real.exp (g * t))) ^ (-θ) = C0 ^ (-θ) * Real.exp (-θ * g * t) :=
    fun t => by
      rw [show cs * (Q0 * Real.exp (g * t)) = C0 * Real.exp (g * t) by ring,
        Real.mul_rpow hC0.le (Real.exp_pos _).le, ← Real.exp_mul]
      ring_nf
  have hcrra := AKMM.Growth.istc_crra_concave hθ hθ1
  refine (Acemoglu.NeoclassicalGrowth.household_sufficiency (u' := fun y => y ^ (-θ))
    (μ := fun t => C0 ^ (-θ) * Real.exp (-θ * g * t)) continuous_const hcrra.1 hcrra.2
    (fun y hy => Real.rpow_pos_of_pos hy _) (by simp) (fun t _ => by positivity)
    (by fun_prop) (fun t _ => ?_) (fun t _ => (hμ t).symm) (fun t _ => ?_) ?_).2
  · have h := ((hexpd t).const_mul Q0).div_const (lam * η)
    convert h using 1
    have hcsK : cs = qualityLadder_kappa β L - zs / η := rfl
    rw [hcsK, hid2]
    have e3 : rs = lam * η * β * L - zs := by linarith
    rw [e3]
    unfold qualityLadder_kappa
    field_simp
    ring
  · have := (((hasDerivAt_id' t).const_mul (-θ * g)).exp).const_mul (C0 ^ (-θ))
    convert this using 1
    linear_combination (C0 ^ (-θ) * Real.exp (-θ * g * t)) * hθg
  · have h := (AKMM.Growth.istc_exp_tendsto_zero_iff (C := C0 ^ (-θ) * (Q0 / (lam * η)))
      (b := g - rs) (by positivity)).mpr (by linarith)
    refine h.congr fun t => ?_
    have e : Real.exp (-(ρ - 0) * t) * Real.exp (-θ * g * t) * Real.exp (g * t) =
        Real.exp ((g - rs) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linear_combination (-t) * hθg
    rw [← e]
    ring

end QualityLadderEquilibrium

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The baseline quality-ladder model: the Pareto optimum

Acemoglu, §14.1.4 (MS pp. 514–515), Proposition 14.3 and Exercise 14.6 (MS p. 556). Write
`a = (1−β)^{−1/β}`.

* (14.23): the planner uses `x^S = (1−β)^{−1/β}L` on each line (no markup), so
  `Y^S = aQL`, `X^S = (1−β)Y^S` and net output `Ỹ^S = aβQL` (`equation_14_23_static`,
  `equation_14_23`), from AKMM `quality_planner_static`, `quality_planner_aggregates`.
* (14.24) and Exercise 14.6: the current-value Hamiltonian conditions give
  `Ċ/C = g^S = (η(λ−1)aβL − ρ)/θ` (`exercise_14_6`); the balanced path with this growth rate is
  optimal (catching-up) for CRRA utility (`equation_14_24`, AKMM `eq_13_A_28`).
* **Proposition 14.3 corrected.** Under the drastic condition (14.5) and `ρ < ληβL`, the
  equilibrium always grows strictly *slower* than the optimum, `g* < g^S`
  (`proposition_14_3`): under (14.5), `(λ−1)a > λ` (`qualityLadder_drastic_gap`), from
  `s^{−s/(1−s)} > 1 + s` on `(0, 1)` with `s = 1 − β` (`qualityLadder_lambda_min_gt`). Hence the
  equilibrium is Pareto suboptimal (`proposition_14_3_suboptimal`).
* **Proposition 14.3 as printed is false** ("may have a higher … rate of innovation and growth"):
  no parameters within the model's maintained assumptions give `g* > g^S`
  (`proposition_14_3_printed_false`). The p. 515 example (`θ = 1`, `β = 0.9`, `λ = 1.3`,
  `η = L = 1`, `ρ = 0.38`) satisfies (14.5) but has `g^S > 2`, not `g^S ≈ 0`, and `g^S > g*`
  (`proposition_14_3_example_printed_false`).
* As `λ → ∞`, `g^S/g* → a > 1` (`qualityLadder_ratio_tendsto`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set

section QualityLadderPlanner

/-- The planner's output per unit of quality and labour, `a = (1−β)^{−1/β}`. -/
noncomputable def qualityLadder_a (β : ℝ) : ℝ := (1 - β) ^ (-(1 / β))

/-- Acemoglu, (14.24), MS p. 515: the optimal growth rate `g^S = (η(λ−1)aβL − ρ)/θ`. -/
noncomputable def qualityLadder_gS (β lam η L ρ θ : ℝ) : ℝ :=
  (η * (lam - 1) * qualityLadder_a β * β * L - ρ) / θ

/-- `a = (1/(1−β))^{1/β}`, the form AKMM uses with `A = 1`, `ψ = 1 − β`. -/
theorem qualityLadder_a_eq {β : ℝ} (hβ1 : β < 1) :
    qualityLadder_a β = (1 / (1 - β)) ^ (1 / β) := by
  have h1β : 0 < 1 - β := by linarith
  unfold qualityLadder_a
  rw [Real.rpow_neg h1β.le, one_div (1 - β), Real.inv_rpow h1β.le]

/-- `(1−β)⁻¹(1/(1−β))^{(1−β)/β} = a`. -/
theorem qualityLadder_a_mul {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 / (1 - β) * (1 / (1 - β)) ^ ((1 - β) / β) = qualityLadder_a β := by
  have h1β : 0 < 1 - β := by linarith
  have hs : 0 < 1 / (1 - β) := by positivity
  rw [qualityLadder_a_eq hβ1, show 1 / β = 1 + (1 - β) / β by field_simp; ring,
    Real.rpow_add hs, Real.rpow_one]

/-- `a = (1−β)^{−1/β} > 1`. -/
theorem qualityLadder_a_gt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 1 < qualityLadder_a β := by
  have h1β : 0 < 1 - β := by linarith
  rw [qualityLadder_a_eq hβ1]
  exact Real.one_lt_rpow (by rw [lt_div_iff₀ h1β]; linarith) (by positivity)

/-- Acemoglu, MS p. 514: **the planner's machine use**. On a line of quality `q > 0`, net output
`(1−β)⁻¹qL^βx^{1−β} − (1−β)qx` is maximised over `x ≥ 0` at `x^S = (1−β)^{−1/β}L`, which exceeds
the equilibrium quantity `x = L` (AKMM `quality_planner_static` with `A = 1`, `ψ = 1 − β`). -/
theorem equation_14_23_static {β q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hL : 0 < L) (hx : 0 ≤ x) :
    1 * q / (1 - β) * L ^ β * x ^ (1 - β) - (1 - β) * q * x ≤
        1 * q / (1 - β) * L ^ β * (qualityLadder_a β * L) ^ (1 - β) -
          (1 - β) * q * (qualityLadder_a β * L) ∧ L < qualityLadder_a β * L := by
  have h1β : 0 < 1 - β := by linarith
  have h := AKMM.Growth.quality_planner_static (A := 1) (φ := β) (ψ := 1 - β) (q := q) (L := L)
    (x := x) one_pos hβ0 hβ1 h1β hq hL hx
  rw [qualityLadder_xmon hβ1, ← qualityLadder_a_eq hβ1] at h
  exact h

/-- Acemoglu, (14.23), MS p. 514: **the planner's aggregates**. With `x^S = aL` on every line,
`Y^S = (1−β)⁻¹L^βQ(aL)^{1−β} = aQL`, `X^S = (1−β)LQa = (1−β)Y^S`, so net output is
`Ỹ^S = Y^S − X^S = aβQL` (AKMM `quality_planner_aggregates` with `A = 1`). -/
theorem equation_14_23 {β Q L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hQ : 0 < Q) (hL : 0 < L) :
    1 / (1 - β) * L ^ β * (Q * (qualityLadder_a β * L) ^ (1 - β)) = qualityLadder_a β * Q * L ∧
      (1 - β) * L * Q * qualityLadder_a β = (1 - β) * (qualityLadder_a β * Q * L) ∧
      qualityLadder_a β * Q * L - (1 - β) * L * Q * qualityLadder_a β =
        qualityLadder_a β * β * Q * L := by
  have h1β : 0 < 1 - β := by linarith
  have h := AKMM.Growth.quality_planner_aggregates (A := 1) (φ := β) (ψ := 1 - β) (Q := Q)
    (L := L) one_pos hβ0 hβ1 h1β hQ hL
  rw [← qualityLadder_a_eq hβ1] at h
  have e : 1 / (1 - β) * (1 / (1 - β)) ^ ((1 - β) / β) * Q * L = qualityLadder_a β * Q * L := by
    rw [← qualityLadder_a_mul hβ0 hβ1]
  rw [e] at h
  refine ⟨h.1, by ring, by ring⟩

/-- Acemoglu, Exercise 14.6, MS p. 556: **deriving (14.24)**. If at `t` consumption `C > 0` has
derivative `Ċ`, the current-value first-order condition `C^{−θ} = μη(λ−1)` holds at all dates and
the costate obeys `μ̇ = ρμ − μη(λ−1)aβL` at `t`, then `Ċ/C = g^S = (η(λ−1)aβL − ρ)/θ`. -/
theorem exercise_14_6 {β lam η L ρ θ t Cdot : ℝ} {C μ : ℝ → ℝ} (hθ : 0 < θ) (hC : 0 < C t)
    (hCd : HasDerivAt C Cdot t) (hfoc : ∀ s, C s ^ (-θ) = μ s * (η * (lam - 1)))
    (hcost : HasDerivAt μ (ρ * μ t - μ t * (η * (lam - 1) * qualityLadder_a β * β * L)) t) :
    Cdot / C t = qualityLadder_gS β lam η L ρ θ := by
  set A := η * (lam - 1) * qualityLadder_a β * β * L
  have h1 := hCd.rpow_const (p := -θ) (Or.inl hC.ne')
  have h2 : HasDerivAt (fun s => C s ^ (-θ)) ((ρ * μ t - μ t * A) * (η * (lam - 1))) t := by
    have := hcost.mul_const (η * (lam - 1))
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hfoc s)
  have e := h1.unique h2
  have hμ : μ t * (η * (lam - 1)) = C t ^ (-θ) := (hfoc t).symm
  have hCθ : 0 < C t ^ (-θ) := Real.rpow_pos_of_pos hC _
  rw [Real.rpow_sub_one hC.ne'] at e
  have e2 : Cdot * -θ * (C t ^ (-θ) / C t) = (ρ - A) * C t ^ (-θ) := by
    rw [e, ← hμ]; ring
  unfold qualityLadder_gS
  field_simp
  field_simp at e2
  nlinarith [e2, hCθ]

/-- Acemoglu, (14.24), MS p. 515: **the optimal growth path**. With `θ > 0`, `θ ≠ 1` (CRRA utility),
`λ > 1`, `η > 0`, `Q(0) > 0` and the boundedness condition `(1−θ)η(λ−1)aβL < ρ`, the path with
consumption `C(t) = (η(λ−1)aβL − g^S)Q(0)/(η(λ−1))·e^{g^S t}` is catching-up optimal against
every path from `Q(0)` with `Q ≥ 0`, continuous positive consumption and
`Q̇ = η(λ−1)aβLQ − η(λ−1)C` (AKMM `eq_13_A_28` with `φκ = aβL`). -/
theorem equation_14_24 {β lam η L ρ θ Q0 : ℝ} {Q' C' : ℝ → ℝ} (hlam : 1 < lam) (hη : 0 < η)
    (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hQ0 : 0 < Q0)
    (hbound : (1 - θ) * (η * (lam - 1) * qualityLadder_a β * β * L) < ρ)
    (hQ' : ∀ t, 0 ≤ t → 0 ≤ Q' t) (hC' : ∀ t, 0 ≤ t → 0 < C' t)
    (hCc' : ContinuousOn C' (Set.Ici 0))
    (hQd' : ∀ t, 0 ≤ t → HasDerivAt Q'
      (η * (lam - 1) * qualityLadder_a β * β * L * Q' t - η * (lam - 1) * C' t) t)
    (h0 : Q' 0 = Q0) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) *
        AKMM.ContinuousTime.crraUtility θ (C' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * AKMM.ContinuousTime.crraUtility θ
        ((η * (lam - 1) * qualityLadder_a β * β * L - qualityLadder_gS β lam η L ρ θ) *
          (Q0 / ((lam - 1) * η)) * Real.exp (qualityLadder_gS β lam η L ρ θ * t))) + ε := by
  have hcrra := AKMM.Growth.istc_crra_concave hθ hθ1
  have h := AKMM.Growth.eq_13_A_28 (lam := lam) (η := η) (φκ := qualityLadder_a β * β * L)
    (σ := θ) (ρ := ρ) (Q0 := Q0) (Q' := Q') (C' := C') hlam hη hθ hQ0 (by nlinarith) hcrra.1
    hcrra.2 hQ' hC' hCc' (fun t ht => by convert hQd' t ht using 1; ring) h0
  have e1 : (lam - 1) * η * (qualityLadder_a β * β * L) =
      η * (lam - 1) * qualityLadder_a β * β * L := by ring
  have e2 : ((lam - 1) * η * (qualityLadder_a β * β * L) - ρ) / θ =
      qualityLadder_gS β lam η L ρ θ := by unfold qualityLadder_gS; rw [e1]
  intro ε hε
  filter_upwards [h ε hε] with T hT
  rw [e2, e1] at hT
  convert hT using 4
  ring_nf

/-- `log(1 + s) < −s log s/(1−s)`, i.e. `s^{−s/(1−s)} > 1 + s`, for `s ∈ (0, 1)`:
`(1−s)log(1+s) ≤ (1−s)s < −s log s`. -/
theorem qualityLadder_lambda_min_gt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    2 - β < (1 / (1 - β)) ^ ((1 - β) / β) := by
  set s := 1 - β with hsdef
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hlog1 : Real.log (1 + s) ≤ s := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + s)
    linarith
  have hlog2 : Real.log s < s - 1 := Real.log_lt_sub_one_of_pos hs0 hs1.ne
  have hkey : β * Real.log (1 + s) < s * -Real.log s := by
    have hb : β = 1 - s := by simp only [hsdef]; ring
    rw [hb]
    have h1 : (1 - s) * Real.log (1 + s) ≤ (1 - s) * s :=
      mul_le_mul_of_nonneg_left hlog1 (by linarith)
    have h2 : s * (1 - s) < s * -Real.log s := mul_lt_mul_of_pos_left (by linarith) hs0
    linarith
  have hpos : 0 < 1 / s := by positivity
  rw [Real.rpow_def_of_pos hpos, show 2 - β = 1 + s by simp only [hsdef]; ring,
    ← Real.exp_log (by linarith : (0 : ℝ) < 1 + s)]
  apply Real.exp_lt_exp.mpr
  rw [one_div, Real.log_inv, show -Real.log s * (s / β) = (s * -Real.log s) / β by ring,
    lt_div_iff₀ hβ0]
  linarith

/-- Acemoglu, (14.5) and (14.24), MS pp. 509, 515: **the key inequality**. Under the drastic
condition `λ ≥ (1/(1−β))^{(1−β)/β}`, `(λ−1)a > λ`, where `a = (1−β)^{−1/β}`. -/
theorem qualityLadder_drastic_gap {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hdr : (1 / (1 - β)) ^ ((1 - β) / β) ≤ lam) : lam < (lam - 1) * qualityLadder_a β := by
  have h1β : 0 < 1 - β := by linarith
  set m := (1 / (1 - β)) ^ ((1 - β) / β) with hmdef
  have hm : 2 - β < m := qualityLadder_lambda_min_gt hβ0 hβ1
  have ha : qualityLadder_a β = m * (1 / (1 - β)) := by
    rw [← qualityLadder_a_mul hβ0 hβ1]; ring
  have ha1 := qualityLadder_a_gt_one hβ0 hβ1
  -- `(λ − 1)a − λ = λ(a − 1) − a ≥ m(a − 1) − a = m(m − (2 − β))/(1 − β) > 0`
  have h1 : m * (qualityLadder_a β - 1) - qualityLadder_a β = m * (m - (2 - β)) / (1 - β) := by
    rw [ha]; field_simp; ring
  have h2 : 0 < m * (m - (2 - β)) / (1 - β) := by
    have : 0 < m := by linarith
    have : 0 < m - (2 - β) := by linarith
    positivity
  have h3 : m * (qualityLadder_a β - 1) ≤ lam * (qualityLadder_a β - 1) :=
    mul_le_mul_of_nonneg_right hdr (by linarith)
  nlinarith

/-- Acemoglu, Proposition 14.3, MS p. 515, **corrected**: under the drastic condition (14.5) and
`ρ < ληβL` (the first half of (14.22)), with `0 < β < 1`, `λ > 1`, `η, L, θ > 0`, the equilibrium
growth rate (14.21) is strictly below the optimal one (14.24): `g* < g^S`. -/
theorem proposition_14_3 {β lam η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hdr : (1 / (1 - β)) ^ ((1 - β) / β) ≤ lam)
    (hgrow : ρ < lam * η * β * L) :
    qualityLadder_g β lam η L ρ θ < qualityLadder_gS β lam η L ρ θ := by
  have hl : 0 < lam - 1 := by linarith
  have hgap := qualityLadder_drastic_gap hβ0 hβ1 hdr
  have hK : 0 < η * β * L := by positivity
  have hnum : lam * η * β * L - ρ < η * (lam - 1) * qualityLadder_a β * β * L - ρ := by
    have := mul_lt_mul_of_pos_right hgap hK
    nlinarith
  unfold qualityLadder_g qualityLadder_gS
  calc (lam * η * β * L - ρ) / (θ + 1 / (lam - 1)) < (lam * η * β * L - ρ) / θ :=
        div_lt_div_of_pos_left (by linarith) hθ (by have : 0 < 1 / (lam - 1) := by positivity
                                                    linarith)
    _ < _ := div_lt_div_of_pos_right hnum hθ

/-- Acemoglu, Proposition 14.3, MS p. 515: **the equilibrium is Pareto suboptimal**: under the
same conditions its growth rate differs from the optimal one. -/
theorem proposition_14_3_suboptimal {β lam η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 1 < lam) (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ)
    (hdr : (1 / (1 - β)) ^ ((1 - β) / β) ≤ lam) (hgrow : ρ < lam * η * β * L) :
    qualityLadder_g β lam η L ρ θ ≠ qualityLadder_gS β lam η L ρ θ :=
  (proposition_14_3 hβ0 hβ1 hlam hη hL hθ hdr hgrow).ne

/-- Acemoglu, Proposition 14.3, MS p. 515, **as printed is false**: within the model (drastic
innovations (14.5), positive growth `ρ < ληβL`), there are no parameters at which the equilibrium
grows faster than the optimum. -/
theorem proposition_14_3_printed_false :
    ¬ ∃ β lam η L ρ θ : ℝ, 0 < β ∧ β < 1 ∧ 1 < lam ∧ 0 < η ∧ 0 < L ∧ 0 < θ ∧
      (1 / (1 - β)) ^ ((1 - β) / β) ≤ lam ∧ ρ < lam * η * β * L ∧
      qualityLadder_gS β lam η L ρ θ < qualityLadder_g β lam η L ρ θ := by
  rintro ⟨β, lam, η, L, ρ, θ, hβ0, hβ1, hlam, hη, hL, hθ, hdr, hgrow, hlt⟩
  exact absurd hlt (not_lt.mpr (proposition_14_3 hβ0 hβ1 hlam hη hL hθ hdr hgrow).le)

/-- Acemoglu, MS p. 515, **the printed example is wrong**: at `θ = 1`, `β = 9/10`, `λ = 13/10`,
`η = L = 1`, `ρ = 38/100`, the drastic condition (14.5) holds (`10^{1/9} ≤ 1.3`), `ρ < ληβL`,
`g* < 0.19`, and `g^S = 0.27·10^{10/9} − 0.38 > 2` (not `≈ 0`), so `g^S > g*`. -/
theorem proposition_14_3_example_printed_false :
    (1 / (1 - 9 / 10 : ℝ)) ^ ((1 - 9 / 10 : ℝ) / (9 / 10)) ≤ 13 / 10 ∧
      (38 / 100 : ℝ) < 13 / 10 * 1 * (9 / 10) * 1 ∧
      qualityLadder_g (9 / 10) (13 / 10) 1 1 (38 / 100) 1 < 19 / 100 ∧
      2 < qualityLadder_gS (9 / 10) (13 / 10) 1 1 (38 / 100) 1 ∧
      qualityLadder_g (9 / 10) (13 / 10) 1 1 (38 / 100) 1 <
        qualityLadder_gS (9 / 10) (13 / 10) 1 1 (38 / 100) 1 := by
  have hgS : 2 < qualityLadder_gS (9 / 10) (13 / 10) 1 1 (38 / 100) 1 := by
    unfold qualityLadder_gS
    have ha : (10 : ℝ) ≤ qualityLadder_a (9 / 10) := by
      rw [qualityLadder_a_eq (by norm_num), show (1 : ℝ) / (1 - 9 / 10) = 10 by norm_num]
      calc (10 : ℝ) = 10 ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ 10 ^ (1 / (9 / 10 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [div_one]
    nlinarith
  have hg : qualityLadder_g (9 / 10) (13 / 10) 1 1 (38 / 100) 1 < 19 / 100 := by
    unfold qualityLadder_g; norm_num
  refine ⟨?_, by norm_num, hg, hgS, by linarith⟩
  rw [show (1 : ℝ) / (1 - 9 / 10) = 10 by norm_num,
    show ((1 : ℝ) - 9 / 10) / (9 / 10) = ((9 : ℕ) : ℝ)⁻¹ by norm_num]
  have hx : 0 ≤ (10 : ℝ) ^ (((9 : ℕ) : ℝ)⁻¹) := by positivity
  have h9 : ((10 : ℝ) ^ (((9 : ℕ) : ℝ)⁻¹)) ^ 9 = 10 := Real.rpow_inv_natCast_pow (by norm_num)
    (by norm_num)
  by_contra hc
  push Not at hc
  have : (13 / 10 : ℝ) ^ 9 < ((10 : ℝ) ^ (((9 : ℕ) : ℝ)⁻¹)) ^ 9 :=
    pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  rw [h9] at this
  norm_num at this

/-- Acemoglu, MS p. 515: **large steps**. As `λ → ∞`, `g^S/g* → a = (1−β)^{−1/β} > 1`. -/
theorem qualityLadder_ratio_tendsto {β η L ρ θ : ℝ} (hβ0 : 0 < β) (hη : 0 < η) (hL : 0 < L)
    (hθ : 0 < θ) :
    Tendsto (fun lam => qualityLadder_gS β lam η L ρ θ / qualityLadder_g β lam η L ρ θ) atTop
      (𝓝 (qualityLadder_a β)) := by
  set K := η * β * L with hKdef
  have hK : 0 < K := by positivity
  set a := qualityLadder_a β
  have hx : Tendsto (fun lam : ℝ => lam⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hy : Tendsto (fun lam : ℝ => (lam - 1)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hnum : Tendsto (fun lam : ℝ => ((1 - lam⁻¹) * (a * K) - ρ * lam⁻¹) * (θ + (lam - 1)⁻¹))
      atTop (𝓝 (((1 - 0) * (a * K) - ρ * 0) * (θ + 0))) :=
    (((tendsto_const_nhds.sub hx).mul_const (a * K)).sub (hx.const_mul ρ)).mul
      (tendsto_const_nhds.add hy)
  have hden : Tendsto (fun lam : ℝ => θ * (K - ρ * lam⁻¹)) atTop (𝓝 (θ * (K - ρ * 0))) :=
    (tendsto_const_nhds.sub (hx.const_mul ρ)).const_mul θ
  have hlim := hnum.div hden (by simp only [mul_zero, sub_zero]; positivity)
  have hval : ((1 - 0) * (a * K) - ρ * 0) * (θ + 0) / (θ * (K - ρ * 0)) = a := by
    simp only [sub_zero, one_mul, mul_zero, add_zero]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (ρ / K + 1))] with lam hlam
  have hl1 : 1 < lam := lt_of_le_of_lt (le_max_left _ _) hlam
  have hl2 : ρ / K + 1 < lam := lt_of_le_of_lt (le_max_right _ _) hlam
  have hlam0 : lam ≠ 0 := by linarith
  have hlm : lam - 1 ≠ 0 := by linarith
  have hρK : ρ < lam * K := by
    have := (div_lt_iff₀ hK).mp (by linarith : ρ / K < lam)
    linarith
  have hd1 : K - ρ * lam⁻¹ ≠ 0 := by
    have : ρ * lam⁻¹ < K := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hd2 : lam * η * β * L - ρ ≠ 0 := by
    have : lam * η * β * L = lam * K := by simp only [hKdef]; ring
    linarith
  simp only [Pi.div_apply]
  unfold qualityLadder_gS qualityLadder_g
  rw [show η * (lam - 1) * a * β * L = (lam - 1) * a * K by simp only [hKdef]; ring,
    show lam * η * β * L = lam * K by simp only [hKdef]; ring]
  rw [show lam * η * β * L = lam * K by simp only [hKdef]; ring] at hd2
  field_simp

end QualityLadderPlanner

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The baseline quality-ladder model: a tax on R&D

Acemoglu, §14.1.5 (MS pp. 515–517). A tax `τ > −1` on R&D spending raises the cost of a unit of
research to `1 + τ`.

* Free entry becomes `ηλV/q = 1 + τ`, i.e. `V(q) = (1+τ)q/(λη)` (`qualityLadder_tax_free_entry`),
  strictly increasing in `τ`: incumbents gain from the tax (`qualityLadder_tax_value_mono`).
* With (14.17), the effective discount rate falls: `r*(τ) + z*(τ) = ληβL/(1+τ)`
  (`qualityLadder_tax_discount`), strictly decreasing in `τ`.
* The growth rate is `g*(τ) = ((1+τ)⁻¹ληβL − ρ)/(θ + (λ−1)⁻¹)` (`qualityLadder_tax_growth`,
  from AKMM `eq_13_66` with `η/(1+τ)` in place of `η`), strictly decreasing in `τ`
  (`qualityLadder_tax_growth_anti`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set

section QualityLadderPolicy

/-- Acemoglu, §14.1.5, MS p. 516: the growth rate under an R&D tax `τ`. -/
noncomputable def qualityLadder_g_tax (β lam η L ρ θ τ : ℝ) : ℝ :=
  ((1 + τ)⁻¹ * (lam * η * β * L) - ρ) / (θ + 1 / (lam - 1))

/-- Acemoglu, §14.1.5, MS p. 516: **free entry with an R&D tax**. Research spending `Z ≥ 0`
costs `(1+τ)Z`; the objective `(ηZ/q)λV − (1+τ)Z` has a positive optimum iff `ηλV/q = 1 + τ`,
and then `V = (1+τ)q/(λη)`. -/
theorem qualityLadder_tax_free_entry {η lam V q Z τ : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (hq : 0 < q) (hZ : 0 < Z) :
    ((∀ Z', 0 ≤ Z' → η * Z' / q * lam * V - (1 + τ) * Z' ≤ η * Z / q * lam * V - (1 + τ) * Z) ↔
      η / q * lam * V = 1 + τ) ∧
    (η / q * lam * V = 1 + τ → V = (1 + τ) * q / (lam * η)) := by
  have key : ∀ Z', η * Z' / q * lam * V - (1 + τ) * Z' = Z' * (η / q * lam * V - (1 + τ)) :=
    fun Z' => by ring
  refine ⟨?_, fun h => ?_⟩
  · simp only [key]
    constructor
    · intro h
      have h0 := h 0 le_rfl
      have h2 := h (2 * Z) (by linarith)
      rw [zero_mul] at h0
      nlinarith
    · intro h Z' _
      rw [h]; simp
  · field_simp
    field_simp at h
    linarith

/-- Acemoglu, §14.1.5, MS p. 516: **the tax raises the value of incumbents**: for `q > 0`,
`V(q) = (1+τ)q/(λη)` is strictly increasing in `τ`. -/
theorem qualityLadder_tax_value_mono {η lam q : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hq : 0 < q) :
    StrictMono (fun τ : ℝ => (1 + τ) * q / (lam * η)) := by
  intro a b hab
  have : 0 < lam * η := mul_pos hlam hη
  apply div_lt_div_of_pos_right _ this
  nlinarith

/-- Acemoglu, §14.1.5, MS p. 516: **the effective discount rate falls**. If `V(q) = βqL/(r + z)`
(14.17) and `V(q) = (1+τ)q/(λη)`, then `r + z = ληβL/(1+τ)`, which is strictly decreasing in
`τ > −1`. -/
theorem qualityLadder_tax_discount {β L η lam q τ rs zs : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (hq : 0 < q) (hτ : -1 < τ) (hrz : 0 < rs + zs)
    (h : β * q * L / (rs + zs) = (1 + τ) * q / (lam * η)) (hK : 0 < lam * η * β * L) :
    rs + zs = lam * η * β * L / (1 + τ) ∧
      StrictAntiOn (fun τ' : ℝ => lam * η * β * L / (1 + τ')) (Ioi (-1)) := by
  have h1τ : 0 < 1 + τ := by linarith
  refine ⟨?_, fun a ha b hb hab => ?_⟩
  · rw [eq_div_iff h1τ.ne']
    field_simp at h
    linarith
  · simp only [mem_Ioi] at ha hb
    exact div_lt_div_of_pos_left hK (by linarith) (by linarith)

/-- Acemoglu, §14.1.5, MS p. 516: **the growth rate under an R&D tax**. If
`r + z = ληβL/(1+τ)`, `r = θg + ρ` and `g = (λ−1)z` (`λ > 1`, `θ > 0`, `τ > −1`), then
`g = ((1+τ)⁻¹ληβL − ρ)/(θ + (λ−1)⁻¹)` (AKMM `eq_13_66` with R&D productivity `η/(1+τ)`). -/
theorem qualityLadder_tax_growth {β lam η L ρ θ τ rs zs gs : ℝ} (hlam : 1 < lam) (hθ : 0 < θ)
    (hτ : -1 < τ) (h18 : rs + zs = lam * η * β * L / (1 + τ)) (h19 : rs = θ * gs + ρ)
    (h20 : gs = (lam - 1) * zs) : gs = qualityLadder_g_tax β lam η L ρ θ τ := by
  have h1τ : 0 < 1 + τ := by linarith
  have h18' : rs + zs = lam * (η / (1 + τ)) * (β * L) := by rw [h18]; field_simp
  have h := (AKMM.Growth.eq_13_66 hlam hθ h18' h19 h20).1
  rw [h]
  unfold qualityLadder_g_tax
  congr 1
  field_simp

/-- Acemoglu, §14.1.5, MS p. 516: **the growth rate is strictly decreasing in the tax**: with
`ληβL > 0`, `λ > 1`, `θ > 0`, `τ ↦ g*(τ)` is strictly decreasing on `(−1, ∞)`. -/
theorem qualityLadder_tax_growth_anti {β lam η L ρ θ : ℝ} (hlam : 1 < lam) (hθ : 0 < θ)
    (hK : 0 < lam * η * β * L) :
    StrictAntiOn (fun τ => qualityLadder_g_tax β lam η L ρ θ τ) (Ioi (-1)) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have hl : 0 < lam - 1 := by linarith
  have hd : 0 < θ + 1 / (lam - 1) := by positivity
  unfold qualityLadder_g_tax
  apply div_lt_div_of_pos_right _ hd
  have : (1 + b)⁻¹ < (1 + a)⁻¹ := inv_strictAntiOn (by simp only [mem_Ioi]; linarith)
    (by simp only [mem_Ioi]; linarith) (by linarith)
  nlinarith

/-- With no tax, `g*(0)` is the laissez-faire rate (14.21). -/
theorem qualityLadder_g_tax_zero (β lam η L ρ θ : ℝ) :
    qualityLadder_g_tax β lam η L ρ θ 0 = qualityLadder_g β lam η L ρ θ := by
  unfold qualityLadder_g_tax qualityLadder_g
  simp

end QualityLadderPolicy

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Exercises on the baseline quality-ladder model

Acemoglu, Exercises 14.5, 14.8, 14.9, 14.10, 14.12 and 14.14 (MS pp. 556–558), each at the level
of the static block and the balanced-growth algebra.

* A comparison lemma: if `(λ−1)a > λ` and `ρ < λK`, the equilibrium rate
  `(λK − ρ)/(θ + (λ−1)⁻¹)` is below the planner's `((λ−1)aK − ρ)/θ`
  (`qualityLadder_growth_comparison`).
* Ex 14.5: with `q^{ζ₁}x^{1−β}`, cost `ψq^{ζ₂}` and R&D rate `η/q^{ζ₃}`, the monopolist's price,
  quantity and profit (`exercise_14_5_static`); the flow-to-value ratio `π(q)/V(q)` is
  `ηβLλ^{ζ₃}q^{ζ₂ + (ζ₁−ζ₂)/β − ζ₃}` (`exercise_14_5_ratio`), the same on every line iff
  `ζ₃ = ζ₂ + (ζ₁−ζ₂)/β` (`exercise_14_5`).
* Ex 14.8 (λ below (14.5)): (1) the limit price is the best feasible price
  (`exercise_14_8_1`); (2) its profit per unit of quality `π̃` and the BGP growth rate
  (`exercise_14_8_2`); (3) **the equilibrium still grows more slowly than the optimum**:
  `λπ̃ < (λ−1)aβL` for every `λ > 1` (`exercise_14_8_3`); (4) with the monopoly markup instead,
  profit and growth are strictly higher (`exercise_14_8_4`); (5) an incumbent with a large R&D
  advantage does R&D (`exercise_14_8_5`).
* Ex 14.9 (1): with `(qx)^{1−β}`, the monopoly quantity is `L/q`, profit is `βL` and output is
  `L/(1−β)` whatever the qualities: quality improvements do not raise output, so no balanced path
  with growth exists (`exercise_14_9_1`).
* Ex 14.10: with R&D rate `η/q^φ` (`φ > 1`) and labour growing at `n`, free entry and (14.12) give
  `r + z = λ^φηβLq^{1−φ}` (`exercise_14_10_rate`), constant on a balanced path iff
  `g = n/(φ−1)` (`exercise_14_10`): no scale effect.
* Ex 14.12 (cost-reducing innovations): the monopolist's problem with marginal cost `MC`
  (`exercise_14_12_static`); profit is linear in `q̃ = MC^{−(1−β)/β}` and an innovation multiplies
  `q̃` by `λ̃ = λ^{(1−β)/β}` (`exercise_14_12_step`); innovations are drastic iff `λ ≥ 1/(1−β)` iff
  `λ̃` satisfies (14.5) (`exercise_14_12_drastic`); the BGP rate (`exercise_14_12_bgp`); no
  excessive innovation under drastic innovations (`exercise_14_12_4`).
* Ex 14.14 (random step `λ ~ H`): `E[λ]` is at least the lower end of the support
  (`exercise_14_14_mean`); the BGP rate with `E[λ]` in place of `λ` (`exercise_14_14_bgp`); no
  transitional dynamics (`exercise_14_14_4`); and
  no excessive innovation when the support lies above the drastic threshold
  (`exercise_14_14_5`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory

section QualityLadderExercises

/-- **Growth comparison**: if `(λ−1)a > λ`, `K > 0`, `θ > 0` and `ρ < λK`, then
`(λK − ρ)/(θ + (λ−1)⁻¹) < ((λ−1)aK − ρ)/θ`. -/
theorem qualityLadder_growth_comparison {K lam a θ ρ : ℝ} (hK : 0 < K) (hlam : 1 < lam)
    (hθ : 0 < θ) (hgap : lam < (lam - 1) * a) (hgrow : ρ < lam * K) :
    (lam * K - ρ) / (θ + 1 / (lam - 1)) < ((lam - 1) * a * K - ρ) / θ := by
  have hl : 0 < lam - 1 := by linarith
  have hnum : lam * K - ρ < (lam - 1) * a * K - ρ := by nlinarith
  have h1 : 0 < 1 / (lam - 1) := by positivity
  calc (lam * K - ρ) / (θ + 1 / (lam - 1)) < (lam * K - ρ) / θ :=
        div_lt_div_of_pos_left (by linarith) hθ (by linarith)
    _ < _ := div_lt_div_of_pos_right hnum hθ

/-- Acemoglu, Exercise 14.5, MS p. 556: **the monopolist with general exponents**. With inverse
demand from `(1−β)⁻¹q^{ζ₁}x^{1−β}L^β` and marginal cost `(1−β)q^{ζ₂}`, the profit
`q^{ζ₁}L^βx^{1−β} − (1−β)q^{ζ₂}x` is maximised over `x ≥ 0` at
`x* = (q^{ζ₁}/q^{ζ₂})^{1/β}L = q^{(ζ₁−ζ₂)/β}L`, the price is `q^{ζ₂}`, and profit is
`βq^{ζ₂}x* = βq^{ζ₂+(ζ₁−ζ₂)/β}L` (AKMM `eq_13_33`). -/
theorem exercise_14_5_static {β ζ1 ζ2 q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hL : 0 < L) (hx : 0 ≤ x) :
    q ^ ζ1 * L ^ β * x ^ (1 - β) - (1 - β) * q ^ ζ2 * x ≤
        q ^ ζ1 * L ^ β * (q ^ ((ζ1 - ζ2) / β) * L) ^ (1 - β) -
          (1 - β) * q ^ ζ2 * (q ^ ((ζ1 - ζ2) / β) * L) ∧
      q ^ ζ1 * L ^ β * (q ^ ((ζ1 - ζ2) / β) * L) ^ (-β) = q ^ ζ2 ∧
      q ^ ζ2 * (q ^ ((ζ1 - ζ2) / β) * L) - (1 - β) * q ^ ζ2 * (q ^ ((ζ1 - ζ2) / β) * L) =
        β * q ^ (ζ2 + (ζ1 - ζ2) / β) * L := by
  have h1β : 0 < 1 - β := by linarith
  have hm : AKMM.Growth.romerXMon (q ^ ζ1) β ((1 - β) * q ^ ζ2) L = q ^ ((ζ1 - ζ2) / β) * L := by
    unfold AKMM.Growth.romerXMon AKMM.Growth.romerX
    have : q ^ ζ1 * (1 - β) / ((1 - β) * q ^ ζ2) = q ^ (ζ1 - ζ2) := by
      rw [Real.rpow_sub hq]; field_simp
    rw [this, ← Real.rpow_mul hq.le, mul_one_div]
  have h := AKMM.Growth.eq_13_33 (A := q ^ ζ1) (φ := β) (ψ := (1 - β) * q ^ ζ2) (Ly := L)
    (x := x) (by positivity) hβ0 hβ1 (by positivity) hL hx
  rw [hm] at h
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.2]; field_simp
  · rw [Real.rpow_add hq]; ring

/-- Acemoglu, Exercise 14.5, MS p. 556: **the flow-to-value ratio**. With free entry for a line
of target quality `q` (R&D rate `η/(q/λ)^{ζ₃}` per unit), `V(q) = (q/λ)^{ζ₃}/η`, and the HJB
equation (14.12) on a balanced path makes `r + z = π(q)/V(q)`; this ratio is
`ηβLλ^{ζ₃}q^{ζ₂+(ζ₁−ζ₂)/β−ζ₃}`. -/
theorem exercise_14_5_ratio {β ζ1 ζ2 ζ3 q L η lam : ℝ} (hq : 0 < q) (hη : 0 < η)
    (hlam : 0 < lam) :
    β * q ^ (ζ2 + (ζ1 - ζ2) / β) * L / ((q / lam) ^ ζ3 / η) =
      η * β * L * lam ^ ζ3 * q ^ (ζ2 + (ζ1 - ζ2) / β - ζ3) := by
  rw [Real.div_rpow hq.le hlam.le, Real.rpow_sub hq]
  have : 0 < q ^ ζ3 := by positivity
  have : 0 < lam ^ ζ3 := by positivity
  field_simp

/-- Acemoglu, Exercise 14.5, MS p. 556: **balanced growth**. The ratio `π(q)/V(q)` (hence
`r + z`) is the same on every line, for all qualities `q > 0`, iff the exponent
`ζ₂ + (ζ₁−ζ₂)/β − ζ₃` vanishes, i.e. `βζ₃ = ζ₁ − (1−β)ζ₂`; the baseline `ζ₁ = ζ₂ = ζ₃ = 1` is
such a case. -/
theorem exercise_14_5 {β ζ1 ζ2 ζ3 : ℝ} :
    (∀ q : ℝ, 0 < q → q ^ (ζ2 + (ζ1 - ζ2) / β - ζ3) = 1) ↔ ζ2 + (ζ1 - ζ2) / β - ζ3 = 0 := by
  constructor
  · intro h
    have h2 := h 2 two_pos
    have := congrArg Real.log h2
    rw [Real.log_rpow two_pos, Real.log_one] at this
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' (Real.log_pos one_lt_two).ne'
  · intro h q _
    rw [h, Real.rpow_zero]

/-- Acemoglu, Exercise 14.5, MS p. 556: the baseline exponents `ζ₁ = ζ₂ = ζ₃ = 1` satisfy the
balanced-growth restriction. -/
theorem exercise_14_5_baseline (β : ℝ) : (1 : ℝ) + (1 - 1) / β - 1 = 0 := by ring

/-- The limit-price profit per unit of quality and labour,
`π̃ = (1−β)^{1−1/β}(μ_L − 1)μ_L^{−1/β}` with the limit markup `μ_L = λ^{β/(1−β)}`, times `L`. -/
noncomputable def qualityLadder_limitProfit (β lam L : ℝ) : ℝ :=
  (1 - β) ^ (1 - 1 / β) * AKMM.Growth.qlMarkupProfit β (lam ^ (β / (1 - β))) * L

/-- Acemoglu, Exercise 14.8 (1), MS p. 556: **monopolists set the limit price**. If (14.5) fails,
`1 ≤ λ < (1/(1−β))^{(1−β)/β}`, then the limit markup `λ^{β/(1−β)}` lies in `[1, 1/(1−β))`; a
markup `μ` keeps the previous vintage (sold at cost) out iff `μ ≤ λ^{β/(1−β)}` (AKMM
`eq_13_A_26`); and since profit `∝ (μ−1)μ^{−1/β}` is strictly increasing on `[1, 1/(1−β)]`
(AKMM `eq_13_A_27`), the limit markup is the best feasible one. -/
theorem exercise_14_8_1 {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 ≤ lam)
    (hnd : lam < (1 / (1 - β)) ^ ((1 - β) / β)) :
    1 ≤ lam ^ (β / (1 - β)) ∧ lam ^ (β / (1 - β)) < 1 / (1 - β) ∧
      ∀ μ, 1 ≤ μ → μ < lam ^ (β / (1 - β)) →
        AKMM.Growth.qlMarkupProfit β μ < AKMM.Growth.qlMarkupProfit β (lam ^ (β / (1 - β))) := by
  have h1β : 0 < 1 - β := by linarith
  have hlam0 : 0 < lam := by linarith
  have hlt : lam ^ (β / (1 - β)) < 1 / (1 - β) := by
    by_contra hc
    push Not at hc
    exact absurd ((AKMM.Growth.eq_13_64 hβ0 hβ1 hlam0).mp hc) (not_le.mpr hnd)
  have h1 : 1 ≤ lam ^ (β / (1 - β)) := Real.one_le_rpow hlam (by positivity)
  refine ⟨h1, hlt, fun μ hμ hμl => ?_⟩
  exact (AKMM.Growth.eq_13_A_27 hβ0 hβ1).1 ⟨hμ, by linarith⟩ ⟨h1, hlt.le⟩ hμl

/-- Acemoglu, Exercise 14.8 (2), MS p. 556: **profit under the limit price and the BGP**. At
the price `p = (1−β)μq` with markup `μ > 0`, demand `x = (q/p)^{1/β}L` (14.4) gives profit
`(p − (1−β)q)x = (1−β)^{1−1/β}(μ−1)μ^{−1/β}qL`; with `μ = λ^{β/(1−β)}` this is `π̃q`. If
`r + z = ληπ̃`, `r = θg + ρ` and `g = (λ−1)z`, then `g = (ληπ̃ − ρ)/(θ + (λ−1)⁻¹)` (AKMM
`eq_13_66`). -/
theorem exercise_14_8_2 {β μ q L : ℝ} (hβ1 : β < 1) (hμ : 0 < μ) (hq : 0 < q) :
    ((1 - β) * μ * q - (1 - β) * q) * ((q / ((1 - β) * μ * q)) ^ (1 / β) * L) =
      (1 - β) ^ (1 - 1 / β) * AKMM.Growth.qlMarkupProfit β μ * q * L ∧
    ∀ {lam η ρ θ rs zs gs : ℝ}, 1 < lam → 0 < θ →
      rs + zs = lam * η * qualityLadder_limitProfit β lam L → rs = θ * gs + ρ →
        gs = (lam - 1) * zs →
          gs = (lam * η * qualityLadder_limitProfit β lam L - ρ) / (θ + 1 / (lam - 1)) := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, fun hlam hθ h18 h19 h20 => (AKMM.Growth.eq_13_66 hlam hθ h18 h19 h20).1⟩
  have e : q / ((1 - β) * μ * q) = ((1 - β) * μ)⁻¹ := by field_simp
  rw [e, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    Real.mul_rpow h1β.le hμ.le]
  unfold AKMM.Growth.qlMarkupProfit
  rw [Real.rpow_sub h1β, Real.rpow_one, Real.rpow_neg h1β.le]
  field_simp

/-- `λπ̃ = (1−β)aL(1 − λ^{−β/(1−β)})`. -/
theorem qualityLadder_limitProfit_closed {β lam L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) :
    lam * qualityLadder_limitProfit β lam L =
      (1 - β) * qualityLadder_a β * L * (1 - lam ^ (-(β / (1 - β)))) := by
  have h1β : 0 < 1 - β := by linarith
  have h1β' : (1 - β) ≠ 0 := h1β.ne'
  set k := β / (1 - β) with hk
  unfold qualityLadder_limitProfit AKMM.Growth.qlMarkupProfit qualityLadder_a
  have e1 : (lam ^ k) ^ (-(1 / β)) = lam ^ (-(1 / (1 - β))) := by
    rw [← Real.rpow_mul hlam.le]
    congr 1
    simp only [hk]
    field_simp
  have e2 : lam * lam ^ (-(1 / (1 - β))) = lam ^ (-k) := by
    nth_rewrite 1 [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam]
    congr 1
    simp only [hk]
    field_simp
    ring
  have e3 : lam ^ k * lam ^ (-k) = 1 := by
    rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
  have e4 : (1 - β) ^ (1 - 1 / β) = (1 - β) * (1 - β) ^ (-(1 / β)) := by
    rw [Real.rpow_sub h1β, Real.rpow_one, Real.rpow_neg h1β.le, div_eq_mul_inv]
  rw [e1, e4]
  calc lam * ((1 - β) * (1 - β) ^ (-(1 / β)) * ((lam ^ k - 1) * lam ^ (-(1 / (1 - β)))) * L)
      = (1 - β) * (1 - β) ^ (-(1 / β)) * L * ((lam ^ k - 1) *
          (lam * lam ^ (-(1 / (1 - β))))) := by ring
    _ = (1 - β) * (1 - β) ^ (-(1 / β)) * L * (lam ^ k * lam ^ (-k) - lam ^ (-k)) := by
          rw [e2]; ring
    _ = _ := by rw [e3]

/-- Acemoglu, Exercise 14.8 (3), MS p. 556: **the comparison does not change**. The planner's
problem is the same as in the drastic case, and for every `λ > 1` (drastic or not)
`λπ̃ < (λ−1)aβL`, since `1 − λ^{−k} < k(λ−1)` with `k = β/(1−β)` (`λ^{−k} ≥ 1 − k log λ` and
`log λ < λ − 1`). Hence with limit pricing too the equilibrium grows strictly more slowly than
the optimum whenever it grows (`ρ < ληπ̃`). -/
theorem exercise_14_8_3 {β lam η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ)
    (hgrow : ρ < lam * η * qualityLadder_limitProfit β lam L) :
    lam * qualityLadder_limitProfit β lam L < (lam - 1) * qualityLadder_a β * β * L ∧
      (lam * η * qualityLadder_limitProfit β lam L - ρ) / (θ + 1 / (lam - 1)) <
        qualityLadder_gS β lam η L ρ θ := by
  have h1β : 0 < 1 - β := by linarith
  have hlam0 : 0 < lam := by linarith
  set k := β / (1 - β) with hk
  have hk0 : 0 < k := by positivity
  have hbern : 1 - lam ^ (-k) < k * (lam - 1) := by
    have h1 : 1 - k * Real.log lam ≤ lam ^ (-k) := by
      rw [Real.rpow_def_of_pos hlam0]
      have := Real.add_one_le_exp (Real.log lam * -k)
      linarith
    have h2 : Real.log lam < lam - 1 := Real.log_lt_sub_one_of_pos hlam0 (by linarith)
    nlinarith
  have ha := qualityLadder_a_gt_one hβ0 hβ1
  have hclosed := qualityLadder_limitProfit_closed (L := L) hβ0 hβ1 hlam0
  have hmain : lam * qualityLadder_limitProfit β lam L < (lam - 1) * qualityLadder_a β * β * L := by
    rw [hclosed]
    have : (1 - β) * (1 - lam ^ (-k)) < (lam - 1) * β := by
      have e : (1 - β) * (k * (lam - 1)) = (lam - 1) * β := by
        simp only [hk]; field_simp
      nlinarith
    have hp : 0 < qualityLadder_a β * L := by positivity
    nlinarith
  refine ⟨hmain, ?_⟩
  unfold qualityLadder_gS
  have hl : 0 < lam - 1 := by linarith
  have h1 : 0 < 1 / (lam - 1) := by positivity
  have hnum : lam * η * qualityLadder_limitProfit β lam L - ρ <
      η * (lam - 1) * qualityLadder_a β * β * L - ρ := by nlinarith
  calc (lam * η * qualityLadder_limitProfit β lam L - ρ) / (θ + 1 / (lam - 1)) <
        (lam * η * qualityLadder_limitProfit β lam L - ρ) / θ :=
        div_lt_div_of_pos_left (by linarith) hθ (by linarith)
    _ < _ := div_lt_div_of_pos_right hnum hθ

/-- Acemoglu, Exercise 14.8 (4), MS p. 556: **removing the previous vintage raises growth**. If
(14.5) fails (`1 < λ < (1/(1−β))^{(1−β)/β}`), the limit-price profit is strictly below the
monopoly profit, `π̃ < βL`, so the BGP growth rate with the monopoly markup,
`(ληβL − ρ)/(θ + (λ−1)⁻¹)`, is strictly higher than with the limit price. -/
theorem exercise_14_8_4 {β lam η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 1 < lam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hnd : lam < (1 / (1 - β)) ^ ((1 - β) / β)) :
    qualityLadder_limitProfit β lam L < β * L ∧
      (lam * η * qualityLadder_limitProfit β lam L - ρ) / (θ + 1 / (lam - 1)) <
        qualityLadder_g β lam η L ρ θ := by
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨h1, hlt, -⟩ := exercise_14_8_1 hβ0 hβ1 hlam.le hnd
  have hm : (1 : ℝ) ≤ 1 / (1 - β) := by rw [le_div_iff₀ h1β]; linarith
  have hP := (AKMM.Growth.eq_13_A_27 hβ0 hβ1).1 ⟨h1, hlt.le⟩ ⟨hm, le_rfl⟩ hlt
  have hmon : (1 - β) ^ (1 - 1 / β) * AKMM.Growth.qlMarkupProfit β (1 / (1 - β)) = β := by
    unfold AKMM.Growth.qlMarkupProfit
    rw [one_div (1 - β), Real.inv_rpow h1β.le, ← Real.rpow_neg h1β.le, neg_neg,
      Real.rpow_sub h1β, Real.rpow_one]
    have : 0 < (1 - β) ^ (1 / β) := by positivity
    field_simp
    ring
  have hc : 0 < (1 - β) ^ (1 - 1 / β) := by positivity
  have hπ : qualityLadder_limitProfit β lam L < β * L := by
    unfold qualityLadder_limitProfit
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hP hc) hL
    rw [hmon] at this
    exact this
  refine ⟨hπ, ?_⟩
  unfold qualityLadder_g
  have hl : 0 < lam - 1 := by linarith
  apply div_lt_div_of_pos_right _ (by positivity)
  have : lam * η * qualityLadder_limitProfit β lam L < lam * η * (β * L) :=
    mul_lt_mul_of_pos_left hπ (by positivity)
  linarith

/-- Acemoglu, Exercise 14.8 (5), MS p. 556: **an incumbent with a large R&D advantage does
R&D**. If entrants are indifferent (`ηλV/q = 1`, `V > 0`) and an incumbent's own innovation is
worth at least `(λ−1)V` (it moves at least one rung ahead of its own current value), then with
success rate `φη/q`, `φ > λ/(λ−1)`, every `Z > 0` earns a strictly positive return. -/
theorem exercise_14_8_5 {η lam V q φ G : ℝ} (hη : 0 < η) (hlam : 1 < lam) (hq : 0 < q)
    (hfoc : η / q * lam * V = 1) (hG : (lam - 1) * V ≤ G) (hφ : lam / (lam - 1) < φ) :
    ∀ Z, 0 < Z → 0 < φ * η * Z / q * G - Z := by
  intro Z hZ
  have hφ0 : 0 < φ := lt_trans (by have : 0 < lam - 1 := by linarith
                                   positivity) hφ
  have h := (exercise_14_1_2 (φ := φ) hlam hfoc).2 hφ Z hZ
  have hmono : φ * η * Z / q * ((lam - 1) * V) ≤ φ * η * Z / q * G :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  have e : φ * η * Z / q * (lam - 1) * V = φ * η * Z / q * ((lam - 1) * V) := by ring
  linarith

/-- Acemoglu, Exercise 14.9 (1), MS pp. 556–557: **no balanced growth with `(qx)^{1−β}`**. With
inverse demand from `(1−β)⁻¹(qx)^{1−β}L^β` and cost `(1−β)q`, the monopolist's profit
`q^{1−β}L^βx^{1−β} − (1−β)qx` is maximised at `x = L/q` (AKMM `eq_13_33`), where profit is `βL`
and the line's output term `(qx)^{1−β}L^β = L` does not depend on `q`; so output
`Y = (1−β)⁻¹∫_0^1 (q x)^{1−β}L^β = L/(1−β)` is the same for every quality profile, and no
balanced path with growing output exists. -/
theorem exercise_14_9_1 {β q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q) (hL : 0 < L)
    (hx : 0 ≤ x) :
    q ^ (1 - β) * L ^ β * x ^ (1 - β) - (1 - β) * q * x ≤
        q ^ (1 - β) * L ^ β * (L / q) ^ (1 - β) - (1 - β) * q * (L / q) ∧
      q * (L / q) - (1 - β) * q * (L / q) = β * L ∧
      (q * (L / q)) ^ (1 - β) * L ^ β = L ∧
      (∀ Y0 g : ℝ, (∀ t : ℝ, Y0 * Real.exp (g * t) = L / (1 - β)) → g = 0) := by
  have h1β : 0 < 1 - β := by linarith
  have hm : AKMM.Growth.romerXMon (q ^ (1 - β)) β ((1 - β) * q) L = L / q := by
    unfold AKMM.Growth.romerXMon AKMM.Growth.romerX
    have : q ^ (1 - β) * (1 - β) / ((1 - β) * q) = q ^ (-β) := by
      rw [show -β = (1 - β) - 1 by ring, Real.rpow_sub_one hq.ne']; field_simp
    rw [this, ← Real.rpow_mul hq.le, show -β * (1 / β) = -1 by field_simp, Real.rpow_neg_one]
    ring
  have h := AKMM.Growth.eq_13_33 (A := q ^ (1 - β)) (φ := β) (ψ := (1 - β) * q) (Ly := L)
    (x := x) (by positivity) hβ0 hβ1 (by positivity) hL hx
  rw [hm] at h
  refine ⟨h.1, by field_simp; ring, ?_, fun Y0 g hY => ?_⟩
  · rw [show q * (L / q) = L by field_simp, ← Real.rpow_add hL, show 1 - β + β = 1 by ring,
      Real.rpow_one]
  · have h0 := hY 0
    have h1 := hY 1
    simp only [mul_zero, Real.exp_zero, mul_one] at h0 h1
    rw [h0] at h1
    have hne : L / (1 - β) ≠ 0 := by positivity
    have : Real.exp g = 1 := by
      have := mul_left_cancel₀ hne (h1.trans (mul_one _).symm)
      exact this
    exact Real.exp_eq_one_iff g |>.mp this

/-- Acemoglu, Exercise 14.10, MS p. 557: **the replacement rate with `η/q^φ`**. Free entry for a
line of target quality `q` (R&D rate `η/(q/λ)^φ` per unit) gives `V(q) = (q/λ)^φ/η`, and with
`V` constant for the incumbent, (14.12) gives `r + z = βqL/V(q) = λ^φηβLq^{1−φ}`. -/
theorem exercise_14_10_rate {β q L η lam φ : ℝ} (hq : 0 < q) (hη : 0 < η) (hlam : 0 < lam) :
    β * q * L / ((q / lam) ^ φ / η) = lam ^ φ * η * β * L * q ^ (1 - φ) := by
  rw [Real.div_rpow hq.le hlam.le, Real.rpow_sub hq, Real.rpow_one]
  have : 0 < q ^ φ := by positivity
  have : 0 < lam ^ φ := by positivity
  field_simp

/-- Acemoglu, Exercise 14.10, MS p. 557: **no scale effect**. With `φ > 1`, labour
`L = L₀e^{nt}` and quality `Q = Q₀e^{gt}` (`L₀, Q₀ > 0`), the replacement rate
`λ^φηβLQ^{1−φ}` is constant over time iff `g = n/(φ−1)`: growth is pinned down by population
growth, not by the scale `L₀`, and per-capita income (∝ `Q`) grows iff `n > 0`. -/
theorem exercise_14_10 {n g φ L0 Q0 : ℝ} (hφ : 1 < φ) (hL0 : 0 < L0) (hQ0 : 0 < Q0) :
    (∀ t : ℝ, L0 * Real.exp (n * t) * (Q0 * Real.exp (g * t)) ^ (1 - φ) = L0 * Q0 ^ (1 - φ)) ↔
      g = n / (φ - 1) := by
  have hφ1 : (φ - 1) ≠ 0 := by linarith
  have e : ∀ t : ℝ, L0 * Real.exp (n * t) * (Q0 * Real.exp (g * t)) ^ (1 - φ) =
      L0 * Q0 ^ (1 - φ) * Real.exp ((n + (1 - φ) * g) * t) := fun t => by
    rw [Real.mul_rpow hQ0.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
      mul_left_comm (Real.exp (n * t)), ← Real.exp_add]
    ring_nf
  have hc : 0 < L0 * Q0 ^ (1 - φ) := by positivity
  simp only [e]
  constructor
  · intro h
    have h1 := h 1
    rw [mul_one] at h1
    have : Real.exp (n + (1 - φ) * g) = 1 := by
      have := mul_left_cancel₀ hc.ne' (h1.trans (mul_one _).symm)
      exact this
    have h0 := (Real.exp_eq_one_iff _).mp this
    field_simp
    linarith
  · intro h t
    have : n + (1 - φ) * g = 0 := by rw [h]; field_simp; ring
    rw [this, zero_mul, Real.exp_zero, mul_one]

/-- Acemoglu, Exercise 14.12, MS p. 557: **the monopolist with cost-reducing innovations**. With
inverse demand from `(1−β)⁻¹x^{1−β}L^β` and marginal cost `MC > 0`, the profit
`L^βx^{1−β} − MC·x` is maximised at `x = ((1−β)/MC)^{1/β}L`, the price is `MC/(1−β)`, and
profit is `β((1−β)/MC)^{(1−β)/β}L` (AKMM `eq_13_33`, `eq_13_34` with `A = 1`, `ψ = MC`). -/
theorem exercise_14_12_static {β MC L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hMC : 0 < MC)
    (hL : 0 < L) (hx : 0 ≤ x) :
    1 * L ^ β * x ^ (1 - β) - MC * x ≤
        1 * L ^ β * AKMM.Growth.romerXMon 1 β MC L ^ (1 - β) -
          MC * AKMM.Growth.romerXMon 1 β MC L ∧
      1 * L ^ β * AKMM.Growth.romerXMon 1 β MC L ^ (-β) = MC / (1 - β) ∧
      MC / (1 - β) * AKMM.Growth.romerXMon 1 β MC L - MC * AKMM.Growth.romerXMon 1 β MC L =
        β * ((1 - β) / MC) ^ ((1 - β) / β) * L := by
  have h := AKMM.Growth.eq_13_33 (A := 1) (φ := β) (ψ := MC) (Ly := L) (x := x) one_pos hβ0
    hβ1 hMC hL hx
  refine ⟨h.1, h.2, ?_⟩
  rw [AKMM.Growth.eq_13_34 one_pos hβ1 hMC]
  unfold AKMM.Growth.romerX
  rw [show 1 / β - 1 = (1 - β) / β by field_simp]
  ring_nf

/-- Acemoglu, Exercise 14.12, MS p. 557: **cost reduction as quality**. With
`q̃ = MC^{−(1−β)/β}`, monopoly profit `β((1−β)/MC)^{(1−β)/β}L` equals
`β(1−β)^{(1−β)/β}q̃L` (linear in `q̃`), and an innovation `MC ↦ MC/λ` multiplies `q̃` by
`λ̃ = λ^{(1−β)/β}`. -/
theorem exercise_14_12_step {β MC L lam : ℝ} (hβ1 : β < 1) (hMC : 0 < MC)
    (hlam : 0 < lam) :
    β * ((1 - β) / MC) ^ ((1 - β) / β) * L =
        β * (1 - β) ^ ((1 - β) / β) * MC ^ (-((1 - β) / β)) * L ∧
      (MC / lam) ^ (-((1 - β) / β)) = lam ^ ((1 - β) / β) * MC ^ (-((1 - β) / β)) := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, ?_⟩
  · rw [Real.div_rpow h1β.le hMC.le, Real.rpow_neg hMC.le]
    ring
  · rw [Real.div_rpow hMC.le hlam.le, Real.rpow_neg hlam.le, div_inv_eq_mul, mul_comm]

/-- Acemoglu, Exercise 14.12, MS p. 557: **drastic cost reductions**. The innovator's monopoly
price `(MC/λ)/(1−β)` is at most the previous producer's marginal cost `MC` (so it can charge
the monopoly price) iff `λ ≥ 1/(1−β)`, iff `λ̃ = λ^{(1−β)/β}` satisfies (14.5). -/
theorem exercise_14_12_drastic {β MC lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hMC : 0 < MC)
    (hlam : 0 < lam) :
    (MC / lam / (1 - β) ≤ MC ↔ 1 / (1 - β) ≤ lam) ∧
      (1 / (1 - β) ≤ lam ↔ (1 / (1 - β)) ^ ((1 - β) / β) ≤ lam ^ ((1 - β) / β)) := by
  have h1β : 0 < 1 - β := by linarith
  have he : 0 < (1 - β) / β := by positivity
  refine ⟨?_, ⟨fun h => Real.rpow_le_rpow (by positivity) h he.le, fun h => ?_⟩⟩
  · rw [div_div, div_le_iff₀ (by positivity), div_le_iff₀ h1β]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · by_contra hc
    push Not at hc
    exact absurd h (not_le.mpr (Real.rpow_lt_rpow hlam.le hc he))

/-- Acemoglu, Exercise 14.12 (3), MS p. 557: **the BGP growth rate**. With profit `π̄q̃`,
`π̄ = β(1−β)^{(1−β)/β}L`, step `λ̃ > 1` and an innovation possibilities frontier with rate
`ηZ/q̃`, free entry and (14.12) give `r + z = λ̃ηπ̄`; with the Euler equation and
`g = (λ̃−1)z`, `g = (λ̃ηπ̄ − ρ)/(θ + (λ̃−1)⁻¹)` (AKMM `eq_13_66`). -/
theorem exercise_14_12_bgp {lt η πb θ ρ rs zs gs : ℝ} (hlt : 1 < lt) (hθ : 0 < θ)
    (h18 : rs + zs = lt * η * πb) (h19 : rs = θ * gs + ρ) (h20 : gs = (lt - 1) * zs) :
    gs = (lt * η * πb - ρ) / (θ + 1 / (lt - 1)) :=
  (AKMM.Growth.eq_13_66 hlt hθ h18 h19 h20).1

/-- Acemoglu, Exercise 14.12 (4), MS p. 557: **no excessive innovation** with drastic cost
reductions. The planner's net output per unit of `q̃` is `βL/(1−β) = aπ̄` (with
`π̄ = β(1−β)^{(1−β)/β}L`), so the planner grows at `(η(λ̃−1)aπ̄ − ρ)/θ`; under (14.5) for `λ̃`
and `ρ < λ̃ηπ̄`, this exceeds the equilibrium rate. -/
theorem exercise_14_12_4 {β lt η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlt : 1 < lt)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hdr : (1 / (1 - β)) ^ ((1 - β) / β) ≤ lt)
    (hgrow : ρ < lt * (η * (β * (1 - β) ^ ((1 - β) / β) * L))) :
    qualityLadder_a β * (β * (1 - β) ^ ((1 - β) / β) * L) = β * L / (1 - β) ∧
      (lt * (η * (β * (1 - β) ^ ((1 - β) / β) * L)) - ρ) / (θ + 1 / (lt - 1)) <
        ((lt - 1) * qualityLadder_a β * (η * (β * (1 - β) ^ ((1 - β) / β) * L)) - ρ) / θ := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, qualityLadder_growth_comparison (by positivity) hlt hθ
    (qualityLadder_drastic_gap hβ0 hβ1 hdr) hgrow⟩
  rw [qualityLadder_a_eq hβ1, one_div (1 - β), Real.inv_rpow h1β.le]
  have e : (1 - β) ^ ((1 - β) / β) = (1 - β) ^ (1 / β) / (1 - β) := by
    rw [show (1 - β) / β = 1 / β - 1 by field_simp, Real.rpow_sub_one h1β.ne']
  rw [e]
  have : 0 < (1 - β) ^ (1 / β) := by positivity
  field_simp

/-- Acemoglu, Exercise 14.14, MS p. 558: **the mean step**. If the step `λ` is distributed by a
probability measure `H` with `λ ≥ λ_min` almost surely and `λ` integrable, then
`E[λ] = ∫λ dH ≥ λ_min`. -/
theorem exercise_14_14_mean {H : Measure ℝ} [IsProbabilityMeasure H] {lmin : ℝ}
    (hint : Integrable (fun l : ℝ => l) H) (hsupp : ∀ᵐ l ∂H, lmin ≤ l) :
    lmin ≤ ∫ l, l ∂H := by
  have h := integral_mono_ae (integrable_const lmin) hint hsupp
  simpa using h

/-- Acemoglu, Exercise 14.14 (2), MS p. 558: **the BGP with a random step**. With `V(q) = vq`, an
entrant on a line of quality `q` expects `E[V(λq)] = E[λ]vq`; free entry gives `ηE[λ]v = 1`,
(14.12) on a balanced path gives `(r + z)v = βL`, and expected quality grows at `(E[λ]−1)z`.
With the Euler equation, `g = (E[λ]ηβL − ρ)/(θ + (E[λ]−1)⁻¹)` (AKMM `eq_13_66`). -/
theorem exercise_14_14_bgp {Elam η β L θ ρ v rs zs gs : ℝ} (hE : 1 < Elam) (hη : 0 < η)
    (hθ : 0 < θ) (hfe : η * Elam * v = 1) (hhjb : (rs + zs) * v = β * L)
    (h19 : rs = θ * gs + ρ) (h20 : gs = (Elam - 1) * zs) :
    rs + zs = Elam * η * (β * L) ∧
      gs = (Elam * η * (β * L) - ρ) / (θ + 1 / (Elam - 1)) := by
  have hv : v = 1 / (η * Elam) := by
    rw [eq_div_iff (by positivity)]; linarith
  have h18 : rs + zs = Elam * η * (β * L) := by
    rw [hv] at hhjb
    field_simp at hhjb
    linarith
  exact ⟨h18, (AKMM.Growth.eq_13_66 hE hθ h18 h19 h20).1⟩

/-- Acemoglu, Exercise 14.14 (5), MS p. 558: **no excessive innovation with random steps**. If
every step is drastic (`λ ≥ (1/(1−β))^{(1−β)/β}` on the support), then so is `E[λ]`
(`exercise_14_14_mean`); the planner grows at `(η(E[λ]−1)aβL − ρ)/θ`, which exceeds the
equilibrium rate whenever `ρ < E[λ]ηβL`. -/
theorem exercise_14_14_5 {β Elam η L ρ θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hE : 1 < Elam)
    (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) (hdr : (1 / (1 - β)) ^ ((1 - β) / β) ≤ Elam)
    (hgrow : ρ < Elam * η * β * L) :
    qualityLadder_g β Elam η L ρ θ < qualityLadder_gS β Elam η L ρ θ :=
  proposition_14_3 hβ0 hβ1 hE hη hL hθ hdr hgrow

/-- Acemoglu, Exercise 14.14 (4), MS p. 558: **no transitional dynamics with random steps**. The
equilibrium conditions of the random-step economy are those of `QualityLadderEquilibrium` with
`E[λ]` in place of `λ` (expected quality grows at `(E[λ]−1)z`, free entry is `ηE[λ]v ≤ 1`), so
Proposition 14.2 applies: every equilibrium is on the balanced path from `t = 0`. -/
theorem exercise_14_14_4 {β Elam η L ρ θ Q0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hE : 1 < Elam)
    (hη : 0 < η) (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ) (hQ0 : 0 < Q0)
    (hgrow : ρ < Elam * η * β * L) (htvc : (1 - θ) * (Elam - 1) * (η * β * L) < ρ)
    {Q C z r v : ℝ → ℝ} (hEq : QualityLadderEquilibrium β Elam η L ρ θ Q0 Q C z r v) :
    ∀ t, 0 ≤ t → z t = qualityLadder_z β Elam η L ρ θ ∧
      Q t = Q0 * Real.exp (qualityLadder_g β Elam η L ρ θ * t) := by
  intro t ht
  obtain ⟨-, -, hz, hQ, -⟩ :=
    (proposition_14_2 hβ0 hβ1 hE hη hL hρ hθ hQ0 hgrow htvc).2 Q C z r v hEq t ht
  exact ⟨hz, hQ⟩

end QualityLadderExercises

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The one-sector Aghion–Howitt model (Acemoglu, §14.2.1)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 14, §14.2.1 (MS pp. 517–520), with
Exercises 14.13(1), 14.15 and 14.16. One final good `Y = (1−β)⁻¹x^{1−β}(qL_E)^β` (14.25), one
machine line of quality `q`, machines at marginal cost `ψ = 1 − β`, risk-neutral households
(`r = ρ`), labour `L_E + L_R = L`, and research labour innovating at the Poisson rate `ηL_R`
(new quality `λq`).

* Statics: the demand `x = p^{−1/β}qL_E` (`aghionHowitt_demand`); the monopoly price `1`,
  quantity `qL_E` and profit `βqL_E` (`aghionHowitt_monopoly`, from AKMM `eq_13_33`,
  `eq_13_34`); output `qL_E/(1−β)` and wage `w(q) = βq/(1−β)` (`aghionHowitt_output_wage`).
* The steady-state value `V(q) = βq(L − L_R)/(ρ + z)` (`aghionHowitt_value`, from AKMM
  `quality_value`); free entry `w(q) = ηV(λq)` holds iff `L_R = L_R*` of (14.26)
  (`equation_14_26`); `L_R* > 0` iff `λ(1−β)ηL > ρ`, and `L_R* < L`
  (`aghionHowitt_LRstar_pos_iff`, `aghionHowitt_LRstar_lt`).
* Poisson machinery (Mathlib `poissonMeasure`): `E[m^N] = e^{(m−1)r}` and `E[N] = r` for
  `N ~ Po(r)` (`aghionHowitt_poisson_pow`, `aghionHowitt_poisson_mean`).
* Expected log output grows at `ηL_R ln λ`, expected output at `(λ−1)ηL_R`, and
  `ln λ < λ − 1` (`aghionHowitt_expected_log_output`, `aghionHowitt_expected_output`,
  `exercise_14_16`).
* **Proposition 14.4, corrected.** The household's transversality condition with expected
  wealth `E[V(q_t)] = V(q_0)e^{(λ−1)zt}` holds iff `(λ−1)z < ρ` (`aghionHowitt_tvc_iff`).
  A steady state with `L_R ∈ (0, L)` satisfying free entry and the TVC exists iff
  `0 < λ(1−β)ηL − ρ < (1 + λ(1−β))ρ/(λ−1)` (`proposition_14_4`), and then it is unique and
  `L_R = L_R*`. The corrected condition implies the printed (14.27) (`equation_14_27_of_tvc`);
  the printed (14.27), with `ln λ` in place of `λ − 1`, is not sufficient
  (`proposition_14_4_printed_false`).
* **Exercise 14.15**: the waiting time to the next innovation is exponential with rate
  `ηL_R*`; its mean is `1/(ηL_R*)` and `P(no innovation in (s, s+t]) = e^{−ηL_R* t}`
  (`exercise_14_15`).
* **Exercise 14.13(1)** (static part): with `Y = (1−β)⁻¹∫qx^{1−β}L_E^β`, the monopolist on a
  line of quality `q` earns `βq^{1/β}L_E`, strictly increasing in `q`, so the value of a new
  machine is largest on the leading line; with free entry, research takes place only on
  lines of maximal quality (`exercise_14_13_profit`, `exercise_14_13_1`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory ProbabilityTheory AKMM.Growth

section AghionHowittStatics

/-- Acemoglu, §14.2.1, MS p. 518: **demand for the machine**. The marginal product of `x`
in (14.25), `x^{−β}(qL_E)^β`, equals the price `p > 0` iff `x = p^{−1/β}qL_E`; and it is the
derivative of `Y = (1−β)⁻¹x^{1−β}(qL_E)^β` in `x`. -/
theorem aghionHowitt_demand {β p q LE x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p)
    (hq : 0 < q) (hLE : 0 < LE) (hx : 0 < x) :
    HasDerivAt (fun y => 1 / (1 - β) * y ^ (1 - β) * (q * LE) ^ β)
        (x ^ (-β) * (q * LE) ^ β) x ∧
      (x ^ (-β) * (q * LE) ^ β = p ↔ x = p ^ (-(1 / β)) * (q * LE)) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hqL : 0 < q * LE := by positivity
  refine ⟨?_, ?_⟩
  · have h := ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hx.ne')).const_mul
      (1 / (1 - β))).mul_const ((q * LE) ^ β)
    convert h using 1
    rw [show 1 - β - 1 = -β by ring]
    field_simp
  · have key : x ^ (-β) * (q * LE) ^ β = (x / (q * LE)) ^ (-β) := by
      rw [Real.div_rpow hx.le hqL.le, Real.rpow_neg hx.le, Real.rpow_neg hqL.le]
      field_simp
    rw [key]
    have hxq : 0 < x / (q * LE) := by positivity
    constructor
    · intro h
      have := congrArg (fun y : ℝ => y ^ (-(1 / β))) h
      rw [← Real.rpow_mul hxq.le, show -β * -(1 / β) = 1 by field_simp, Real.rpow_one] at this
      rw [← this]; field_simp
    · intro h
      rw [h, mul_div_assoc, div_self hqL.ne', mul_one, ← Real.rpow_mul hp.le,
        show -(1 / β) * -β = 1 by field_simp, Real.rpow_one]

/-- Acemoglu, §14.2.1, MS p. 518: **the monopolist**. Facing the inverse demand
`p(x) = x^{−β}(qL_E)^β` with marginal cost `ψ = 1 − β`, profit `(qL_E)^βx^{1−β} − (1−β)x` is
maximised over `x ≥ 0` at `x = qL_E`, where the price is `1` and the profit is `βqL_E`.
From AKMM `eq_13_33`, `eq_13_34` with `(A, φ, ψ, L_y) = (1, β, 1 − β, qL_E)`. -/
theorem aghionHowitt_monopoly {β q LE x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hLE : 0 < LE) (hx : 0 ≤ x) :
    (q * LE) ^ β * x ^ (1 - β) - (1 - β) * x ≤
        (q * LE) ^ β * (q * LE) ^ (1 - β) - (1 - β) * (q * LE) ∧
      (q * LE) ^ β * (q * LE) ^ (-β) = 1 ∧
      1 * (q * LE) - (1 - β) * (q * LE) = β * q * LE := by
  have h1β : 0 < 1 - β := by linarith
  have hqL : 0 < q * LE := by positivity
  have hX : romerXMon 1 β (1 - β) (q * LE) = q * LE := by
    unfold romerXMon romerX
    rw [one_mul, div_self h1β.ne', Real.one_rpow, one_mul]
  have h := eq_13_33 (A := 1) (φ := β) (ψ := 1 - β) (Ly := q * LE) one_pos hβ0 hβ1 h1β hqL hx
  rw [hX] at h
  refine ⟨by simpa using h.1, ?_, by ring⟩
  have h2 := h.2
  rw [one_mul, div_self h1β.ne'] at h2
  exact h2

/-- Acemoglu, §14.2.1, MS p. 518: **output and the wage**. With `x = qL_E`, output (14.25) is
`Y = qL_E/(1−β)`, and the wage, the marginal product of production labour at fixed `x`, is
`w(q) = βq/(1−β)`. -/
theorem aghionHowitt_output_wage {β q LE : ℝ} (hβ1 : β < 1) (hq : 0 < q) (hLE : 0 < LE) :
    1 / (1 - β) * (q * LE) ^ (1 - β) * (q * LE) ^ β = q * LE / (1 - β) ∧
      HasDerivAt (fun l => 1 / (1 - β) * (q * LE) ^ (1 - β) * (q * l) ^ β)
        (β * q / (1 - β)) LE := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hqL : 0 < q * LE := by positivity
  have hpow : (q * LE) ^ (1 - β) * (q * LE) ^ β = q * LE := by
    rw [← Real.rpow_add hqL, show 1 - β + β = 1 by ring, Real.rpow_one]
  refine ⟨by rw [mul_assoc, hpow]; field_simp, ?_⟩
  have hd : HasDerivAt (fun l => q * l) q LE := by
    simpa using (hasDerivAt_id LE).const_mul q
  have h := (hd.rpow_const (p := β) (Or.inl hqL.ne')).const_mul (1 / (1 - β) * (q * LE) ^ (1 - β))
  convert h using 1
  have hpow2 : (q * LE) ^ (1 - β) * (q * LE) ^ (β - 1) = 1 := by
    rw [← Real.rpow_add hqL, show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero]
  rw [show 1 / (1 - β) * (q * LE) ^ (1 - β) * (q * β * (q * LE) ^ (β - 1)) =
    β * q / (1 - β) * ((q * LE) ^ (1 - β) * (q * LE) ^ (β - 1)) by ring, hpow2, mul_one]

end AghionHowittStatics

section AghionHowittSteadyState

/-- Acemoglu, (14.26), MS p. 519: steady-state research employment
`L_R* = (λ(1−β)ηL − ρ)/(η + λ(1−β)η)`. -/
noncomputable def aghionHowitt_LRstar (lam β η L ρ : ℝ) : ℝ :=
  (lam * (1 - β) * η * L - ρ) / (η + lam * (1 - β) * η)

/-- Acemoglu, §14.2.1, MS p. 518: **the monopolist's value**. With `r = ρ`, production
employment `L − L_R` and creative destruction at the constant rate `z` (`ρ + z > 0`), a value
`V` solving `V̇ = (ρ + z)V − βq(L − L_R)` without a bubble is `V = βq(L − L_R)/(ρ + z)`.
From AKMM `quality_value`. -/
theorem aghionHowitt_value {β q L LR ρ z : ℝ} {V : ℝ → ℝ} (hρz : 0 < ρ + z)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V ((ρ + z) * V t - β * q * (L - LR)) t)
    (hnb : Tendsto (fun T => Real.exp (-(ρ + z) * T) * V T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → V t = β * q * (L - LR) / (ρ + z) :=
  quality_value hρz hV hnb

/-- Acemoglu, (14.26), MS p. 519: **free entry into research**. With `w(q) = βq/(1−β)`,
`V(λq) = βλq(L − L_R)/(ρ + ηL_R)` and `z = ηL_R`, free entry `w(q) = ηV(λq)` holds iff
`λ(1−β)η(L − L_R)/(ρ + ηL_R) = 1`, iff `L_R = L_R*`. -/
theorem equation_14_26 {lam β η L ρ q LR : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hlam : 0 < lam) (hq : 0 < q) (hρz : 0 < ρ + η * LR) :
    (β * q / (1 - β) = η * (β * (lam * q) * (L - LR) / (ρ + η * LR)) ↔
        lam * (1 - β) * η * (L - LR) / (ρ + η * LR) = 1) ∧
      (lam * (1 - β) * η * (L - LR) / (ρ + η * LR) = 1 ↔
        LR = aghionHowitt_LRstar lam β η L ρ) := by
  have h1β : 0 < 1 - β := by linarith
  have hden : 0 < η + lam * (1 - β) * η := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hρz.ne', one_mul]
    constructor
    · intro h
      field_simp at h
      nlinarith [mul_pos hβ0 hq]
    · intro h
      field_simp
      have hb : 0 < β * q := mul_pos hβ0 hq
      rw [← h]
      ring
  · rw [div_eq_iff hρz.ne', one_mul, aghionHowitt_LRstar, eq_div_iff hden.ne']
    constructor <;> intro h <;> linarith

/-- Acemoglu, (14.26), MS p. 519: `L_R* > 0` iff `λ(1−β)ηL > ρ`. -/
theorem aghionHowitt_LRstar_pos_iff {lam β η L ρ : ℝ} (hβ1 : β < 1) (hη : 0 < η)
    (hlam : 0 < lam) :
    0 < aghionHowitt_LRstar lam β η L ρ ↔ 0 < lam * (1 - β) * η * L - ρ := by
  have h1β : 0 < 1 - β := by linarith
  have hden : 0 < η + lam * (1 - β) * η := by positivity
  unfold aghionHowitt_LRstar
  exact div_pos_iff_of_pos_right hden

/-- Acemoglu, (14.26), MS p. 519: production employment is positive, `L_R* < L`, when
`ηL + ρ > 0`: indeed `L − L_R* = (ηL + ρ)/(η + λ(1−β)η)`. -/
theorem aghionHowitt_LRstar_lt {lam β η L ρ : ℝ} (hβ1 : β < 1) (hη : 0 < η) (hlam : 0 < lam)
    (hρ : 0 < η * L + ρ) :
    L - aghionHowitt_LRstar lam β η L ρ = (η * L + ρ) / (η + lam * (1 - β) * η) ∧
      aghionHowitt_LRstar lam β η L ρ < L := by
  have h1β : 0 < 1 - β := by linarith
  have hden : 0 < η + lam * (1 - β) * η := by positivity
  have e : L - aghionHowitt_LRstar lam β η L ρ = (η * L + ρ) / (η + lam * (1 - β) * η) := by
    unfold aghionHowitt_LRstar
    field_simp
    ring
  refine ⟨e, ?_⟩
  have : 0 < (η * L + ρ) / (η + lam * (1 - β) * η) := div_pos hρ hden
  linarith

end AghionHowittSteadyState

section AghionHowittPoisson

/-- For `N ~ Po(r)`: `∑ₙ P(N = n)mⁿ = e^{(m−1)r}` (a `HasSum`). -/
theorem aghionHowitt_poisson_pow_hasSum (r : NNReal) (m : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial) * m ^ n)
      (Real.exp ((m - 1) * r)) := by
  have hexp : HasSum (fun n : ℕ => (m * r) ^ n / (n.factorial : ℝ)) (Real.exp (m * r)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (m * r)
    rwa [← Real.exp_eq_exp_ℝ] at this
  have h := hexp.mul_left (Real.exp (-(r : ℝ)))
  rw [← Real.exp_add, show -(r : ℝ) + m * r = (m - 1) * r by ring] at h
  refine h.congr_fun fun n => ?_
  rw [mul_pow]; ring

/-- Acemoglu, §14.2.1 (and AKMM `quality_single_ladder`): for `N ~ Po(r)` (Mathlib
`poissonMeasure`), `E[mᴺ] = e^{(m−1)r}`. -/
theorem aghionHowitt_poisson_pow (r : NNReal) (m : ℝ) :
    ∫ n, m ^ n ∂(poissonMeasure r) = Real.exp ((m - 1) * r) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact (aghionHowitt_poisson_pow_hasSum r m).tsum_eq

/-- For `N ~ Po(r)`, `∑ₙ n P(N = n) = r` (a `HasSum`). -/
theorem aghionHowitt_poisson_mean_hasSum (r : NNReal) :
    HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial) * (n : ℝ)) r := by
  have h1 := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h1
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  refine h1.congr_fun fun k => ?_
  push_cast [Nat.factorial_succ, pow_succ]
  field_simp

/-- Acemoglu, §14.2.1: for `N ~ Po(r)` (Mathlib `poissonMeasure`), `E[N] = r`. -/
theorem aghionHowitt_poisson_mean (r : NNReal) :
    ∫ n, (n : ℝ) ∂(poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  exact (aghionHowitt_poisson_mean_hasSum r).tsum_eq

/-- Acemoglu, Proposition 14.4 and Exercise 14.16, MS pp. 519, 559: **average growth**. If
the number of innovations by `t` is `N ~ Po(zt)` and output is `Y_0λᴺ` (`Y_0, λ > 0`), then
`E[ln Y(t)] = ln Y_0 + zt ln λ`: log output grows on average at `z ln λ` (`= ηL_R* ln λ`
with `z = ηL_R*`). -/
theorem aghionHowitt_expected_log_output {Y0 lam : ℝ} (r : NNReal) (hY0 : 0 < Y0)
    (hlam : 0 < lam) :
    ∫ n, Real.log (Y0 * lam ^ n) ∂(poissonMeasure r) = Real.log Y0 + r * Real.log lam := by
  have e : (fun n : ℕ => Real.log (Y0 * lam ^ n)) =
      fun n : ℕ => Real.log Y0 + (n : ℝ) * Real.log lam := by
    funext n
    rw [Real.log_mul hY0.ne' (pow_pos hlam n).ne', Real.log_pow]
  rw [e, integral_poissonMeasure]
  simp only [smul_eq_mul]
  have h := ((hasSum_one_poissonMeasure r).mul_right (Real.log Y0)).add
    ((aghionHowitt_poisson_mean_hasSum r).mul_right (Real.log lam))
  rw [one_mul] at h
  refine (h.congr_fun fun n => ?_).tsum_eq
  ring

/-- Acemoglu, §14.2.1 (AKMM `quality_single_ladder`): with `N ~ Po(r)`, expected output
`E[Y_0λᴺ] = Y_0e^{(λ−1)r}`; with `r = zt` it grows at the rate `(λ−1)z`. -/
theorem aghionHowitt_expected_output (Y0 lam : ℝ) (r : NNReal) :
    ∫ n, Y0 * lam ^ n ∂(poissonMeasure r) = Y0 * Real.exp ((lam - 1) * r) := by
  rw [integral_const_mul, aghionHowitt_poisson_pow]

/-- Acemoglu, Exercise 14.16, MS p. 559: (1) with `N_t ~ Po(zt)`, the average growth rate of
log output is `(E[ln Y(t)] − ln Y_0)/t = z ln λ`, i.e. `g* = ηL_R* ln λ` for `z = ηL_R*`;
(2) expected output grows at `(λ−1)z` instead, and `ln λ < λ − 1` for `λ > 1`: the average
growth of log output is smaller because of Jensen's inequality (growth comes in discrete
multiplicative jumps). -/
theorem exercise_14_16 {Y0 lam z t : ℝ} {r : NNReal} (hY0 : 0 < Y0) (hlam : 1 < lam)
    (ht : 0 < t) (hr : (r : ℝ) = z * t) :
    (∫ n, Real.log (Y0 * lam ^ n) ∂(poissonMeasure r) - Real.log Y0) / t = z * Real.log lam ∧
      ∫ n, Y0 * lam ^ n ∂(poissonMeasure r) = Y0 * Real.exp ((lam - 1) * z * t) ∧
      Real.log lam < lam - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [aghionHowitt_expected_log_output _ hY0 (by linarith), hr]
    field_simp
    ring
  · rw [aghionHowitt_expected_output, hr]
    ring_nf
  · have := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < lam) (by linarith)
    exact this

end AghionHowittPoisson

section AghionHowittProposition

/-- Acemoglu, Proposition 14.4 and Exercise 14.16, MS pp. 519–520: **the transversality
condition**. With linear utility the household's wealth is the firm's value; its expected
value is `E[V(q_t)] = V_0e^{(λ−1)zt}` (AKMM `quality_single_ladder`), and the TVC
`e^{−ρt}E[V(q_t)] → 0` holds iff `(λ − 1)z < ρ`. -/
theorem aghionHowitt_tvc_iff {V0 lam z ρ : ℝ} (hV0 : 0 < V0) :
    Tendsto (fun t => Real.exp (-ρ * t) * (V0 * Real.exp ((lam - 1) * z * t))) atTop (𝓝 0) ↔
      (lam - 1) * z < ρ := by
  have e : (fun t => Real.exp (-ρ * t) * (V0 * Real.exp ((lam - 1) * z * t))) =
      fun t => V0 * Real.exp (((lam - 1) * z - ρ) * t) := by
    funext t
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  rw [e]
  constructor
  · intro h
    by_contra hk
    have hk := not_lt.mp hk
    have hge : ∀ t, 0 ≤ t → V0 ≤ V0 * Real.exp (((lam - 1) * z - ρ) * t) := by
      intro t ht
      have : 1 ≤ Real.exp (((lam - 1) * z - ρ) * t) :=
        Real.one_le_exp (mul_nonneg (by linarith) ht)
      nlinarith
    have hlim : V0 ≤ 0 := by
      refine ge_of_tendsto h ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact hge t ht
    linarith
  · intro hk
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hk))).const_mul V0
    simpa [Function.comp_def] using h

/-- Acemoglu, Proposition 14.4 and Exercise 14.16, MS pp. 519, 559 (**corrected**): **the
steady-state equilibrium**. Let `0 < β < 1`, `η > 0`, `λ > 1`, `ρ > 0`, `L > 0`. Research
employment `L_R ∈ (0, L)` with free entry `λ(1−β)η(L − L_R)/(ρ + ηL_R) = 1` and the
transversality condition `(λ−1)ηL_R < ρ` exists iff
`0 < λ(1−β)ηL − ρ < (1 + λ(1−β))ρ/(λ − 1)`, and then `L_R = L_R*` of (14.26). The printed
(14.27) has `ln λ` in place of `λ − 1` (see `proposition_14_4_printed_false`). -/
theorem proposition_14_4 {lam β η L ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (hlam : 1 < lam) (hρ : 0 < ρ) (hL : 0 < L) :
    ((∃ LR, 0 < LR ∧ LR < L ∧ lam * (1 - β) * η * (L - LR) / (ρ + η * LR) = 1 ∧
        (lam - 1) * (η * LR) < ρ) ↔
      (0 < lam * (1 - β) * η * L - ρ ∧
        lam * (1 - β) * η * L - ρ < (1 + lam * (1 - β)) * ρ / (lam - 1))) ∧
      ∀ LR, 0 < LR → lam * (1 - β) * η * (L - LR) / (ρ + η * LR) = 1 →
        LR = aghionHowitt_LRstar lam β η L ρ := by
  have h1β : 0 < 1 - β := by linarith
  have hl1 : 0 < lam - 1 := by linarith
  have hs : 0 < lam * (1 - β) := by nlinarith
  have hden : 0 < η + lam * (1 - β) * η := by positivity
  have huniq : ∀ LR, 0 < LR → lam * (1 - β) * η * (L - LR) / (ρ + η * LR) = 1 →
      LR = aghionHowitt_LRstar lam β η L ρ := fun LR hLR h =>
    ((equation_14_26 (q := 1) hβ0 hβ1 hη (by linarith) one_pos (by positivity)).2).1 h
  refine ⟨?_, huniq⟩
  have hLRe : η * aghionHowitt_LRstar lam β η L ρ =
      (lam * (1 - β) * η * L - ρ) / (1 + lam * (1 - β)) := by
    unfold aghionHowitt_LRstar
    have : (1 + lam * (1 - β)) ≠ 0 := by positivity
    field_simp
  have htvc : (lam - 1) * (η * aghionHowitt_LRstar lam β η L ρ) < ρ ↔
      lam * (1 - β) * η * L - ρ < (1 + lam * (1 - β)) * ρ / (lam - 1) := by
    rw [hLRe, lt_div_iff₀ hl1, mul_div_assoc', div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨LR, hLR0, -, hfe, hT⟩
    have e := huniq LR hLR0 hfe
    subst e
    exact ⟨(aghionHowitt_LRstar_pos_iff hβ1 hη (by linarith)).1 hLR0, htvc.1 hT⟩
  · rintro ⟨h1, h2⟩
    refine ⟨aghionHowitt_LRstar lam β η L ρ,
      (aghionHowitt_LRstar_pos_iff hβ1 hη (by linarith)).2 h1,
      (aghionHowitt_LRstar_lt hβ1 hη (by linarith) (by positivity)).2, ?_, htvc.2 h2⟩
    have hpos := (aghionHowitt_LRstar_pos_iff hβ1 hη (by linarith)).2 h1
    exact ((equation_14_26 (q := 1) hβ0 hβ1 hη (by linarith) one_pos
      (by positivity)).2).2 rfl

/-- Acemoglu, (14.27), MS p. 519: the corrected condition implies (14.27) (read with the
intended bracketing `(1 + λ(1−β))ρ/ln λ`), since `ln λ < λ − 1`: (14.27) is necessary for the
equilibrium. -/
theorem equation_14_27_of_tvc {lam β η L ρ : ℝ} (hβ1 : β < 1) (hlam : 1 < lam) (hρ : 0 < ρ)
    (h : lam * (1 - β) * η * L - ρ < (1 + lam * (1 - β)) * ρ / (lam - 1)) :
    lam * (1 - β) * η * L - ρ < (1 + lam * (1 - β)) * ρ / Real.log lam := by
  have h1β : 0 < 1 - β := by linarith
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hll : Real.log lam < lam - 1 := Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
  have hnum : 0 < (1 + lam * (1 - β)) * ρ := by
    have : 0 < lam * (1 - β) := by nlinarith
    positivity
  calc lam * (1 - β) * η * L - ρ < (1 + lam * (1 - β)) * ρ / (lam - 1) := h
    _ < (1 + lam * (1 - β)) * ρ / Real.log lam := div_lt_div_of_pos_left hnum hlog hll

/-- Acemoglu, Proposition 14.4 and Exercise 14.16, MS pp. 519, 559: **the printed condition
(14.27) is not sufficient**. With `λ = 2`, `β = 1/2` (so the drastic condition (14.5)
`λ ≥ (1−β)^{−(1−β)/β} = 2` holds), `η = 1`, `L = 17/5`, `ρ = 1`: (14.27) as printed,
`0 < λ(1−β)ηL − ρ < (1 + λ(1−β)ρ)/ln λ` (with `ρ = 1` the same as the intended
`(1 + λ(1−β))ρ/ln λ`), holds, `L_R* = 6/5 ∈ (0, L)` satisfies free entry,
but `(λ − 1)ηL_R* = 6/5 > ρ`, so expected wealth `E[V(q_t)]` grows faster than `e^{ρt}`
and the transversality condition fails (`aghionHowitt_tvc_iff`). -/
theorem proposition_14_4_printed_false :
    (0 < (2 : ℝ) * (1 - 1 / 2) * 1 * (17 / 5) - 1 ∧
      (2 : ℝ) * (1 - 1 / 2) * 1 * (17 / 5) - 1 < (1 + 2 * (1 - 1 / 2) * 1) / Real.log 2) ∧
    aghionHowitt_LRstar 2 (1 / 2) 1 (17 / 5) 1 = 6 / 5 ∧
    (2 : ℝ) * (1 - 1 / 2) * 1 * (17 / 5 - 6 / 5) / (1 + 1 * (6 / 5)) = 1 ∧
    ¬ Tendsto (fun t => Real.exp (-1 * t) *
        ((1 : ℝ) * Real.exp ((2 - 1) * (1 * (6 / 5)) * t))) atTop (𝓝 0) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_, by norm_num, ?_⟩
  · have h := Real.log_two_lt_d9
    rw [lt_div_iff₀ (Real.log_pos one_lt_two)]
    nlinarith
  · unfold aghionHowitt_LRstar; norm_num
  · rw [aghionHowitt_tvc_iff one_pos]
    norm_num

end AghionHowittProposition

section AghionHowittExercises

/-- Acemoglu, Exercise 14.15, MS p. 558: **flat spells**. The time to the next innovation is
exponential with rate `z = ηL_R* > 0`: its mean `∫₀^∞ t·ze^{−zt}dt` is `1/z`; the probability
of no innovation in `(s, s + t]` is `e^{−zt}` whatever `s` (memorylessness), so output is
constant for spells of average length `1/(ηL_R*)`. -/
theorem exercise_14_15 {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi (0 : ℝ), t * (z * Real.exp (-(z * t))) = 1 / z ∧
      ∀ s t : ℝ, Real.exp (-(z * (s + t))) / Real.exp (-(z * s)) = Real.exp (-(z * t)) := by
  refine ⟨?_, fun s t => ?_⟩
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hz
    have hG : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      simp
    rw [show (2 : ℝ) - 1 = 1 by norm_num, hG] at h
    simp only [Real.rpow_one] at h
    have e : (fun t => t * (z * Real.exp (-(z * t)))) = fun t => z * (t * Real.exp (-(z * t))) := by
      funext t; ring
    rw [e, integral_const_mul, h, Real.rpow_two]
    field_simp
  · rw [← Real.exp_sub]; ring_nf

/-- Acemoglu, Exercise 14.13, MS p. 557: with `Y = (1−β)⁻¹(∫qx^{1−β})L_E^β`, the monopolist on
a line of quality `q` faces `p(x) = qL_E^βx^{−β}`; profit `qL_E^βx^{1−β} − (1−β)x` is maximised at
`x = q^{1/β}L_E` and equals `βq^{1/β}L_E`. From AKMM `eq_13_33`, `eq_13_34` with `A = q`. -/
theorem exercise_14_13_profit {β q LE x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hLE : 0 < LE) (hx : 0 ≤ x) :
    q * LE ^ β * x ^ (1 - β) - (1 - β) * x ≤
        q * LE ^ β * (q ^ (1 / β) * LE) ^ (1 - β) - (1 - β) * (q ^ (1 / β) * LE) ∧
      (1 - β) / (1 - β) * (q ^ (1 / β) * LE) - (1 - β) * (q ^ (1 / β) * LE) =
        β * q ^ (1 / β) * LE := by
  have h1β : 0 < 1 - β := by linarith
  have hX : romerXMon q β (1 - β) LE = q ^ (1 / β) * LE := by
    unfold romerXMon romerX
    rw [mul_div_assoc, div_self h1β.ne', mul_one]
  have h := eq_13_33 (A := q) (φ := β) (ψ := 1 - β) (Ly := LE) hq hβ0 hβ1 h1β hLE hx
  rw [hX] at h
  refine ⟨h.1, ?_⟩
  rw [div_self h1β.ne']
  ring

/-- Acemoglu, Exercise 14.13(1), MS p. 557: **research only on the leading line**. Suppose
the value of a new machine on line `ν` is `c·(λq_ν)^{1/β}` with a common `c > 0` (profits
`βq^{1/β}L_E` are strictly increasing in `q`), and free entry holds on every line: the flow
benefit of a researcher `ηc(λq_ν)^{1/β}` is at most the wage `w`, with equality on lines with
research. Then research on line `ν` implies `q_ν ≥ q_ν'` for all `ν'`. -/
theorem exercise_14_13_1 {ι : Type*} {β η c lam w : ℝ} {q LR : ι → ℝ} (hβ0 : 0 < β)
    (hη : 0 < η) (hc : 0 < c) (hlam : 0 < lam) (hq : ∀ ν, 0 < q ν)
    (hfe : ∀ ν, η * (c * (lam * q ν) ^ (1 / β)) ≤ w)
    (hfe_eq : ∀ ν, 0 < LR ν → η * (c * (lam * q ν) ^ (1 / β)) = w) :
    ∀ ν, 0 < LR ν → ∀ ν', q ν' ≤ q ν := by
  intro ν hν ν'
  by_contra hlt
  have hlt := not_le.mp hlt
  have hmono : (lam * q ν) ^ (1 / β) < (lam * q ν') ^ (1 / β) :=
    Real.rpow_lt_rpow (by have := hq ν; positivity) (by nlinarith) (by positivity)
  have h1 := hfe ν'
  have h2 := hfe_eq ν hν
  have : η * (c * (lam * q ν) ^ (1 / β)) < η * (c * (lam * q ν') ^ (1 / β)) := by
    have := mul_lt_mul_of_pos_left hmono hc
    exact mul_lt_mul_of_pos_left this hη
  linarith

end AghionHowittExercises

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Uneven growth and endogenous cycles (Acemoglu, §14.2.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 14, §14.2.2 (MS pp. 520–521), with
Exercises 14.19–14.21. Research labour `L_R` innovates at the rate `η(L_R)L_R` with `η` strictly
decreasing; a two-period cycle has research `L¹_R` while an odd-numbered machine is in use and
`L²_R` while an even-numbered one is.

* (14.28), corrected: the value of an even-numbered machine of quality `λq` is
  `V²(λq) = βλq(L − L²_R)/(ρ + η(L²_R)L²_R)` (`equation_14_28`, from AKMM `quality_value`);
  the printed numerator `βq(L − L²_R)` lacks the factor `λ` (`equation_14_28_printed_false`).
* (14.29)–(14.30), corrected: with `w(q) = βq/(1−β)`, free entry `η(L¹_R)V²(λq) = w(q)` holds
  iff `η(L¹_R)λ(1−β)(L − L²_R)/(ρ + η(L²_R)L²_R) = 1` (no `q`) (`equation_14_30`,
  `exercise_14_19`); the printed (14.30), with a factor `q` in the numerator, cannot hold
  for two different qualities (`equation_14_30_printed_false`).
* **Exercise 14.20(1)**: with `η(L) = 21/(10 + 100L)`, `λ = 2`, `β = 1/2`, `L = 1`, `ρ = 1/10`,
  the corrected (14.30) has the solution `L¹_R = 1/5 ≠ L²_R = 3/5` (`exercise_14_20_1`).
* **Exercise 14.20(2)**: for continuous `η > 0` on `[0, L]` with `λ(1−β)η(0)L > ρ > 0`, a
  steady state `L_R ∈ (0, L)` with constant research exists (`exercise_14_20_2`), also in
  the example of (1) (`exercise_14_20_2_instance`).
* **Exercise 14.21**: a single research firm internalising `ζ(L) = η(L)L` sets
  `ζ'(L_R)V = w` at an interior optimum (`exercise_14_21_foc`); with `ζ(L) = √L` the
  first-order condition is sufficient (`exercise_14_21_sqrt_optimal`) and the cycle equations
  `ζ'(L¹_R)λ(1−β)(L − L²_R)/(ρ + ζ(L²_R)) = 1` (and symmetrically) have the solution
  `L¹_R = 225/841 ≠ L²_R = 121/841` for `λ = 2`, `β = 1/2`, `L = 1`, `ρ = 13/29`
  (`exercise_14_21`): cycles survive internalisation.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set AKMM.Growth

section AghionHowittCycleValues

/-- Acemoglu, (14.28), MS p. 521 (**corrected**): an even-numbered machine of quality `λq`
earns `βλq(L − L²_R)` while research is `L²_R`, and is destroyed at the rate
`η(L²_R)L²_R`; without a bubble its value is `βλq(L − L²_R)/(ρ + η(L²_R)L²_R)`. From AKMM
`quality_value`. -/
theorem equation_14_28 {β lam q L L2 ρ : ℝ} {η : ℝ → ℝ} {V : ℝ → ℝ}
    (hρz : 0 < ρ + η L2 * L2)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V ((ρ + η L2 * L2) * V t - β * (lam * q) * (L - L2)) t)
    (hnb : Tendsto (fun T => Real.exp (-(ρ + η L2 * L2) * T) * V T) atTop (𝓝 0)) :
    ∀ t, 0 ≤ t → V t = β * (lam * q) * (L - L2) / (ρ + η L2 * L2) :=
  quality_value hρz hV hnb

/-- Acemoglu, (14.28), MS p. 521: the printed value `βq(L − L²_R)/(ρ + η(L²_R)L²_R)` differs
from the correct one whenever `λ ≠ 1` (with `β, q > 0`, `L²_R < L`, `ρ + η(L²_R)L²_R > 0`). -/
theorem equation_14_28_printed_false {β lam q L L2 ρ e2 : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (hL2 : L2 < L) (hρz : 0 < ρ + e2 * L2) (hlam : lam ≠ 1) :
    β * q * (L - L2) / (ρ + e2 * L2) ≠ β * (lam * q) * (L - L2) / (ρ + e2 * L2) := by
  intro h
  rw [div_left_inj' hρz.ne'] at h
  have : 0 < β * q * (L - L2) := by have : 0 < L - L2 := by linarith
                                    positivity
  apply hlam
  nlinarith

/-- Acemoglu, (14.29)–(14.30) and Exercise 14.19, MS pp. 521, 559 (**corrected**): with
`w(q) = βq/(1−β)` and `V²(λq) = βλq(L − L²_R)/(ρ + η(L²_R)L²_R)`, free entry
`η(L¹_R)V²(λq) = w(q)` holds iff `η(L¹_R)λ(1−β)(L − L²_R)/(ρ + η(L²_R)L²_R) = 1`; the
condition does not involve `q`. -/
theorem equation_14_30 {β lam q L L1 L2 ρ : ℝ} {η : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 0 < q) :
    η L1 * (β * (lam * q) * (L - L2) / (ρ + η L2 * L2)) = β * q / (1 - β) ↔
      η L1 * (lam * (1 - β) * (L - L2)) / (ρ + η L2 * L2) = 1 := by
  have h1β : 0 < 1 - β := by linarith
  have hc : 0 < β * q / (1 - β) := by positivity
  have key : η L1 * (β * (lam * q) * (L - L2) / (ρ + η L2 * L2)) =
      β * q / (1 - β) * (η L1 * (lam * (1 - β) * (L - L2)) / (ρ + η L2 * L2)) := by
    field_simp
  rw [key]
  constructor
  · intro h
    exact mul_left_cancel₀ hc.ne' (h.trans (mul_one _).symm)
  · intro h
    rw [h, mul_one]

/-- Acemoglu, Exercise 14.19, MS p. 559: **(14.28)–(14.30) together**. If `V¹` and `V²` solve
the HJB equations of the cycle without bubbles, then both free-entry conditions (14.29) hold iff
the corrected (14.30) holds for both parities. -/
theorem exercise_14_19 {β lam q L L1 L2 ρ : ℝ} {η : ℝ → ℝ} {V1 V2 : ℝ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hq : 0 < q) (hρ1 : 0 < ρ + η L1 * L1) (hρ2 : 0 < ρ + η L2 * L2)
    (hV1 : ∀ t, 0 ≤ t → HasDerivAt V1 ((ρ + η L1 * L1) * V1 t - β * (lam * q) * (L - L1)) t)
    (hnb1 : Tendsto (fun T => Real.exp (-(ρ + η L1 * L1) * T) * V1 T) atTop (𝓝 0))
    (hV2 : ∀ t, 0 ≤ t → HasDerivAt V2 ((ρ + η L2 * L2) * V2 t - β * (lam * q) * (L - L2)) t)
    (hnb2 : Tendsto (fun T => Real.exp (-(ρ + η L2 * L2) * T) * V2 T) atTop (𝓝 0)) :
    (η L1 * V2 0 = β * q / (1 - β) ∧ η L2 * V1 0 = β * q / (1 - β)) ↔
      (η L1 * (lam * (1 - β) * (L - L2)) / (ρ + η L2 * L2) = 1 ∧
        η L2 * (lam * (1 - β) * (L - L1)) / (ρ + η L1 * L1) = 1) := by
  rw [equation_14_28 hρ1 hV1 hnb1 0 le_rfl, equation_14_28 hρ2 hV2 hnb2 0 le_rfl,
    equation_14_30 hβ0 hβ1 hq, equation_14_30 hβ0 hβ1 hq]

/-- Acemoglu, (14.30), MS p. 521: **the printed (14.30) cannot hold for every `q`**. The
printed condition `η(L¹_R)λ(1−β)q(L − L²_R)/(ρ + η(L²_R)L²_R) = 1` is not homogeneous of
degree zero in `q`; it fails at `2q` whenever it holds at `q`. -/
theorem equation_14_30_printed_false {β lam q L L2 ρ e1 e2 : ℝ}
    (h : e1 * (lam * (1 - β) * q * (L - L2)) / (ρ + e2 * L2) = 1) :
    e1 * (lam * (1 - β) * (2 * q) * (L - L2)) / (ρ + e2 * L2) ≠ 1 := by
  intro h2
  have e : e1 * (lam * (1 - β) * (2 * q) * (L - L2)) / (ρ + e2 * L2) =
      2 * (e1 * (lam * (1 - β) * q * (L - L2)) / (ρ + e2 * L2)) := by ring
  rw [e, h] at h2
  norm_num at h2

end AghionHowittCycleValues

section AghionHowittCycleExercises

/-- The research externality of Exercise 14.20: `η(L) = 21/(10 + 100L)`. -/
noncomputable def aghionHowitt_etaCycle (L : ℝ) : ℝ := 21 / (10 + 100 * L)

/-- Acemoglu, Exercise 14.20(1), MS p. 559: **a two-period cycle**. `η(L) = 21/(10 + 100L)` is
positive and strictly decreasing on `[0, ∞)`, and with `λ = 2`, `β = 1/2`, `L = 1`,
`ρ = 1/10` the corrected (14.30) holds at `L¹_R = 1/5`, `L²_R = 3/5`, both in `(0, L)`. -/
theorem exercise_14_20_1 :
    (∀ L, 0 ≤ L → 0 < aghionHowitt_etaCycle L) ∧
      StrictAntiOn aghionHowitt_etaCycle (Ici 0) ∧
      ((1 : ℝ) / 5 ≠ 3 / 5) ∧
      aghionHowitt_etaCycle (1 / 5) * (2 * (1 - 1 / 2) * (1 - 3 / 5)) /
          (1 / 10 + aghionHowitt_etaCycle (3 / 5) * (3 / 5)) = 1 ∧
      aghionHowitt_etaCycle (3 / 5) * (2 * (1 - 1 / 2) * (1 - 1 / 5)) /
          (1 / 10 + aghionHowitt_etaCycle (1 / 5) * (1 / 5)) = 1 := by
  refine ⟨fun L hL => by unfold aghionHowitt_etaCycle; positivity, ?_, by norm_num,
    by unfold aghionHowitt_etaCycle; norm_num, by unfold aghionHowitt_etaCycle; norm_num⟩
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  unfold aghionHowitt_etaCycle
  apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

/-- Acemoglu, Exercise 14.20(2), MS p. 559: **a steady state with constant research**. If `η`
is continuous and positive on `[0, L]`, `ρ > 0` and `λ(1−β)η(0)L > ρ`,
then some `L_R ∈ (0, L)` satisfies `η(L_R)λ(1−β)(L − L_R)/(ρ + η(L_R)L_R) = 1`. -/
theorem exercise_14_20_2 {lam β L ρ : ℝ} {η : ℝ → ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hcont : ContinuousOn η (Icc 0 L))
    (hpos : ∀ x ∈ Icc 0 L, 0 < η x) (h0 : ρ < lam * (1 - β) * η 0 * L) :
    ∃ LR ∈ Ioo 0 L, η LR * (lam * (1 - β) * (L - LR)) / (ρ + η LR * LR) = 1 := by
  set f : ℝ → ℝ := fun x => η x * (lam * (1 - β) * (L - x)) - (ρ + η x * x) with hf
  have hfc : ContinuousOn f (Icc 0 L) := by
    simp only [hf]
    exact (hcont.mul (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).sub
      (continuousOn_const.add (hcont.mul continuousOn_id))
  have hf0 : 0 < f 0 := by simp only [hf]; nlinarith
  have hfL : f L < 0 := by
    have := hpos L ⟨hL.le, le_rfl⟩
    simp only [hf, sub_self, mul_zero, zero_sub]
    nlinarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hL.le hfc ⟨hfL, hf0⟩
  refine ⟨x, hx, ?_⟩
  have hηx := hpos x ⟨hx.1.le, hx.2.le⟩
  have hden : 0 < ρ + η x * x := by nlinarith [hx.1]
  rw [div_eq_one_iff_eq hden.ne']
  simp only [hf] at hfx
  linarith

/-- Acemoglu, Exercise 14.20(2), MS p. 559: in the example of `exercise_14_20_1` the
hypotheses hold, so a steady state with constant research coexists with the cycle. -/
theorem exercise_14_20_2_instance :
    ∃ LR ∈ Ioo (0 : ℝ) 1, aghionHowitt_etaCycle LR * (2 * (1 - 1 / 2) * (1 - LR)) /
      (1 / 10 + aghionHowitt_etaCycle LR * LR) = 1 := by
  refine exercise_14_20_2 one_pos (by norm_num) ?_ ?_ ?_
  · unfold aghionHowitt_etaCycle
    exact continuousOn_const.div (by fun_prop) (fun x hx => by have := hx.1; positivity)
  · intro x hx
    have := hx.1
    unfold aghionHowitt_etaCycle; positivity
  · unfold aghionHowitt_etaCycle; norm_num

/-- Acemoglu, Exercise 14.21, MS p. 559: **a single research firm**. A firm choosing research
labour `L_R` to maximise `ζ(L_R)V − wL_R`, where `ζ(L) = η(L)L` is the aggregate innovation
rate it now internalises, satisfies `ζ'(L_R)V = w` at an interior optimum. -/
theorem exercise_14_21_foc {ζ : ℝ → ℝ} {dζ V w LR : ℝ} (hd : HasDerivAt ζ dζ LR)
    (hmax : IsLocalMax (fun L => ζ L * V - w * L) LR) :
    dζ * V = w := by
  have h : HasDerivAt (fun L => ζ L * V - w * L) (dζ * V - w * 1) LR :=
    (hd.mul_const V).sub ((hasDerivAt_id LR).const_mul w)
  have := hmax.hasDerivAt_eq_zero h
  linarith

/-- Acemoglu, Exercise 14.21, MS p. 559: with `ζ(L) = √L` (`η(L) = 1/√L`, strictly
decreasing) and `V > 0`, research `L_R > 0` with `V/(2√L_R) = w` maximises `√L·V − wL` over
`L ≥ 0`, and `ζ'(L_R) = 1/(2√L_R)`. -/
theorem exercise_14_21_sqrt_optimal {V w LR : ℝ} (hV : 0 < V) (hLR : 0 < LR)
    (hfoc : V / (2 * Real.sqrt LR) = w) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt LR)) LR ∧
      ∀ L, 0 ≤ L → Real.sqrt L * V - w * L ≤ Real.sqrt LR * V - w * LR := by
  refine ⟨by simpa using Real.hasDerivAt_sqrt hLR.ne', fun L hL => ?_⟩
  have hs : 0 < Real.sqrt LR := Real.sqrt_pos.2 hLR
  rw [← hfoc]
  have hL' := Real.sq_sqrt hL
  have hLR' := Real.sq_sqrt hLR.le
  generalize Real.sqrt L = a at *
  generalize Real.sqrt LR = b at *
  subst hL' hLR'
  have key : a * V - V / (2 * b) * a ^ 2 - (b * V - V / (2 * b) * b ^ 2) =
      -(V / (2 * b)) * (a - b) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ V / (2 * b) * (a - b) ^ 2 := by positivity
  linarith

/-- Acemoglu, Exercise 14.21, MS p. 559: **cycles survive internalisation**. With `ζ(L) = √L`,
`λ = 2`, `β = 1/2`, `L = 1`, `ρ = 13/29`, the single-firm cycle equations
`ζ'(L¹)λ(1−β)(L − L²)/(ρ + ζ(L²)) = 1` and `ζ'(L²)λ(1−β)(L − L¹)/(ρ + ζ(L¹)) = 1` hold at
`L¹ = 225/841 ≠ L² = 121/841` (`√L¹ = 15/29`, `√L² = 11/29`). -/
theorem exercise_14_21 :
    ((225 : ℝ) / 841 ≠ 121 / 841) ∧
      1 / (2 * Real.sqrt (225 / 841)) * (2 * (1 - 1 / 2) * (1 - 121 / 841)) /
          (13 / 29 + Real.sqrt (121 / 841)) = 1 ∧
      1 / (2 * Real.sqrt (121 / 841)) * (2 * (1 - 1 / 2) * (1 - 225 / 841)) /
          (13 / 29 + Real.sqrt (225 / 841)) = 1 := by
  have h1 : Real.sqrt (225 / 841) = 15 / 29 := by
    rw [show (225 : ℝ) / 841 = (15 / 29) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h2 : Real.sqrt (121 / 841) = 11 / 29 := by
    rw [show (121 : ℝ) / 841 = (11 / 29) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h1, h2]
  norm_num

end AghionHowittCycleExercises

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # The one-sector model in discrete time (Acemoglu, Exercise 14.17)

Acemoglu, *Introduction to Modern Economic Growth*, Exercise 14.17 (MS pp. 558–559), in the
setting of §14.2: risk-neutral households with discount factor `δ = 1/(1+ρ) ∈ (0, 1)`, the
final good (14.25), and a deterministic innovation each period whose size `λ(L_R)` depends on
research employment (`λ` increasing, concave, differentiable). Reading of the exercise used here:
the period-`t` research firm hires `L_R` workers at the wage `w(q) = βq/(1−β)` and owns next
period's machine `λ(L_R)q`, which earns `βλ(L_R)q(L − L_R)` for one period before it is replaced.

* The research firm's interior optimum satisfies
  `δβλ'(L_R)q(L − L_R) = βq/(1−β)`, i.e. `δ(1−β)λ'(L_R)(L − L_R) = 1` (`exercise_14_17_foc`).
* On the BGP with constant `L_R`, quality grows by the factor `λ(L_R)` and the household's
  discounted expected wealth vanishes iff `δλ(L_R) < 1` (`exercise_14_17_tvc`).
* The planner maximises `Σδᵗq_t(L − L_R) = q₀(L − L_R)/(1 − δλ(L_R))` (constant `L_R`, up to the
  net-output constant). Its objective is strictly increasing on `[0, L_R^e]`, and any maximiser
  over `[0, L)` exceeds the equilibrium `L_R^e`: **innovations are too small in equilibrium**
  (`exercise_14_17_3`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set

section AghionHowittDiscreteTime

/-- Acemoglu, Exercise 14.17(2), MS p. 559: the research firm hiring `L_R` at the wage
`βq/(1−β)` and receiving next period's profit `βλ(L_R)q(L − L_R)` discounted by `δ` satisfies,
at an interior optimum, `δβλ'(L_R)q(L − L_R) = βq/(1−β)`; with `β, q > 0` this is
`δ(1−β)λ'(L_R)(L − L_R) = 1`. -/
theorem exercise_14_17_foc {lam : ℝ → ℝ} {dlam δ β q L LR : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 0 < q) (hd : HasDerivAt lam dlam LR)
    (hmax : IsLocalMax (fun x => δ * (β * lam x * q * (L - LR)) - β * q / (1 - β) * x) LR) :
    δ * (1 - β) * dlam * (L - LR) = 1 := by
  have h1β : 0 < 1 - β := by linarith
  have h : HasDerivAt (fun x => δ * (β * lam x * q * (L - LR)) - β * q / (1 - β) * x)
      (δ * (β * dlam * q * (L - LR)) - β * q / (1 - β) * 1) LR := by
    have h1 := ((((hd.const_mul β).mul_const q).mul_const (L - LR)).const_mul δ)
    exact h1.sub ((hasDerivAt_id LR).const_mul _)
  have h0 := hmax.hasDerivAt_eq_zero h
  have hb : 0 < β * q := mul_pos hβ0 hq
  field_simp at h0
  nlinarith

/-- Acemoglu, Exercise 14.17(2), MS p. 559: on the BGP, wealth (the value of the current
machine) is proportional to `q_t = λ(L_R)ᵗq₀`; the discounted value `δᵗa₀λᵗ` tends to `0` iff
`δλ(L_R) < 1` (for `δ, λ > 0`, `a₀ > 0`). -/
theorem exercise_14_17_tvc {δ lamR a0 : ℝ} (hδ : 0 < δ) (hl : 0 < lamR) (ha0 : 0 < a0) :
    Tendsto (fun t : ℕ => δ ^ t * (a0 * lamR ^ t)) atTop (𝓝 0) ↔ δ * lamR < 1 := by
  have e : (fun t : ℕ => δ ^ t * (a0 * lamR ^ t)) = fun t : ℕ => a0 * (δ * lamR) ^ t := by
    funext t; rw [mul_pow]; ring
  rw [e]
  have hp : 0 < δ * lamR := mul_pos hδ hl
  constructor
  · intro h
    by_contra hk
    have hk := not_lt.mp hk
    have hge : ∀ t : ℕ, a0 ≤ a0 * (δ * lamR) ^ t := fun t => by
      have : 1 ≤ (δ * lamR) ^ t := one_le_pow₀ hk
      nlinarith
    have : a0 ≤ 0 := ge_of_tendsto' h hge
    linarith
  · intro hk
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hk).const_mul a0

/-- Acemoglu, Exercise 14.17(3), MS p. 559: **innovations are too small in equilibrium**. Let
`λ > 0` be differentiable with derivative `λ'` antitone on `[0, L_R^e]` (concavity), `δ ∈ (0, 1)`,
`δλ < 1` on `[0, L)`, `0 < β < 1`, and let the equilibrium `L_R^e ∈ (0, L)` satisfy
`δ(1−β)λ'(L_R^e)(L − L_R^e) = 1` (`exercise_14_17_foc`). The planner's objective
`W(x) = (L − x)/(1 − δλ(x))` is strictly increasing on `[0, L_R^e]`, and every maximiser
`L_R^S ∈ [0, L)` of `W` over `[0, L)` satisfies `L_R^S > L_R^e`. -/
theorem exercise_14_17_3 {lam dlam : ℝ → ℝ} {δ β L Le : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hLe0 : 0 < Le) (hLe : Le < L) (hd : ∀ x, HasDerivAt lam (dlam x) x)
    (hanti : AntitoneOn dlam (Icc 0 Le)) (hpos : ∀ x, 0 < lam x)
    (hδl : ∀ x ∈ Ico 0 L, δ * lam x < 1) (heq : δ * (1 - β) * dlam Le * (L - Le) = 1) :
    StrictMonoOn (fun x => (L - x) / (1 - δ * lam x)) (Icc 0 Le) ∧
      ∀ LS ∈ Ico 0 L, (∀ x ∈ Ico 0 L, (L - x) / (1 - δ * lam x) ≤ (L - LS) / (1 - δ * lam LS)) →
        Le < LS := by
  have h1β : 0 < 1 - β := by linarith
  set W : ℝ → ℝ := fun x => (L - x) / (1 - δ * lam x) with hW
  -- the derivative of `W`
  have hWd : ∀ x ∈ Ico 0 L, HasDerivAt W
      ((-1 * (1 - δ * lam x) - (L - x) * (-(δ * dlam x))) / (1 - δ * lam x) ^ 2) x := by
    intro x hx
    have hden : 1 - δ * lam x ≠ 0 := by have := hδl x hx; linarith
    have hn : HasDerivAt (fun y => L - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub L
    have hdn : HasDerivAt (fun y => 1 - δ * lam y) (-(δ * dlam x)) x := by
      simpa using ((hd x).const_mul δ).const_sub 1
    exact hn.div hdn hden
  -- positivity of the derivative on `[0, L_R^e]`
  have hdLe : 0 < dlam Le := by
    have : 0 < δ * (1 - β) * (L - Le) := by
      have : 0 < L - Le := by linarith
      positivity
    by_contra hneg
    have hneg := not_lt.mp hneg
    have : δ * (1 - β) * dlam Le * (L - Le) ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ0.le h1β.le) hneg
      exact mul_nonpos_of_nonpos_of_nonneg this (by linarith)
    linarith
  have hnum : ∀ x ∈ Icc 0 Le,
      0 < -1 * (1 - δ * lam x) - (L - x) * (-(δ * dlam x)) := by
    intro x hx
    have hdx : dlam Le ≤ dlam x := hanti hx ⟨hLe0.le, le_rfl⟩ hx.2
    have hLx : L - Le ≤ L - x := by linarith [hx.2]
    have key : 1 / (1 - β) ≤ δ * dlam x * (L - x) := by
      have e : 1 / (1 - β) = δ * dlam Le * (L - Le) := by
        rw [div_eq_iff h1β.ne']; linarith
      rw [e]
      have h1 : δ * dlam Le ≤ δ * dlam x := mul_le_mul_of_nonneg_left hdx hδ0.le
      have h2 : 0 ≤ δ * dlam Le := by positivity
      calc δ * dlam Le * (L - Le) ≤ δ * dlam Le * (L - x) :=
            mul_le_mul_of_nonneg_left hLx h2
        _ ≤ δ * dlam x * (L - x) := mul_le_mul_of_nonneg_right h1 (by linarith [hx.2])
    have hgt : 1 < 1 / (1 - β) := by rw [lt_div_iff₀ h1β]; linarith
    have hl := hpos x
    nlinarith
  have hderiv_pos : ∀ x ∈ Icc 0 Le, 0 < (-1 * (1 - δ * lam x) - (L - x) * (-(δ * dlam x))) /
      (1 - δ * lam x) ^ 2 := fun x hx => by
    have hden : 1 - δ * lam x ≠ 0 := by
      have := hδl x ⟨hx.1, lt_of_le_of_lt hx.2 hLe⟩; linarith
    exact div_pos (hnum x hx) (by positivity)
  have hmono : StrictMonoOn W (Icc 0 Le) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 Le)
    · intro x hx
      exact (hWd x ⟨hx.1, lt_of_le_of_lt hx.2 hLe⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxI : x ∈ Icc 0 Le := ⟨hx.1.le, hx.2.le⟩
      rw [(hWd x ⟨hxI.1, lt_of_le_of_lt hxI.2 hLe⟩).deriv]
      exact hderiv_pos x hxI
  refine ⟨hmono, fun LS hLS hmax => ?_⟩
  by_contra hle
  have hle := not_lt.mp hle
  rcases lt_or_eq_of_le hle with hlt | heq'
  · have := hmono ⟨hLS.1, hle⟩ ⟨hLe0.le, le_rfl⟩ hlt
    have := hmax Le ⟨hLe0.le, hLe⟩
    simp only [hW] at *
    linarith
  · subst heq'
    have hloc : IsLocalMax W LS := by
      filter_upwards [Ioo_mem_nhds hLe0 hLe] with x hx
      exact hmax x ⟨hx.1.le, hx.2⟩
    have h0 := hloc.hasDerivAt_eq_zero (hWd LS hLS)
    have := hderiv_pos LS ⟨hLS.1, le_rfl⟩
    linarith

end AghionHowittDiscreteTime

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Innovation by incumbents and entrants (Acemoglu, §§14.3.1–14.3.2)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 14, §§14.3.1–14.3.2
(MS pp. 522–532), with Exercises 14.1(2) and 14.22. Final good
`Y = (1−β)⁻¹(∫qᵝx^{1−β})Lᵝ` (14.32); incumbents improve their own line `q ↦ λq` at the rate `φz`
for spending `zq`; entrants replace the incumbent with quality `κq` (`κ > λ > 1`) at the rate
`ẑη(ẑ)` per line, each unit of spending (per unit of `q`) giving the rate `η(ẑ)`.

* (14.33) bundled as `incumbentEntrant_Inada` (continuity, `η` strictly decreasing, `zη(z)`
  strictly increasing, `η → 0` at `∞`, `η → ∞` at `0⁺`); instance `η(z) = Bz^{−α}`,
  `0 < α < 1` (`incumbentEntrant_Inada_rpow`).
* Statics (14.36)–(14.42): price `1`, `x = qL`, profit `βqL`, output per line `qL/(1−β)`,
  spending `(1−β)qL` (`incumbentEntrant_monopoly`, from AKMM `eq_13_33`;
  `incumbentEntrant_line_output`) and the aggregates (14.41)–(14.42)
  (`equation_14_41_42`).
* The BGP (14.46)–(14.51): `V(q) = q/(φ(λ−1))` (`equation_14_47`), `V(q) = βLq/(r + ẑη(ẑ))`
  from the HJB (14.43) (`equation_14_48`), free entry `V(q) = q/(κη(ẑ))`, `η(ẑ*) = φ(λ−1)/κ`
  with a unique `ẑ* > 0` (`equation_14_49`, `equation_14_49_exists_unique`); free entry holds
  with equality (14.59) (`equation_14_59`),
  `r* = φ(λ−1)βL − ẑ*η(ẑ*)` (`equation_14_50`) and `g* = (r* − ρ)/θ` (`equation_14_51`).
* **Proposition 14.5**: `g*` is a strictly decreasing function of `ẑ*`, and a more radical
  entry technology (larger `κ`) raises `ẑ*` and lowers `g*` (`proposition_14_5`).
* (14.55), (14.57): the growth decomposition and incumbents' effort (`equation_14_55_57`);
  (14.56) holds iff `z* > 0` and `r* > g*`, and implies `g* > 0` (`equation_14_56`).
* **Proposition 14.6**: under (14.33) and (14.56) the BGP is unique, with `g* > 0`, `z* > 0`,
  the TVC `r* > g*` and the decomposition (14.55) (`proposition_14_6`); the household plan
  on the BGP is optimal (`incumbentEntrant_household_bgp`, from Ch 8
  `household_sufficiency`); Case 1 of the proof (no transitional dynamics when (14.46)
  holds everywhere) (`proposition_14_6_case1`). The proof's claim that (14.46) forces `V`
  linear is false on its own (`proposition_14_6_linearity_printed_false`); (14.60)
  (`equation_14_60`); Case 2's value equation (`proposition_14_6_case2_value_growth`) and its
  final stationarity condition, which lacks a factor `κ` (`proposition_14_6_case2_corrected`,
  `proposition_14_6_case2_printed_false`).
* (14.58): a firm survives to `t` with probability `e^{−ẑ*η(ẑ*)(t−s)} → 0`, and its expected
  size conditional on survival grows at `(λ−1)φz*` (`equation_14_58`).
* **Exercise 14.22**: incumbents never use the entrants' radical technology
  (`exercise_14_22`).
* **Exercise 14.1(2)** (§14.1 baseline model with an incumbent R&D advantage `φ`): the
  incumbent's return per unit of research is `φ(λ−1)/λ − 1`, so zero incumbent R&D is optimal
  iff `φ ≤ λ/(λ−1)` (`exercise_14_1_2_incumbentEntrant`); the printed "for any value of `φ`" is
  false
  (`exercise_14_1_2_incumbentEntrant_printed_false`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory ProbabilityTheory AKMM.Growth
open Acemoglu.NeoclassicalGrowth

section IncumbentEntrantPrimitives

/-- Acemoglu, (14.33), MS p. 524, with the maintained assumptions on `η`: continuous and
strictly decreasing on `(0, ∞)`, `zη(z)` strictly increasing, `η(z) → 0` as `z → ∞` and
`η(z) → ∞` as `z → 0⁺`. -/
def incumbentEntrant_Inada (η : ℝ → ℝ) : Prop :=
  ContinuousOn η (Ioi 0) ∧ StrictAntiOn η (Ioi 0) ∧ StrictMonoOn (fun z => z * η z) (Ioi 0) ∧
    Tendsto η atTop (𝓝 0) ∧ Tendsto η (𝓝[>] 0) atTop

/-- Acemoglu, §14.3.3, MS p. 533: the frequently used form `η(z) = Bz^{−α}` with `B > 0` and
`0 < α < 1` satisfies (14.33) and the maintained assumptions (`incumbentEntrant_Inada`). -/
theorem incumbentEntrant_Inada_rpow {B α : ℝ} (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1) :
    incumbentEntrant_Inada (fun z => B * z ^ (-α)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ((continuousAt_id.rpow_const (Or.inl (ne_of_gt hz))).const_mul B).continuousWithinAt
  · intro a ha b hb hab
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ha hab (by linarith)) hB
  · intro a ha b hb hab
    simp only
    have e : ∀ z : ℝ, 0 < z → z * (B * z ^ (-α)) = B * z ^ (1 - α) := fun z hz => by
      rw [Real.rpow_sub hz, Real.rpow_one, Real.rpow_neg hz.le]
      field_simp
    rw [e a ha, e b hb]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt ha) hab (by linarith)) hB
  · simpa using (tendsto_rpow_neg_atTop hα0).const_mul B
  · exact (tendsto_rpow_neg_nhdsGT_zero (by linarith : -α < 0)).const_mul_atTop hB

/-- Acemoglu, (14.49), MS p. 527: under (14.33) the equation `η(ẑ) = c` has a unique
solution `ẑ > 0` for every `c > 0` (intermediate value theorem and strict monotonicity). -/
theorem equation_14_49_exists_unique {η : ℝ → ℝ} (hη : incumbentEntrant_Inada η) {c : ℝ}
    (hc : 0 < c) : ∃! z, 0 < z ∧ η z = c := by
  obtain ⟨hcont, hanti, -, htop, hzero⟩ := hη
  obtain ⟨b, hb⟩ := (htop.eventually (gt_mem_nhds hc)).exists_forall_of_atTop
  set b' := max b 1
  have hb'1 : 0 < b' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hb'2 : η b' < c := hb b' (le_max_left _ _)
  obtain ⟨a, ha1, ha2⟩ :=
    ((hzero.eventually (eventually_gt_atTop c)).and (Ioo_mem_nhdsGT hb'1)).exists
  have hab : a ≤ b' := ha2.2.le
  have hsub : Icc a b' ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le ha2.1 hx.1
  obtain ⟨z, hz, hzc⟩ := intermediate_value_Icc' hab (hcont.mono hsub) ⟨hb'2.le, ha1.le⟩
  refine ⟨z, ⟨hsub hz, hzc⟩, ?_⟩
  rintro y ⟨hy, hyc⟩
  exact hanti.injOn hy (hsub hz) (hyc.trans hzc.symm)

/-- Acemoglu, (14.59) and observation [A] of the proof of Proposition 14.6, MS p. 530: **free
entry holds with equality**. Under (14.33), for any value `V(κq) > 0` of a successful entry, the
return `η(ẑ)V(κq)` from one unit of entry spending exceeds its cost `q` for all small `ẑ > 0`;
so `ẑ = 0` is not an equilibrium and (14.44) holds as an equality. -/
theorem equation_14_59 {η : ℝ → ℝ} (hη : incumbentEntrant_Inada η) {V q : ℝ} (hV : 0 < V) :
    ∀ᶠ z in 𝓝[>] 0, q < η z * V :=
  (hη.2.2.2.2.atTop_mul_const hV).eventually (eventually_gt_atTop q)

end IncumbentEntrantPrimitives

section IncumbentEntrantStatics

/-- Acemoglu, (14.36)–(14.40), MS p. 525: **the monopolist on a line of quality `q`**. Facing
the inverse demand `p(x) = qᵝLᵝx^{−β}` from (14.32) with marginal cost `ψ = 1 − β`, profit
`qᵝLᵝx^{1−β} − (1−β)x` is maximised over `x ≥ 0` at `x = qL` (14.39), where the price is `1`
(14.38) and the profit is `βqL` (14.40). From AKMM `eq_13_33` with `A = qᵝ`. -/
theorem incumbentEntrant_monopoly {β q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hL : 0 < L) (hx : 0 ≤ x) :
    q ^ β * L ^ β * x ^ (1 - β) - (1 - β) * x ≤
        q ^ β * L ^ β * (q * L) ^ (1 - β) - (1 - β) * (q * L) ∧
      q ^ β * L ^ β * (q * L) ^ (-β) = 1 ∧
      1 * (q * L) - (1 - β) * (q * L) = β * q * L := by
  have h1β : 0 < 1 - β := by linarith
  have hX : romerXMon (q ^ β) β (1 - β) L = q * L := by
    unfold romerXMon romerX
    rw [mul_div_assoc, div_self h1β.ne', mul_one, ← Real.rpow_mul hq.le,
      mul_one_div_cancel hβ0.ne', Real.rpow_one]
  have h := eq_13_33 (A := q ^ β) (φ := β) (ψ := 1 - β) (Ly := L) (by positivity) hβ0 hβ1 h1β
    hL hx
  rw [hX] at h
  refine ⟨?_, ?_, by ring⟩
  · have := h.1
    linarith [show q ^ β * L ^ β = q ^ β * L ^ β from rfl]
  · have h2 := h.2
    rw [div_self h1β.ne'] at h2
    exact h2

/-- Acemoglu, (14.41)–(14.42), MS p. 525: with `x = qL`, a line contributes
`(1−β)⁻¹qᵝ(qL)^{1−β}Lᵝ = qL/(1−β)` to output and `(1−β)qL` to machine spending. -/
theorem incumbentEntrant_line_output {β q L : ℝ} (hβ1 : β < 1) (hq : 0 < q) (hL : 0 < L) :
    1 / (1 - β) * (q ^ β * (q * L) ^ (1 - β)) * L ^ β = q * L / (1 - β) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have e : q ^ β * (q * L) ^ (1 - β) * L ^ β = q * L := by
    rw [Real.mul_rpow hq.le hL.le]
    rw [show q ^ β * (q ^ (1 - β) * L ^ (1 - β)) * L ^ β =
      (q ^ β * q ^ (1 - β)) * (L ^ (1 - β) * L ^ β) by ring, ← Real.rpow_add hq,
      ← Real.rpow_add hL, show β + (1 - β) = 1 by ring, show 1 - β + β = 1 by ring,
      Real.rpow_one, Real.rpow_one]
  rw [show 1 / (1 - β) * (q ^ β * (q * L) ^ (1 - β)) * L ^ β =
    q ^ β * (q * L) ^ (1 - β) * L ^ β / (1 - β) by ring, e]

/-- Acemoglu, (14.41)–(14.42), MS p. 525: **aggregates**. With every line at `x = qL`, output
is `Y = QL/(1−β)` and machine spending `X = (1−β)QL`, where `Q = ∫₀¹q(ν)dν`. -/
theorem equation_14_41_42 {β L : ℝ} {q : ℝ → ℝ} (hβ1 : β < 1) (hL : 0 < L)
    (hq : ∀ ν, 0 < q ν) :
    ∫ ν in (0 : ℝ)..1, 1 / (1 - β) * (q ν ^ β * (q ν * L) ^ (1 - β)) * L ^ β =
        (∫ ν in (0 : ℝ)..1, q ν) * L / (1 - β) ∧
      ∫ ν in (0 : ℝ)..1, (1 - β) * (q ν * L) = (1 - β) * (∫ ν in (0 : ℝ)..1, q ν) * L := by
  refine ⟨?_, ?_⟩
  · rw [show (fun ν => 1 / (1 - β) * (q ν ^ β * (q ν * L) ^ (1 - β)) * L ^ β) =
      fun ν => q ν * (L / (1 - β)) by
        funext ν; rw [incumbentEntrant_line_output hβ1 (hq ν) hL]; ring,
      intervalIntegral.integral_mul_const]
    ring
  · rw [show (fun ν => (1 - β) * (q ν * L)) = fun ν => q ν * ((1 - β) * L) by funext ν; ring,
      intervalIntegral.integral_mul_const]
    ring

end IncumbentEntrantStatics

section IncumbentEntrantBGP

/-- Acemoglu, (14.46)–(14.47), MS p. 527: with `V(q) = vq`, the incumbent's interior
first-order condition `φ(V(λq) − V(q)) = q` at some `q > 0` gives `v = 1/(φ(λ−1))`. -/
theorem equation_14_47 {φ lam v q : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hq : 0 < q)
    (h : φ * (v * (lam * q) - v * q) = q) : v = 1 / (φ * (lam - 1)) := by
  have hl : 0 < lam - 1 := by linarith
  rw [eq_div_iff (by positivity)]
  have : q * (v * φ * (lam - 1) - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- Acemoglu, (14.43) and (14.48), MS pp. 526–527: **the HJB equation on the BGP**. With
`V(q) = vq`, `V̇ = 0`, incumbent effort `z` and the interior condition (14.46)
`φ(V(λq) − V(q)) = q`, the HJB equation `rV = βqL − zq + φz(V(λq) − V(q)) − ẑη(ẑ)V`
reduces to `rV = βqL − ẑη(ẑ)V`, i.e. `v = βL/(r + ẑη(ẑ))` when `r + ẑη(ẑ) > 0`. -/
theorem equation_14_48 {β L φ lam v q r z s : ℝ} (hq : 0 < q) (hrs : 0 < r + s)
    (hfoc : φ * (v * (lam * q) - v * q) = q)
    (hjb : r * (v * q) = β * q * L - z * q + φ * z * (v * (lam * q) - v * q) - s * (v * q)) :
    v = β * L / (r + s) := by
  rw [eq_div_iff hrs.ne']
  have h2 : φ * z * (v * (lam * q) - v * q) = z * q := by
    rw [show φ * z * (v * (lam * q) - v * q) = z * (φ * (v * (lam * q) - v * q)) by ring, hfoc]
  rw [h2] at hjb
  have : q * (v * (r + s) - β * L) = 0 := by linear_combination hjb
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- Acemoglu, (14.44) and (14.49), MS pp. 526–527: **free entry and the entrants' effort**.
With `V(q) = vq`, free entry `η(ẑ)V(κq) = q` at some `q > 0` gives `v = 1/(κη(ẑ))`; combined
with `v = 1/(φ(λ−1))` from (14.47) it gives `κη(ẑ) = φ(λ−1)`, i.e.
`φ(λ−1)/(κη(ẑ)) = 1`. -/
theorem equation_14_49 {φ lam κ v q e : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hq : 0 < q)
    (hv : v = 1 / (φ * (lam - 1))) (hfree : e * (v * (κ * q)) = q) :
    κ * e = φ * (lam - 1) ∧ φ * (lam - 1) / (κ * e) = 1 := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  have hl1 : lam - 1 ≠ 0 := by linarith
  subst hv
  have h1 : κ * e = φ * (lam - 1) := by
    field_simp at hfree
    nlinarith
  refine ⟨h1, ?_⟩
  rw [h1, div_self hl.ne']

/-- Acemoglu, (14.50)–(14.51), MS pp. 527–528: with `v = 1/(φ(λ−1))` and `v = βL/(r + ẑη(ẑ))`,
the BGP interest rate is `r* = φ(λ−1)βL − ẑη(ẑ)`, and the Euler equation `θg = r − ρ` gives
`g* = (φ(λ−1)βL − ẑη(ẑ) − ρ)/θ`. -/
theorem equation_14_50_51 {β L φ lam θ ρ v r s g : ℝ} (hφ : 0 < φ) (hlam : 1 < lam)
    (hθ : 0 < θ) (hrs : 0 < r + s) (h47 : v = 1 / (φ * (lam - 1)))
    (h48 : v = β * L / (r + s)) (heuler : θ * g = r - ρ) :
    r = φ * (lam - 1) * β * L - s ∧ g = (φ * (lam - 1) * β * L - s - ρ) / θ := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  have hl1 : lam - 1 ≠ 0 := by linarith
  have hr : r = φ * (lam - 1) * β * L - s := by
    rw [h47] at h48
    field_simp at h48
    linarith
  refine ⟨hr, ?_⟩
  rw [eq_div_iff hθ.ne', ← hr]
  linarith

/-- Acemoglu, (14.50), MS p. 527: the BGP interest rate `r* = φ(λ−1)βL − ẑ*η(ẑ*)`. -/
def equation_14_50 (β L φ lam s : ℝ) : ℝ := φ * (lam - 1) * β * L - s

/-- Acemoglu, (14.51), MS p. 528: the BGP growth rate `g* = (φ(λ−1)βL − ẑ*η(ẑ*) − ρ)/θ`. -/
noncomputable def equation_14_51 (β L φ lam θ ρ s : ℝ) : ℝ :=
  (φ * (lam - 1) * β * L - s - ρ) / θ

/-- Acemoglu, Proposition 14.5, MS p. 528: **entry and growth are negatively related**. (1) If
`zη(z)` is strictly increasing on `(0, ∞)`, then `g* = (φ(λ−1)βL − ẑη(ẑ) − ρ)/θ` (14.51) is a
strictly decreasing function of `ẑ`. (2) Varying the size `κ` of radical innovations: if
`κ₁ < κ₂` and `ẑᵢ > 0` solve `κᵢη(ẑᵢ) = φ(λ−1)` (14.49) with `η` strictly decreasing, then
`ẑ₁ < ẑ₂` and `g*` falls. -/
theorem proposition_14_5 {β L φ lam θ ρ : ℝ} {η : ℝ → ℝ} (hθ : 0 < θ)
    (hmono : StrictMonoOn (fun z => z * η z) (Ioi 0)) :
    StrictAntiOn (fun z => equation_14_51 β L φ lam θ ρ (z * η z)) (Ioi 0) ∧
      ∀ {κ1 κ2 z1 z2 : ℝ}, StrictAntiOn η (Ioi 0) → 0 < κ1 → κ1 < κ2 → 0 < z1 → 0 < z2 →
        κ1 * η z1 = φ * (lam - 1) → κ2 * η z2 = φ * (lam - 1) → 0 < φ * (lam - 1) →
        z1 < z2 ∧ equation_14_51 β L φ lam θ ρ (z2 * η z2) <
          equation_14_51 β L φ lam θ ρ (z1 * η z1) := by
  have hanti : StrictAntiOn (fun z => equation_14_51 β L φ lam θ ρ (z * η z)) (Ioi 0) := by
    intro a ha b hb hab
    have := hmono ha hb hab
    simp only [equation_14_51]
    exact div_lt_div_of_pos_right (by linarith) hθ
  refine ⟨hanti, ?_⟩
  intro κ1 κ2 z1 z2 hη hκ1 hκ12 hz1 hz2 h1 h2 hc
  have hz12 : z1 < z2 := by
    by_contra hle
    have hle := not_lt.mp hle
    have hηle : η z1 ≤ η z2 := hη.antitoneOn hz2 hz1 hle
    have hη2 : 0 < η z2 := by
      have : 0 < κ2 * η z2 := by rw [h2]; exact hc
      exact pos_of_mul_pos_right this (by linarith)
    have : κ1 * η z1 < κ2 * η z2 := by
      calc κ1 * η z1 ≤ κ1 * η z2 := mul_le_mul_of_nonneg_left hηle hκ1.le
        _ < κ2 * η z2 := mul_lt_mul_of_pos_right hκ12 hη2
    linarith
  exact ⟨hz12, hanti hz1 hz2 hz12⟩

/-- Acemoglu, (14.55) and (14.57), MS pp. 528–529: on the BGP the growth rate of `Q` is
`g* = (λ−1)φz* + (κ−1)ẑ*η(ẑ*)` (14.55), so incumbents' contribution is
`(λ−1)φz* = g* − (κ−1)ẑ*η(ẑ*)` (14.57) and
`z* = (g* − (κ−1)ẑ*η(ẑ*))/((λ−1)φ)`. -/
theorem equation_14_55_57 {φ lam κ z s g : ℝ} (hφ : 0 < φ) (hlam : 1 < lam)
    (h55 : g = (lam - 1) * φ * z + (κ - 1) * s) :
    (lam - 1) * φ * z = g - (κ - 1) * s ∧ z = (g - (κ - 1) * s) / ((lam - 1) * φ) := by
  have hl : 0 < (lam - 1) * φ := mul_pos (by linarith) hφ
  refine ⟨by linarith, ?_⟩
  rw [eq_div_iff hl.ne']
  linarith

/-- Acemoglu, (14.56), MS p. 529: with `r* = φ(λ−1)βL − s`, `g* = (r* − ρ)/θ` and
`z* = (g* − (κ−1)s)/((λ−1)φ)` (`s = ẑ*η(ẑ*)`), condition (14.56)
`φ(λ−1)βL − (θ(κ−1)+1)s > ρ > (1−θ)(φ(λ−1)βL − s)` holds iff `z* > 0` and `r* > g*` (the TVC);
when `κ > 1` and `s ≥ 0` it implies `g* > 0`. -/
theorem equation_14_56 {β L φ lam κ θ ρ s : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hθ : 0 < θ) :
    ((φ * (lam - 1) * β * L - (θ * (κ - 1) + 1) * s > ρ ∧
        ρ > (1 - θ) * (φ * (lam - 1) * β * L - s)) ↔
      (0 < (equation_14_51 β L φ lam θ ρ s - (κ - 1) * s) / ((lam - 1) * φ) ∧
        equation_14_51 β L φ lam θ ρ s < equation_14_50 β L φ lam s)) ∧
      (1 < κ → 0 ≤ s → φ * (lam - 1) * β * L - (θ * (κ - 1) + 1) * s > ρ →
        0 < equation_14_51 β L φ lam θ ρ s) := by
  have hl : 0 < (lam - 1) * φ := mul_pos (by linarith) hφ
  unfold equation_14_51 equation_14_50
  refine ⟨?_, fun hκ hs h => ?_⟩
  · rw [div_pos_iff_of_pos_right hl, sub_pos, lt_div_iff₀ hθ, div_lt_iff₀ hθ]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      constructor <;> nlinarith
  · apply div_pos _ hθ
    nlinarith [mul_nonneg (mul_nonneg hθ.le (by linarith : (0 : ℝ) ≤ κ - 1)) hs]

end IncumbentEntrantBGP

section IncumbentEntrantProposition

/-- Acemoglu, §14.3.2 with Ch 8, MS pp. 314–316, 526: **the household on the BGP**. With a
constant interest rate `r`, wage `w₀e^{gt}`, assets `a₀e^{gt}` and consumption `c₀e^{gt}`
(`c₀ > 0`), the budget `ga₀ = ra₀ + w₀ − c₀`, the CRRA Euler equation `θg = r − ρ` and the TVC
`g < r`, the plan is optimal for the Ch 8 household with `u'(c) = c^{−θ}` (`n = 0`). From
Ch 8 `household_sufficiency`. -/
theorem incumbentEntrant_household_bgp {θ ρ r g a0 w0 c0 : ℝ} {u : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) u) (hu : ∀ y, 0 < y → HasDerivAt u (y ^ (-θ)) y)
    (hc0 : 0 < c0) (hbudget : g * a0 = r * a0 + w0 - c0) (heuler : θ * g = r - ρ)
    (htvc : g < r) :
    HouseholdOptimal ρ 0 u (fun _ => r) (fun t => w0 * Real.exp (g * t)) a0
      (fun t => a0 * Real.exp (g * t)) (fun t => c0 * Real.exp (g * t)) := by
  have hμ : ∀ t, (c0 * Real.exp (g * t)) ^ (-θ) = c0 ^ (-θ) * Real.exp (-θ * g * t) := by
    intro t
    rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  refine (household_sufficiency (n := 0) (u' := fun y => y ^ (-θ))
    (μ := fun t => (c0 * Real.exp (g * t)) ^ (-θ)) continuous_const hconc hu
    (fun y hy => Real.rpow_pos_of_pos hy _) (by simp) (fun t _ => by positivity)
    (by fun_prop) (fun t _ => ?_) (fun t _ => rfl) (fun t _ => ?_) ?_).2
  · have h := ((hasDerivAt_id' t).const_mul g).exp.const_mul a0
    convert h using 1
    linear_combination (-Real.exp (g * t)) * hbudget
  · simp only [hμ]
    have h := ((hasDerivAt_id' t).const_mul (-θ * g)).exp.const_mul (c0 ^ (-θ))
    convert h using 1
    linear_combination (c0 ^ (-θ) * Real.exp (-θ * g * t)) * heuler
  · have e : (fun t => Real.exp (-(ρ - 0) * t) * (c0 * Real.exp (g * t)) ^ (-θ) *
        (a0 * Real.exp (g * t))) = fun t => a0 * c0 ^ (-θ) * Real.exp ((g - r) * t) := by
      funext t
      rw [hμ, show (g - r) * t = -(ρ - 0) * t + -θ * g * t + g * t by
        linear_combination t * heuler, Real.exp_add, Real.exp_add]
      ring
    rw [e]
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr htvc))).const_mul (a0 * c0 ^ (-θ))
    simpa [Function.comp_def] using h

/-- Acemoglu, Proposition 14.6, MS p. 530 (BGP part): **existence and uniqueness of the
interior BGP**. Under (14.33) (`incumbentEntrant_Inada`), `φ > 0`, `κ > λ > 1`, `θ > 0`: there
is a unique `ẑ* > 0` with `κη(ẑ*) = φ(λ−1)` (14.49), and if (14.56) holds at `s = ẑ*η(ẑ*)`,
then with `r*` (14.50), `g*` (14.51) and `z* = (g* − (κ−1)s)/((λ−1)φ)` (14.57): `ẑ* > 0`,
`g* > 0`, `z* > 0`, the TVC `r* > g*`, and the decomposition (14.55)
`g* = (λ−1)φz* + (κ−1)ẑ*η(ẑ*)`. -/
theorem proposition_14_6 {β L φ lam κ θ ρ : ℝ} {η : ℝ → ℝ} (hη : incumbentEntrant_Inada η)
    (hφ : 0 < φ) (hlam : 1 < lam) (hκ : lam < κ) (hθ : 0 < θ) :
    ∃! zh, 0 < zh ∧ κ * η zh = φ * (lam - 1) ∧
      (φ * (lam - 1) * β * L - (θ * (κ - 1) + 1) * (zh * η zh) > ρ →
        ρ > (1 - θ) * (φ * (lam - 1) * β * L - zh * η zh) →
        0 < equation_14_51 β L φ lam θ ρ (zh * η zh) ∧
        0 < (equation_14_51 β L φ lam θ ρ (zh * η zh) - (κ - 1) * (zh * η zh)) /
          ((lam - 1) * φ) ∧
        equation_14_51 β L φ lam θ ρ (zh * η zh) < equation_14_50 β L φ lam (zh * η zh) ∧
        equation_14_51 β L φ lam θ ρ (zh * η zh) =
          (lam - 1) * φ * ((equation_14_51 β L φ lam θ ρ (zh * η zh) -
            (κ - 1) * (zh * η zh)) / ((lam - 1) * φ)) + (κ - 1) * (zh * η zh)) := by
  have hκ0 : 0 < κ := by linarith
  have hc : 0 < φ * (lam - 1) / κ := div_pos (mul_pos hφ (by linarith)) hκ0
  obtain ⟨zh, ⟨hzh, hzc⟩, huniq⟩ := equation_14_49_exists_unique hη hc
  have hκη : κ * η zh = φ * (lam - 1) := by rw [hzc]; field_simp
  have hηpos : 0 < η zh := by rw [hzc]; exact hc
  have hs : 0 ≤ zh * η zh := by positivity
  refine ⟨zh, ⟨hzh, hκη, fun h1 h2 => ?_⟩, ?_⟩
  · have h56 := (equation_14_56 (β := β) (L := L) (κ := κ) (ρ := ρ) (s := zh * η zh) hφ hlam
      hθ)
    obtain ⟨hz, htvc⟩ := h56.1.1 ⟨h1, h2⟩
    refine ⟨h56.2 (by linarith) hs h1, hz, htvc, ?_⟩
    have hl : (lam - 1) * φ ≠ 0 := (mul_pos (by linarith) hφ).ne'
    rw [mul_div_cancel₀ _ hl]
    ring
  · rintro y ⟨hy, hyκ, -⟩
    exact huniq y ⟨hy, by rw [eq_div_iff hκ0.ne']; linarith⟩

/-- Acemoglu, Proposition 14.6, proof, Case 1, MS p. 531: **no transitional dynamics**. Suppose
`V(t, q) = v(t)q` and (14.46) holds at all dates, `φ(λ−1)v(t) = 1`; free entry holds with
equality, `κη(ẑ(t))v(t) = 1` with `ẑ(t) > 0`; and the HJB equation
`r(t)v(t) − v̇(t) = βL − ẑ(t)η(ẑ(t))v(t)`. If `η` is injective on `(0, ∞)` and `ẑ* > 0` solves
`κη(ẑ*) = φ(λ−1)`, then at every date `v(t) = 1/(φ(λ−1))`, `ẑ(t) = ẑ*` and
`r(t) = φ(λ−1)βL − ẑ*η(ẑ*) = r*`. -/
theorem proposition_14_6_case1 {β L φ lam κ zs : ℝ} {η v v' zh r : ℝ → ℝ} (hφ : 0 < φ)
    (hlam : 1 < lam) (hκ : 0 < κ) (hinj : InjOn η (Ioi 0)) (hzs : 0 < zs)
    (hzsη : κ * η zs = φ * (lam - 1)) (h46 : ∀ t, φ * (lam - 1) * v t = 1)
    (hfree : ∀ t, κ * η (zh t) * v t = 1) (hzh : ∀ t, 0 < zh t)
    (hv : ∀ t, HasDerivAt v (v' t) t)
    (hjb : ∀ t, r t * v t - v' t = β * L - zh t * η (zh t) * v t) :
    ∀ t, v t = 1 / (φ * (lam - 1)) ∧ zh t = zs ∧ r t = φ * (lam - 1) * β * L - zs * η zs := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  have hl1 : lam - 1 ≠ 0 := by linarith
  have hvc : ∀ t, v t = 1 / (φ * (lam - 1)) := fun t => by
    rw [eq_div_iff hl.ne']; linarith [h46 t]
  have hvfun : v = fun _ => 1 / (φ * (lam - 1)) := funext hvc
  intro t
  have hv0 : v' t = 0 := by
    have h := hv t
    rw [hvfun] at h
    exact h.unique (hasDerivAt_const t _)
  have hη : η (zh t) = η zs := by
    have h := hfree t
    rw [hvc t] at h
    have : κ * η (zh t) = φ * (lam - 1) := by
      field_simp at h; linarith
    have hκne : κ ≠ 0 := hκ.ne'
    apply mul_left_cancel₀ hκne
    rw [this, hzsη]
  have hz : zh t = zs := hinj (hzh t) hzs hη
  refine ⟨hvc t, hz, ?_⟩
  have h := hjb t
  rw [hv0, hvc t, hz] at h
  field_simp at h
  linarith

/-- Acemoglu, Proposition 14.6, proof, MS p. 530: **"in an interior BGP `V` must be linear in
`q`" does not follow from (14.46) alone**. With `φ = 1`, `λ = 2`, the affine `V(q) = q + 1`
satisfies `φ(V(λq) − V(q)) = q` for every `q`, but is not of the form `vq`. (Linearity needs
the HJB equation and free entry as well; the text's BGP analysis assumes it.) -/
theorem proposition_14_6_linearity_printed_false :
    (∀ q : ℝ, 1 * (((2 * q) + 1) - (q + 1)) = q) ∧ ¬ ∃ v : ℝ, ∀ q : ℝ, q + 1 = v * q := by
  refine ⟨fun q => by ring, ?_⟩
  rintro ⟨v, hv⟩
  have := hv 0
  norm_num at this

/-- Acemoglu, (14.60), MS p. 530: **differentiating free entry**. If `η(ẑ(t))V(t) = q` for all
`t` (`V(t)` the value of quality `κq`), with `ẑ, V` differentiable at `t`, `η` differentiable
at `ẑ(t)`, and `η, η', ẑ, V ≠ 0` there, then `ẑ̇/ẑ = (1/ε_η)·V̇/V` with the elasticity
`ε_η = −η'(ẑ)ẑ/η(ẑ)`. -/
theorem equation_14_60 {η zh V : ℝ → ℝ} {η' zh' V' q t : ℝ}
    (hη : HasDerivAt η η' (zh t)) (hz : HasDerivAt zh zh' t) (hV : HasDerivAt V V' t)
    (hfree : ∀ s, η (zh s) * V s = q) (hη0 : η (zh t) ≠ 0) (hη'0 : η' ≠ 0) (hz0 : zh t ≠ 0)
    (hV0 : V t ≠ 0) :
    zh' / zh t = 1 / (-(η' * zh t) / η (zh t)) * (V' / V t) := by
  have hd : HasDerivAt (fun s => η (zh s) * V s) (η' * zh' * V t + η (zh t) * V') t :=
    (hη.comp t hz).mul hV
  have hc : (fun s => η (zh s) * V s) = fun _ => q := funext hfree
  rw [hc] at hd
  have h0 : η' * zh' * V t + η (zh t) * V' = 0 := hd.unique (hasDerivAt_const t q)
  have hzd : zh' = -(η (zh t) * V') / (η' * V t) := by
    field_simp
    linear_combination h0
  rw [hzd]
  field_simp

/-- Acemoglu, Proposition 14.6, proof, Case 2, MS p. 531: when the incumbent does no research
(`z = 0`) the HJB equation is `rV − V̇ = βqL − ẑη(ẑ)V`; with free entry on the line below,
`η(ẑ(q/κ))V(q) = q/κ`, the value grows at `V̇/V = r + ẑη(ẑ) − κβLη(ẑ(q/κ))`. -/
theorem proposition_14_6_case2_value_growth {β L q r s V V' e κ : ℝ} (hV : V ≠ 0)
    (hjb : r * V - V' = β * q * L - s * V) (hfree : e * V = q / κ) (hκ : κ ≠ 0) :
    V' / V = r + s - κ * β * L * e := by
  have hq : q = κ * e * V := by field_simp at hfree; linarith
  rw [div_eq_iff hV]
  rw [hq] at hjb
  linarith

/-- Acemoglu, Proposition 14.6, proof, Case 2, MS p. 532 (**corrected**): the analogous
growth equation one rung up is `V̇(κq)/V(κq) = r + ẑ(κq)η(ẑ(κq)) − κβLη(ẑ(q))`, so stationarity
at a common `ẑ` reads `r + ẑη(ẑ) = κβLη(ẑ)`; at `κη(ẑ*) = φ(λ−1)` it gives `r = r*` of (14.50). -/
theorem proposition_14_6_case2_corrected {β L φ lam κ r s e : ℝ} (hκη : κ * e = φ * (lam - 1))
    (hstat : r + s - κ * β * L * e = 0) : r = equation_14_50 β L φ lam s := by
  unfold equation_14_50
  have : κ * β * L * e = φ * (lam - 1) * β * L := by
    rw [show κ * β * L * e = (κ * e) * β * L by ring, hκη]
  linarith

/-- Acemoglu, Proposition 14.6, proof, Case 2, MS p. 532: **the printed stationarity condition
lacks `κ`**. On the BGP (`r = r*`, `κη(ẑ*) = φ(λ−1)`), the printed
`r + ẑη(ẑ) − βLη(ẑ) = 0` fails whenever `κ > 1` and `φ(λ−1)βL > 0`: its left side is
`φ(λ−1)βL(1 − 1/κ) > 0`. -/
theorem proposition_14_6_case2_printed_false {β L φ lam κ s e : ℝ} (hκ : 1 < κ)
    (hκη : κ * e = φ * (lam - 1)) (hpos : 0 < φ * (lam - 1) * β * L) :
    equation_14_50 β L φ lam s + s - β * L * e ≠ 0 := by
  unfold equation_14_50
  have hκ0 : 0 < κ := by linarith
  have he : e = φ * (lam - 1) / κ := by rw [eq_div_iff hκ0.ne']; linarith
  rw [he]
  have : φ * (lam - 1) * β * L - s + s - β * L * (φ * (lam - 1) / κ) =
      φ * (lam - 1) * β * L * (1 - 1 / κ) := by field_simp; ring
  rw [this]
  have : 0 < 1 - 1 / κ := by rw [sub_pos, div_lt_one hκ0]; exact hκ
  positivity

/-- Acemoglu, (14.58), MS p. 529: **firm dynamics**. A firm is replaced at the rate
`s = ẑ*η(ẑ*) > 0`, so it survives `t ≥ 0` years with probability `e^{−st}` and the probability
`1 − e^{−st}` that it has died tends to `1`; its incremental innovations by `t` are
`N ~ Po(φz*t)`, independent of survival, so conditional on survival its expected size is
`x₀E[λᴺ] = x₀e^{(λ−1)φz*t}`, which exceeds `x₀` for `t > 0` (`λ > 1`, `φz* > 0`). -/
theorem equation_14_58 {s lam x0 : ℝ} {r : NNReal} (hs : 0 < s) (hlam : 1 < lam)
    (hx0 : 0 < x0) (hr : 0 < (r : ℝ)) :
    Tendsto (fun t => 1 - Real.exp (-(s * t))) atTop (𝓝 1) ∧
      ∫ n, x0 * lam ^ n ∂(poissonMeasure r) = x0 * Real.exp ((lam - 1) * r) ∧
      x0 < x0 * Real.exp ((lam - 1) * r) := by
  refine ⟨?_, aghionHowitt_expected_output x0 lam r, ?_⟩
  · have h : Tendsto (fun t => Real.exp (-(s * t))) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hs))
      simpa [Function.comp_def, neg_mul] using this
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · have hp : 0 < (lam - 1) * r := mul_pos (by linarith) hr
    have : 1 < Real.exp ((lam - 1) * r) := by
      have := Real.add_one_le_exp ((lam - 1) * r)
      linarith
    nlinarith

end IncumbentEntrantProposition

section IncumbentEntrantExercises

/-- Acemoglu, Exercise 14.22, MS p. 559: **incumbents do not use the radical technology**. With
`V(q) = vq`, `v > 0`, and entrants' free entry `η(ẑ)V(κq) = q`, an incumbent spending `e > 0`
on the radical technology moves to `κq` at the rate `eη(ẑ)/q`; its net gain
`(eη(ẑ)/q)(V(κq) − V(q)) − e = −eη(ẑ)v < 0` when `η(ẑ) > 0`. -/
theorem exercise_14_22 {v q κ e eta : ℝ} (hv : 0 < v) (hq : 0 < q) (he : 0 < e)
    (heta : 0 < eta) (hfree : eta * (v * (κ * q)) = q) :
    e * eta / q * (v * (κ * q) - v * q) - e = -(e * eta * v) ∧
      e * eta / q * (v * (κ * q) - v * q) - e < 0 := by
  have h : e * eta / q * (v * (κ * q) - v * q) - e = -(e * eta * v) := by
    calc e * eta / q * (v * (κ * q) - v * q) - e
        = e * (eta * (v * (κ * q))) / q - e * eta * v - e := by field_simp
      _ = e * q / q - e * eta * v - e := by rw [hfree]
      _ = -(e * eta * v) := by field_simp; ring
  exact ⟨h, by rw [h]; have := mul_pos (mul_pos he heta) hv; linarith⟩

/-- Acemoglu, Exercise 14.1(2), MS p. 557 (model of §14.1): with free entry `ηV(λq) = q` and
`V(q) = vq`, `v = 1/(λη)`. An incumbent whose research succeeds at the rate `φη/q` per unit
of spending gains `V(λq) − V(q)` per success; its net return per unit is
`(φη/q)(V(λq) − V(q)) − 1 = φ(λ−1)/λ − 1`, so zero incumbent research is optimal iff
`φ ≤ λ/(λ−1)`. -/
theorem exercise_14_1_2_incumbentEntrant {φ η lam v q : ℝ} (hη : 0 < η) (hlam : 1 < lam)
    (hq : 0 < q)
    (hfree : η * (v * (lam * q)) = q) :
    φ * η / q * (v * (lam * q) - v * q) - 1 = φ * (lam - 1) / lam - 1 ∧
      (φ * (lam - 1) / lam - 1 ≤ 0 ↔ φ ≤ lam / (lam - 1)) := by
  have hl0 : 0 < lam := by linarith
  have hl1 : 0 < lam - 1 := by linarith
  have hv : v = 1 / (lam * η) := by
    rw [eq_div_iff (by positivity)]
    field_simp at hfree
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [hv]; field_simp
  · rw [sub_nonpos, div_le_one hl0, le_div_iff₀ hl1]

/-- Acemoglu, Exercise 14.1(2), MS p. 557: **"for any value of `φ` the incumbent chooses zero
R&D" is false**. With `λ = 2` and `φ = 3`, the incumbent's net return per unit of research is
`φ(λ−1)/λ − 1 = 1/2 > 0`, so research is strictly profitable (cf. Exercise 14.8(5)). -/
theorem exercise_14_1_2_incumbentEntrant_printed_false :
    ¬ ∀ φ : ℝ, 0 < φ → φ * (2 - 1) / 2 - 1 ≤ (0 : ℝ) := by
  intro h
  have := h 3 (by norm_num)
  norm_num at this

end IncumbentEntrantExercises

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Aggregate quality with incumbents and entrants (Acemoglu, (14.52)–(14.55))

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 14, §14.3.2 (MS p. 528). Each
line's quality jumps by `λ` at the rate `φz` (incumbents) and by `κ` at the rate `ẑη(ẑ)`
(entrants). The text treats `Q(t) = ∫q(ν, t)dν` as nonstochastic, an exact law of large
numbers over a continuum of independent lines; Mathlib has no such LLN (a Fubini extension),
so `Q` is formalised as the expected quality of one line (programme decision 6).

* Two independent Poisson counts `N₁ ~ Po(a)`, `N₂ ~ Po(b)`:
  `E[q₀λ^{N₁}κ^{N₂}] = q₀e^{(λ−1)a + (κ−1)b}` (`incumbentEntrant_expected_quality`); the
  same from one Poisson count `N ~ Po(a + b)` thinned into the two jump types, a compound
  Poisson variable with mean jump `(aλ + bκ)/(a + b)` (`incumbentEntrant_compound`).
* A cross-section of lines whose counts have the joint law `Po(a) ⊗ Po(b)` has mean quality
  `q₀e^{(λ−1)a + (κ−1)b}` (`incumbentEntrant_crossSection_mean`); instance
  (`incumbentEntrant_crossSection_instance`).
* The exact continuum LLN as a hypothesis, `incumbentEntrant_continuumLLN`: the aggregate
  `Q(t)` equals the expected quality of a line with cumulative hazards `A(t)`, `B(t)`; proved
  instance `incumbentEntrant_continuumLLN_instance`; the general LLN is deferred.
* (14.52): the `Δt` expansion gives `Q̇ = ((λ−1)φz + (κ−1)ẑη(ẑ))Q` (`equation_14_52`).
* (14.54), corrected: under the LLN with `Ȧ = φz(t)`, `Ḃ = ẑ(t)η(ẑ(t))`,
  `Q̇/Q = (λ−1)φz(t) + (κ−1)ẑ(t)η(ẑ(t))` (`equation_14_54`); the printed (14.54) lacks `φ`
  (`equation_14_54_printed_false`). On the BGP the growth rate of `Q` is (14.55)
  (`equation_14_55_lln`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory ProbabilityTheory

section IncumbentEntrantAggregate

/-- Acemoglu, (14.52)–(14.54), MS p. 528: **expected quality of one line**. With independent
counts of incremental innovations `N₁ ~ Po(a)` and radical innovations `N₂ ~ Po(b)`, the
expected quality `E[q₀λ^{N₁}κ^{N₂}]` is `q₀e^{(λ−1)a + (κ−1)b}`. -/
theorem incumbentEntrant_expected_quality (a b : NNReal) (q0 lam κ : ℝ) :
    ∫ p : ℕ × ℕ, q0 * lam ^ p.1 * κ ^ p.2 ∂((poissonMeasure a).prod (poissonMeasure b)) =
      q0 * Real.exp ((lam - 1) * a + (κ - 1) * b) := by
  have e : (fun p : ℕ × ℕ => q0 * lam ^ p.1 * κ ^ p.2) =
      fun p : ℕ × ℕ => q0 * (lam ^ p.1 * κ ^ p.2) := by
    funext p; ring
  rw [e, integral_const_mul, integral_prod_mul (fun n : ℕ => lam ^ n) (fun n : ℕ => κ ^ n),
    aghionHowitt_poisson_pow, aghionHowitt_poisson_pow, ← Real.exp_add]

/-- Acemoglu, (14.52), MS p. 528: **thinning**. Innovations of either type arrive at the total
rate `a + b > 0`; each is incremental (`λ`) with probability `a/(a + b)` and radical (`κ`)
otherwise. The compound Poisson quality `E[mᴺ]`, `N ~ Po(a + b)`, `m = (aλ + bκ)/(a + b)`, is
the same `e^{(λ−1)a + (κ−1)b}`. -/
theorem incumbentEntrant_compound (a b : NNReal) (lam κ : ℝ) (hab : 0 < (a : ℝ) + b) :
    ∫ n, ((a * lam + b * κ) / (a + b)) ^ n ∂(poissonMeasure (a + b)) =
      Real.exp ((lam - 1) * a + (κ - 1) * b) := by
  rw [aghionHowitt_poisson_pow]
  congr 1
  push_cast
  field_simp
  ring

/-- Acemoglu, §14.3.2, MS p. 528: a cross-section of lines `ν ∈ I` (measure `μ`) whose
innovation counts `N(ν) = (N₁, N₂)` have the joint law `Po(a) ⊗ Po(b)`. -/
def incumbentEntrant_crossSection {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (N : I → ℕ × ℕ) (a b : NNReal) : Prop :=
  Measurable N ∧ μ.map N = (poissonMeasure a).prod (poissonMeasure b)

/-- Acemoglu, §14.3.2, MS p. 528: if the cross-sectional law of innovation counts is
`Po(a) ⊗ Po(b)`, the cross-sectional mean quality `∫q₀λ^{N₁(ν)}κ^{N₂(ν)}dμ(ν)` is
`q₀e^{(λ−1)a + (κ−1)b}`. -/
theorem incumbentEntrant_crossSection_mean {I : Type*} [MeasurableSpace I] {μ : Measure I}
    {N : I → ℕ × ℕ} {a b : NNReal} (h : incumbentEntrant_crossSection μ N a b) (q0 lam κ : ℝ) :
    ∫ ν, q0 * lam ^ (N ν).1 * κ ^ (N ν).2 ∂μ = q0 * Real.exp ((lam - 1) * a + (κ - 1) * b) := by
  have hm : AEStronglyMeasurable (fun p : ℕ × ℕ => q0 * lam ^ p.1 * κ ^ p.2) (μ.map N) :=
    (Measurable.of_discrete).aestronglyMeasurable
  rw [← integral_map h.1.aemeasurable hm, h.2, incumbentEntrant_expected_quality]

/-- Acemoglu, §14.3.2: **instance**. The lines indexed by `ℕ × ℕ` with the law
`Po(a) ⊗ Po(b)` and `N = id` form such a cross-section. -/
theorem incumbentEntrant_crossSection_instance (a b : NNReal) :
    incumbentEntrant_crossSection ((poissonMeasure a).prod (poissonMeasure b)) id a b :=
  ⟨measurable_id, Measure.map_id⟩

/-- Acemoglu, (14.52)–(14.54), MS p. 528: **the exact continuum law of large numbers** (stated as
a hypothesis, programme decision 6). The aggregate quality `Q(t) = ∫q(ν, t)dν` of a continuum
of independently innovating lines starting at `Q₀` equals the expected quality of one line whose
counts of incremental and radical innovations by `t` are `Po(A(t))` and `Po(B(t))`, where
`A(t) = ∫₀ᵗφz` and `B(t) = ∫₀ᵗẑη(ẑ)` are the cumulative hazards. -/
def incumbentEntrant_continuumLLN (Q : ℝ → ℝ) (Q0 lam κ : ℝ) (A B : ℝ → NNReal) : Prop :=
  ∀ t, 0 ≤ t →
    Q t = ∫ p : ℕ × ℕ, Q0 * lam ^ p.1 * κ ^ p.2
      ∂((poissonMeasure (A t)).prod (poissonMeasure (B t)))

/-- Acemoglu, (14.52)–(14.54): **instance of the LLN hypothesis**: the mean-field path
`Q(t) = Q₀e^{(λ−1)A(t) + (κ−1)B(t)}` satisfies it. -/
theorem incumbentEntrant_continuumLLN_instance (Q0 lam κ : ℝ) (A B : ℝ → NNReal) :
    incumbentEntrant_continuumLLN (fun t => Q0 * Real.exp ((lam - 1) * A t + (κ - 1) * B t))
      Q0 lam κ A B := fun _ _ => (incumbentEntrant_expected_quality _ _ _ _ _).symm

/-- Acemoglu, (14.52), MS p. 528: **the `Δt` expansion**. If
`Q(t + Δ) = λφzΔ·Q(t) + κsΔ·Q(t) + (1 − φzΔ − sΔ)Q(t) + o(Δ)` (incremental innovations at the
rate `φz`, radical ones at the rate `s = ẑη(ẑ)`), then `Q̇(t) = ((λ−1)φz + (κ−1)s)Q(t)`. -/
theorem equation_14_52 {Q : ℝ → ℝ} {lam κ φ z s t : ℝ}
    (h : (fun Δ => Q (t + Δ) - (lam * φ * z * Δ * Q t + κ * s * Δ * Q t +
      (1 - φ * z * Δ - s * Δ) * Q t)) =o[𝓝 0] fun Δ => Δ) :
    HasDerivAt Q (((lam - 1) * φ * z + (κ - 1) * s) * Q t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine h.congr_left fun Δ => ?_
  simp only [smul_eq_mul]
  ring

/-- Acemoglu, (14.54), MS p. 528 (**corrected**): under the LLN with differentiable cumulative
hazards `Ȧ(t) = φz(t)`, `Ḃ(t) = s(t) = ẑ(t)η(ẑ(t))`, at every `t > 0`
`Q̇(t) = ((λ−1)φz(t) + (κ−1)s(t))Q(t)`, so `Q̇/Q = (λ−1)φz(t) + (κ−1)ẑ(t)η(ẑ(t))` when
`Q₀ ≠ 0`. -/
theorem equation_14_54 {Q : ℝ → ℝ} {Q0 lam κ φ t : ℝ} {A B : ℝ → NNReal} {z s : ℝ → ℝ}
    (hlln : incumbentEntrant_continuumLLN Q Q0 lam κ A B) (ht : 0 < t)
    (hA : HasDerivAt (fun u => (A u : ℝ)) (φ * z t) t)
    (hB : HasDerivAt (fun u => (B u : ℝ)) (s t) t) (hQ0 : Q0 ≠ 0) :
    HasDerivAt Q (((lam - 1) * (φ * z t) + (κ - 1) * s t) * Q t) t ∧
      ((lam - 1) * (φ * z t) + (κ - 1) * s t) * Q t / Q t =
        (lam - 1) * φ * z t + (κ - 1) * s t := by
  have hQ : ∀ u, 0 ≤ u → Q u = Q0 * Real.exp ((lam - 1) * A u + (κ - 1) * B u) := fun u hu => by
    rw [hlln u hu, incumbentEntrant_expected_quality]
  have hd : HasDerivAt (fun u => Q0 * Real.exp ((lam - 1) * A u + (κ - 1) * B u))
      (((lam - 1) * (φ * z t) + (κ - 1) * s t) *
        (Q0 * Real.exp ((lam - 1) * A t + (κ - 1) * B t))) t := by
    have := (((hA.const_mul (lam - 1)).add (hB.const_mul (κ - 1))).exp).const_mul Q0
    convert this using 1
    simp only [Pi.add_apply]
    ring
  have hev : (fun u => Q0 * Real.exp ((lam - 1) * A u + (κ - 1) * B u)) =ᶠ[𝓝 t] Q := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact (hQ u hu.le).symm
  have hQt := hQ t ht.le
  refine ⟨?_, ?_⟩
  · rw [hQt]; exact hd.congr_of_eventuallyEq hev.symm
  · have : Q t ≠ 0 := by rw [hQt]; exact mul_ne_zero hQ0 (Real.exp_pos _).ne'
    field_simp

/-- Acemoglu, (14.54), MS p. 528: **the printed (14.54) lacks `φ`**. The printed growth rate
`(λ−1)z + (κ−1)s` differs from the correct `(λ−1)φz + (κ−1)s` (`equation_14_54`, and (14.55))
whenever `λ ≠ 1`, `z ≠ 0` and `φ ≠ 1`; e.g. `λ = 2`, `z = 1`, `φ = 1/2`. -/
theorem equation_14_54_printed_false {lam φ z s κ : ℝ} (hlam : lam ≠ 1) (hz : z ≠ 0)
    (hφ : φ ≠ 1) : (lam - 1) * z + (κ - 1) * s ≠ (lam - 1) * φ * z + (κ - 1) * s := by
  intro h
  have : (lam - 1) * z * (1 - φ) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hlam (by linarith)
    · exact hz h2
  · exact hφ (by linarith)

/-- Acemoglu, (14.55), MS p. 528: **the BGP growth rate of `Q`**. Under the LLN with constant
rates (`A(t) = φz*t`, `B(t) = st`, `s = ẑ*η(ẑ*)`), `Q(t) = Q₀e^{g*t}` with
`g* = (λ−1)φz* + (κ−1)ẑ*η(ẑ*)`. -/
theorem equation_14_55_lln {Q : ℝ → ℝ} {Q0 lam κ φ zs s : ℝ} {A B : ℝ → NNReal}
    (hlln : incumbentEntrant_continuumLLN Q Q0 lam κ A B) (hA : ∀ t, (A t : ℝ) = φ * zs * t)
    (hB : ∀ t, (B t : ℝ) = s * t) :
    ∀ t, 0 ≤ t → Q t = Q0 * Real.exp (((lam - 1) * φ * zs + (κ - 1) * s) * t) := by
  intro t ht
  rw [hlln t ht, incumbentEntrant_expected_quality, hA, hB]
  ring_nf

end IncumbentEntrantAggregate

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-! # Incumbents and entrants: numbers, policy and exercises (Acemoglu, §§14.3.3–14.3.4)

Acemoglu, *Introduction to Modern Economic Growth*, Chapter 14, §§14.3.3–14.3.4
(MS pp. 532–535), with Exercises 14.23–14.26.

* **§14.3.3, some numbers** (`g* = 0.02`, `ρ = 0.01`, `r* = 0.05`, `φ = 0.4`, `L = 1`,
  `β = 2/3`, `κ = 3`, `λ = 1.2`): exact values `θ = 2`, the drastic bound `√3 ∈ (1.7, κ)`,
  `ẑ*η(ẑ*) = 1/300`, `(κ−1)ẑ*η(ẑ*) = 1/150`, incumbents' contribution `1/75` (exactly two
  thirds of growth), `φz* = 1/15`, (14.56) holds, and with `η(z) = Bz^{−1/2}`: `ẑ* = 1/8`
  (`section_14_3_3_numbers`, `section_14_3_3_eta`). Corrections: the mean time between
  entries is `1/(ẑ*η(ẑ*)) = 300` years and `r*/(ẑ*η(ẑ*)) = 15` (printed: 7.5 years, `≈ 7.46`);
  incumbents innovate once every `15` years and `r*/(φz*) = 3/4` (printed: 1.2 per year,
  `≈ 1.2`); the share of incumbents is exactly, not "over", two thirds
  (`section_14_3_3_printed_false`).
* **§14.3.4**: taxes `τ_e`, `τ_i` on entrants' and incumbents' R&D: (14.62)–(14.66)
  (`equation_14_62`, `equation_14_63`, `equation_14_64`, `equation_14_65`, `equation_14_66`);
  **Proposition 14.7**: `g*` is strictly decreasing in `τ_i` and strictly increasing in `τ_e`
  (`proposition_14_7`).
* **Exercise 14.23** (planner): the planner's machine choice and net output
  `β(1−β)^{−1/β}qL` (`exercise_14_23_static`, from AKMM `eq_13_A_16`, `eq_13_A_17`); the planner's
  allocation reduces to an AK economy `Q̇ = R(ẑ)Q − (λ−1)φC` with
  `R(ẑ) = (λ−1)φ(β(1−β)^{−1/β}L − ẑ) + (κ−1)ẑη(ẑ)` (`exercise_14_23_reduction`); at the
  equilibrium `ẑ*` the planner's return exceeds `r*` because it avoids the markup
  (`exercise_14_23_2`); with `zη(z)` concave and `η` decreasing, the planner chooses less
  entry, `ẑ^S < ẑ*` (`exercise_14_23_3`); and in the interior regime the planner's growth is
  strictly higher (`exercise_14_23_4_interior`).
* **Exercise 14.24(1)**: with a concave incumbent technology `φ(z)`, the interior first-order
  condition is `φ'(z*)(λ−1)v = 1` (`exercise_14_24_1`); the printed `(λ−1)v = φ'(z*)` is false
  (`exercise_14_24_1_printed_false`).
* **Exercise 14.25(1)**: whatever the distribution of incumbent efforts across qualities, the
  quality-weighted average effort equals `z*` on the BGP (`exercise_14_25_1`).
* **Exercise 14.25(2)**: on the BGP incumbents are indifferent over effort
  (`exercise_14_25_2_indifference`); with the size-dependent efforts (14.71), choosing
  `z̄* = (z* − z̄⁺S)/(1 − S)` (`S` the quality share of lines with `q̃ ≤ ε`) makes the average
  effort `z*` and growth `g*`, so the BGP of Proposition 14.6 applies (`exercise_14_25_2`).
* **Exercise 14.26**: with `Y = (1−β)⁻¹∫qx^{1−β}Lᵝ` and unit cost `ψq`, the monopolist sells
  `x = L` (independent of `q`) at price `q` with profit `βqL` as in (14.40), so the BGP and the
  decomposition are unchanged but firm sizes (quantities) do not move (`exercise_14_26`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set MeasureTheory AKMM.Growth

section IncumbentEntrantNumbers

/-- Acemoglu, §14.3.3, MS pp. 532–533: **the benchmark numbers**, exactly. With `g* = 1/50`,
`ρ = 1/100`, `r* = 1/20`, `φ = 2/5`, `L = 1`, `β = 2/3`, `κ = 3`, `λ = 6/5`: the Euler equation
`r* = ρ + θg*` gives `θ = 2`; the drastic bound (14.37) is `(1/(1−β))^{(1−β)/β} = √3`, with
`1.7 < √3 < κ`; (14.50) gives `ẑ*η(ẑ*) = φ(λ−1)βL − r* = 1/300`, so `(κ−1)ẑ*η(ẑ*) = 1/150`;
(14.57) gives the incumbents' contribution `(λ−1)φz* = 1/75`, exactly two thirds of `g*`,
and `φz* = 1/15`; and (14.56) holds. -/
theorem section_14_3_3_numbers :
    ((1 : ℝ) / 20 - 1 / 100) / (1 / 50) = 2 ∧
      ((1 : ℝ) / (1 - 2 / 3)) ^ ((1 - 2 / 3) / (2 / 3) : ℝ) = Real.sqrt 3 ∧
      (17 : ℝ) / 10 < Real.sqrt 3 ∧ Real.sqrt 3 < 3 ∧
      equation_14_50 (2 / 3) 1 (2 / 5) (6 / 5) (1 / 300) = 1 / 20 ∧
      ((3 : ℝ) - 1) * (1 / 300) = 1 / 150 ∧
      (1 : ℝ) / 50 - (3 - 1) * (1 / 300) = 1 / 75 ∧
      ((1 : ℝ) / 75) / (1 / 50) = 2 / 3 ∧
      ((1 : ℝ) / 75) / (6 / 5 - 1) = 1 / 15 ∧
      equation_14_51 (2 / 3) 1 (2 / 5) (6 / 5) 2 (1 / 100) (1 / 300) = 1 / 50 ∧
      ((2 : ℝ) / 5 * (6 / 5 - 1) * (2 / 3) * 1 - (2 * (3 - 1) + 1) * (1 / 300) > 1 / 100 ∧
        (1 : ℝ) / 100 > (1 - 2) * (2 / 5 * (6 / 5 - 1) * (2 / 3) * 1 - 1 / 300)) := by
  have hs3 : (17 : ℝ) / 10 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3' : Real.sqrt 3 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by norm_num, ?_, hs3, hs3', by unfold equation_14_50; norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by unfold equation_14_51; norm_num, by norm_num,
    by norm_num⟩
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- Acemoglu, §14.3.3, MS p. 533: with `η(z) = Bz^{−1/2}` (`α = 1/2`) and
`B = (2/75)(1/8)^{1/2}`, the entrants' effort `ẑ* = 1/8` solves (14.49), `κη(ẑ*) = φ(λ−1)`
(i.e. `η(ẑ*) = 2/75`), and gives `ẑ*η(ẑ*) = 1/300`. -/
theorem section_14_3_3_eta :
    3 * ((2 / 75 * (1 / 8 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) =
        2 / 5 * (6 / 5 - 1) ∧
      (1 / 8 : ℝ) * ((2 / 75 * (1 / 8 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) =
        1 / 300 := by
  have h : (1 / 8 : ℝ) ^ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  constructor
  · rw [show 3 * ((2 / 75 * (1 / 8 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) =
      3 * (2 / 75) * ((1 / 8 : ℝ) ^ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) by ring, h]
    norm_num
  · rw [show (1 / 8 : ℝ) * ((2 / 75 * (1 / 8 : ℝ) ^ (1 / 2 : ℝ)) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) =
      1 / 8 * (2 / 75) * ((1 / 8 : ℝ) ^ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (-(1 / 2) : ℝ)) by ring, h]
    norm_num

/-- Acemoglu, §14.3.3, MS p. 533: **the printed arithmetic is wrong**. At the benchmark,
`ẑ*η(ẑ*) = 1/300` and `φz* = 1/15`: the mean time between entries on a line is
`1/(ẑ*η(ẑ*)) = 300` years, not about 7.5, and `r*/(ẑ*η(ẑ*)) = 15`, not `≈ 7.46`; an incumbent
innovates on average once every `1/(φz*) = 15` years (rate `1/15 < 1.2` per year) and
`r*/(φz*) = 3/4`, not `≈ 1.2`; and the incumbents' share is exactly `2/3`, not over two thirds. -/
theorem section_14_3_3_printed_false :
    (1 : ℝ) / (1 / 300) = 300 ∧ ¬ |(1 : ℝ) / (1 / 300) - 15 / 2| < 1 ∧
      (1 : ℝ) / 20 / (1 / 300) = 15 ∧ ¬ |(1 : ℝ) / 20 / (1 / 300) - 746 / 100| < 1 ∧
      (1 : ℝ) / (1 / 15) = 15 ∧ (1 : ℝ) / 15 < 12 / 10 ∧
      (1 : ℝ) / 20 / (1 / 15) = 3 / 4 ∧ ¬ |(1 : ℝ) / 20 / (1 / 15) - 12 / 10| < 1 / 4 ∧
      ¬ ((1 : ℝ) / 75) / (1 / 50) > 2 / 3 := by
  refine ⟨by norm_num, ?_, by norm_num, ?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  · rw [abs_lt]; norm_num
  · rw [abs_lt]; norm_num
  · rw [abs_lt]; norm_num

end IncumbentEntrantNumbers

section IncumbentEntrantPolicy

/-- Acemoglu, (14.62), MS p. 534: with a tax `τ_e > −1` on entrants' R&D and `V(q) = vq`, free
entry `η(ẑ)V(κq) = (1+τ_e)q` at `q > 0` gives `v = (1+τ_e)/(κη(ẑ))`. -/
theorem equation_14_62 {κ e v q τe : ℝ} (hq : 0 < q) (hκe : 0 < κ * e)
    (hfree : e * (v * (κ * q)) = (1 + τe) * q) : v = (1 + τe) / (κ * e) := by
  rw [eq_div_iff hκe.ne']
  have : q * (v * (κ * e) - (1 + τe)) = 0 := by linear_combination hfree
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- Acemoglu, (14.63), MS p. 534: with a tax `τ_i` on incumbents' R&D, the interior condition
`φ(V(λq) − V(q)) = (1+τ_i)q` at `q > 0` gives `v = (1+τ_i)/(φ(λ−1))`. -/
theorem equation_14_63 {φ lam v q τi : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hq : 0 < q)
    (h : φ * (v * (lam * q) - v * q) = (1 + τi) * q) : v = (1 + τi) / (φ * (lam - 1)) := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  rw [eq_div_iff hl.ne']
  have : q * (v * (φ * (lam - 1)) - (1 + τi)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- Acemoglu, (14.64), MS p. 534: combining (14.62) and (14.63),
`φ(λ−1)(1+τ_e)/(κη(ẑ*)(1+τ_i)) = 1`, i.e. `η(ẑ*) = φ(λ−1)(1+τ_e)/(κ(1+τ_i))`. -/
theorem equation_14_64 {φ lam κ e τe τi : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hκe : 0 < κ * e)
    (hτi : -1 < τi) (h : (1 + τe) / (κ * e) = (1 + τi) / (φ * (lam - 1))) :
    φ * (lam - 1) * (1 + τe) / (κ * e * (1 + τi)) = 1 ∧
      e = φ * (lam - 1) * (1 + τe) / (κ * (1 + τi)) := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  have hτ : 0 < 1 + τi := by linarith
  have hκ : κ ≠ 0 := by rintro rfl; simp at hκe
  rw [div_eq_div_iff hκe.ne' hl.ne'] at h
  constructor
  · rw [div_eq_one_iff_eq (by positivity)]; linarith
  · rw [eq_div_iff (mul_ne_zero hκ hτ.ne')]
    have : κ * e * (1 + τi) = φ * (lam - 1) * (1 + τe) := by linarith
    linarith

/-- Acemoglu, (14.65), MS p. 534: with taxes, the HJB equation
`rV = βqL − (1+τ_i)zq + φz(V(λq) − V(q)) − sV` and (14.63) give `v = βL/(r + s)`; with
`v = (1+τ_i)/(φ(λ−1))` the interest rate is `r* = φ(λ−1)βL/(1+τ_i) − s`. -/
theorem equation_14_65 {β L φ lam v q r z s τi : ℝ} (hφ : 0 < φ) (hlam : 1 < lam) (hq : 0 < q)
    (hτi : -1 < τi) (hrs : 0 < r + s) (h63 : φ * (v * (lam * q) - v * q) = (1 + τi) * q)
    (hjb : r * (v * q) =
      β * q * L - (1 + τi) * z * q + φ * z * (v * (lam * q) - v * q) - s * (v * q)) :
    v = β * L / (r + s) ∧ r = φ * (lam - 1) * β * L / (1 + τi) - s := by
  have hl : 0 < φ * (lam - 1) := mul_pos hφ (by linarith)
  have hτ : 0 < 1 + τi := by linarith
  have h2 : φ * z * (v * (lam * q) - v * q) = (1 + τi) * z * q := by
    rw [show φ * z * (v * (lam * q) - v * q) = z * (φ * (v * (lam * q) - v * q)) by ring, h63]
    ring
  rw [h2] at hjb
  have hv : v = β * L / (r + s) := by
    rw [eq_div_iff hrs.ne']
    have : q * (v * (r + s) - β * L) = 0 := by linear_combination hjb
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  refine ⟨hv, ?_⟩
  have hv2 := equation_14_63 hφ hlam hq h63
  rw [hv2, div_eq_div_iff hl.ne' hrs.ne'] at hv
  rw [eq_sub_iff_add_eq, eq_div_iff hτ.ne']
  linarith

/-- Acemoglu, (14.66), MS p. 534: the BGP growth rate with taxes,
`g* = (φ(λ−1)βL/(1+τ_i) − ẑ*η(ẑ*) − ρ)/θ`. -/
noncomputable def equation_14_66 (β L φ lam θ ρ τi s : ℝ) : ℝ :=
  (φ * (lam - 1) * β * L / (1 + τi) - s - ρ) / θ

/-- Acemoglu, Proposition 14.7, MS p. 534: **taxes and growth**. Let `η` be strictly decreasing
and `zη(z)` strictly increasing on `(0, ∞)`, `θ > 0`, `φ(λ−1)βL > 0`, `φ(λ−1)/κ > 0`. Write
`ẑ(τ_e, τ_i) > 0` for the solution of (14.64). (1) If `−1 < τ_i < τ_i'` (same `τ_e > −1`), then
`g*(τ_i') < g*(τ_i)`. (2) If `−1 < τ_e < τ_e'` (same `τ_i > −1`), then `g*(τ_e) < g*(τ_e')`. -/
theorem proposition_14_7 {β L φ lam κ θ ρ : ℝ} {η : ℝ → ℝ} (hθ : 0 < θ)
    (hanti : StrictAntiOn η (Ioi 0)) (hmono : StrictMonoOn (fun z => z * η z) (Ioi 0))
    (hA : 0 < φ * (lam - 1) * β * L) (hc : 0 < φ * (lam - 1) / κ) :
    (∀ {τe τi τi' z z' : ℝ}, -1 < τe → -1 < τi → τi < τi' → 0 < z → 0 < z' →
        η z = φ * (lam - 1) / κ * ((1 + τe) / (1 + τi)) →
        η z' = φ * (lam - 1) / κ * ((1 + τe) / (1 + τi')) →
        equation_14_66 β L φ lam θ ρ τi' (z' * η z') < equation_14_66 β L φ lam θ ρ τi (z * η z)) ∧
      (∀ {τe τe' τi z z' : ℝ}, -1 < τi → -1 < τe → τe < τe' → 0 < z → 0 < z' →
        η z = φ * (lam - 1) / κ * ((1 + τe) / (1 + τi)) →
        η z' = φ * (lam - 1) / κ * ((1 + τe') / (1 + τi)) →
        equation_14_66 β L φ lam θ ρ τi (z * η z) <
          equation_14_66 β L φ lam θ ρ τi (z' * η z')) := by
  -- a lower target value of `η` means a larger `ẑ`, hence a larger `ẑη(ẑ)`
  have key : ∀ {z z' : ℝ}, 0 < z → 0 < z' → η z' < η z → z * η z < z' * η z' := by
    intro z z' hz hz' hη
    have hzz : z < z' := by
      by_contra hle
      have hle := not_lt.mp hle
      have := hanti.antitoneOn hz' hz hle
      linarith
    exact hmono hz hz' hzz
  refine ⟨?_, ?_⟩
  · intro τe τi τi' z z' hτe hτi hτ hz hz' h1 h2
    have hτi' : -1 < τi' := by linarith
    have hη : η z' < η z := by
      rw [h1, h2]
      apply mul_lt_mul_of_pos_left _ hc
      exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
    have hs := key hz hz' hη
    have hfrac : φ * (lam - 1) * β * L / (1 + τi') < φ * (lam - 1) * β * L / (1 + τi) :=
      div_lt_div_of_pos_left hA (by linarith) (by linarith)
    unfold equation_14_66
    exact div_lt_div_of_pos_right (by linarith) hθ
  · intro τe τe' τi z z' hτi hτe hτ hz hz' h1 h2
    -- a larger `τ_e` raises the target value of `η`, which lowers `ẑ` and `ẑη(ẑ)`
    have hη : η z < η z' := by
      rw [h1, h2]
      apply mul_lt_mul_of_pos_left _ hc
      exact div_lt_div_of_pos_right (by linarith) (by linarith)
    have hs := key hz' hz hη
    unfold equation_14_66
    exact div_lt_div_of_pos_right (by linarith) hθ

end IncumbentEntrantPolicy

section IncumbentEntrantPolicyExercises

/-- Acemoglu, Exercise 14.23(2), MS p. 560: **the planner's static problem**. On a line of
quality `q > 0`, net output `(1−β)⁻¹qᵝLᵝx^{1−β} − (1−β)x` is maximised over `x ≥ 0` at
`x^S = (qᵝ/(1−β))^{1/β}L = (1−β)^{−1/β}qL > qL` (the planner avoids the monopoly markup), and
its maximum is `β(1−β)^{−1/β}qL`. From AKMM
`eq_13_A_16`, `eq_13_A_17` with `(A, φ, ψ) = (qᵝ, β, 1 − β)`. -/
theorem exercise_14_23_static {β q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q)
    (hL : 0 < L) (hx : 0 ≤ x) :
    q ^ β / (1 - β) * L ^ β * x ^ (1 - β) - (1 - β) * x ≤
        q ^ β / (1 - β) * L ^ β * ((q ^ β / (1 - β)) ^ (1 / β) * L) ^ (1 - β) -
          (1 - β) * ((q ^ β / (1 - β)) ^ (1 / β) * L) ∧
      q ^ β / (1 - β) * L ^ β * ((q ^ β / (1 - β)) ^ (1 / β) * L) ^ (1 - β) -
          (1 - β) * ((q ^ β / (1 - β)) ^ (1 / β) * L) =
        β * (1 - β) ^ (-(1 / β)) * q * L := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨(eq_13_A_16 (A := q ^ β) (by positivity) hβ0 hβ1 h1β hL hx).1, ?_⟩
  have h := eq_13_A_17 (A := q ^ β) (φ := β) (ψ := 1 - β) (Ly := L) (N := 1) (by positivity)
    hβ0 hβ1 h1β hL
  simp only [one_mul, mul_one] at h
  have hpow : (q ^ β / (1 - β)) ^ (1 / β) = q * (1 - β) ^ (-(1 / β)) := by
    rw [Real.div_rpow (by positivity) h1β.le, ← Real.rpow_mul hq.le,
      mul_one_div_cancel hβ0.ne', Real.rpow_one, Real.rpow_neg h1β.le, div_eq_mul_inv]
  rw [h, hpow]
  field_simp

/-- Acemoglu, Exercise 14.23(1), MS p. 560: **the planner's allocation is an AK economy**. With
net output `A_SQL` per unit of `Q`, consumption `C = (A_SL − z − ẑ)Q` and
`Q̇ = ((λ−1)φz + (κ−1)ẑη(ẑ))Q`, eliminating incumbents' effort `z` gives
`Q̇ = R(ẑ)Q − (λ−1)φC` with `R(ẑ) = (λ−1)φ(A_SL − ẑ) + (κ−1)ẑη(ẑ)`. -/
theorem exercise_14_23_reduction {AS L φ lam κ z zh e Q C Qdot : ℝ}
    (hC : C = (AS * L - z - zh) * Q) (hQ : Qdot = ((lam - 1) * φ * z + (κ - 1) * (zh * e)) * Q) :
    Qdot = ((lam - 1) * φ * (AS * L - zh) + (κ - 1) * (zh * e)) * Q - (lam - 1) * φ * C := by
  rw [hQ, hC]; ring

/-- Acemoglu, Exercise 14.23(2), MS p. 560: **the planner's return at the equilibrium entry
rate**. With `b = (λ−1)φ > 0`, `κη(ẑ*) = b` (14.49) and `A_S = β(1−β)^{−1/β} > β`, the AK return
`R(ẑ*) = b(A_SL − ẑ*) + (κ−1)ẑ*η(ẑ*)` equals `r* + bL(A_S − β)` and so exceeds the equilibrium
`r* = bβL − ẑ*η(ẑ*)` (14.50): the planner avoids the monopoly markup on machines. -/
theorem exercise_14_23_2 {β L φ lam κ zs e : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L)
    (hb : 0 < (lam - 1) * φ) (hκη : κ * e = (lam - 1) * φ) :
    (lam - 1) * φ * (β * (1 - β) ^ (-(1 / β)) * L - zs) + (κ - 1) * (zs * e) =
        equation_14_50 β L φ lam (zs * e) +
          (lam - 1) * φ * L * (β * (1 - β) ^ (-(1 / β)) - β) ∧
      equation_14_50 β L φ lam (zs * e) <
        (lam - 1) * φ * (β * (1 - β) ^ (-(1 / β)) * L - zs) + (κ - 1) * (zs * e) := by
  have h1β : 0 < 1 - β := by linarith
  have hA : 1 < (1 - β) ^ (-(1 / β)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1β (by linarith) (by
      have : 0 < 1 / β := by positivity
      linarith)
  have e1 : (lam - 1) * φ * (β * (1 - β) ^ (-(1 / β)) * L - zs) + (κ - 1) * (zs * e) =
      equation_14_50 β L φ lam (zs * e) +
        (lam - 1) * φ * L * (β * (1 - β) ^ (-(1 / β)) - β) := by
    unfold equation_14_50
    have : (lam - 1) * φ * zs = κ * e * zs := by rw [hκη]
    linear_combination (-1 : ℝ) * this
  refine ⟨e1, ?_⟩
  rw [e1]
  have : 0 < (lam - 1) * φ * L * (β * (1 - β) ^ (-(1 / β)) - β) := by
    have : 0 < β * (1 - β) ^ (-(1 / β)) - β := by nlinarith
    positivity
  linarith

/-- Acemoglu, Exercise 14.23(3), MS p. 560: **the planner chooses less entry**. Let `D(ẑ)` be
the derivative of `ẑη(ẑ)`, antitone on `(0, ∞)` (`ẑη(ẑ)` concave), with `D(ẑ*) < η(ẑ*)`
(`η' < 0`). If the planner's interior condition is `(κ−1)D(ẑ^S) = (λ−1)φ` and the equilibrium
satisfies `κη(ẑ*) = (λ−1)φ` with `η(ẑ*) > 0`, `κ > 1`, then `ẑ^S < ẑ*`. -/
theorem exercise_14_23_3 {φ lam κ zs zS : ℝ} {η D : ℝ → ℝ} (hκ : 1 < κ)
    (hD : AntitoneOn D (Ioi 0)) (hzs : 0 < zs) (hzS : 0 < zS) (hDs : D zs < η zs)
    (hηs : 0 < η zs) (hS : (κ - 1) * D zS = (lam - 1) * φ) (hE : κ * η zs = (lam - 1) * φ) :
    zS < zs := by
  by_contra hle
  have hle := not_lt.mp hle
  have h1 : D zS ≤ D zs := hD hzs hzS hle
  have h2 : (κ - 1) * D zS < (κ - 1) * η zs :=
    mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hDs) (by linarith)
  nlinarith

/-- Acemoglu, Exercise 14.23(4), MS p. 560: **interior planner growth is higher**. In the AK
reduction, the planner's growth is `g^S = (R* − ρ)/θ` with `R* = max R ≥ R(ẑ*)`, while
`g* = (r* − ρ)/θ`; since `R(ẑ*) > r*` (`exercise_14_23_2`), `g^S > g*` whenever the planner's
solution is interior. (So an example with `g^S < g*`, asked for in part (4), needs a corner
`z^S = 0`.) -/
theorem exercise_14_23_4_interior {θ ρ Rstar Rz rstar : ℝ} (hθ : 0 < θ) (hmax : Rz ≤ Rstar)
    (hR : rstar < Rz) : (rstar - ρ) / θ < (Rstar - ρ) / θ :=
  div_lt_div_of_pos_right (by linarith) hθ

/-- Acemoglu, Exercise 14.24(1), MS p. 560: **concave incumbent R&D**. If an incumbent spending
`zq` innovates at the rate `φ(z)` (`φ` differentiable), with `V(q) = vq`, its objective per unit
of quality is `−z + φ(z)(λ−1)v`; at an interior optimum `φ'(z*)(λ−1)v = 1`. -/
theorem exercise_14_24_1 {φf : ℝ → ℝ} {dφ lam v zs : ℝ} (hd : HasDerivAt φf dφ zs)
    (hmax : IsLocalMax (fun z => -z + φf z * ((lam - 1) * v)) zs) :
    dφ * ((lam - 1) * v) = 1 := by
  have h : HasDerivAt (fun z => -z + φf z * ((lam - 1) * v)) (-1 + dφ * ((lam - 1) * v)) zs :=
    (hasDerivAt_neg zs).add (hd.mul_const _)
  have := hmax.hasDerivAt_eq_zero h
  linarith

/-- Acemoglu, Exercise 14.24(1), MS p. 560: **the printed condition `(λ−1)v = φ'(z*)` is wrong**.
With `φ(z) = 2√z`, `λ = 2`, `v = 2`: the printed condition holds at `z = 1/4`
(`φ'(1/4) = 1/√(1/4) = 2 = (λ−1)v`), but the objective `−z + 4√z` is larger at `z = 4`
(where `φ'(4)(λ−1)v = 1`): `7/4 < 4`. -/
theorem exercise_14_24_1_printed_false :
    HasDerivAt (fun z => 2 * Real.sqrt z) 2 (1 / 4) ∧
      HasDerivAt (fun z => 2 * Real.sqrt z) (1 / 2) 4 ∧
      -(1 / 4 : ℝ) + 2 * Real.sqrt (1 / 4) * ((2 - 1) * 2) <
        -(4 : ℝ) + 2 * Real.sqrt 4 * ((2 - 1) * 2) := by
  have h14 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have := (Real.hasDerivAt_sqrt (by norm_num : (1 / 4 : ℝ) ≠ 0)).const_mul 2
    convert this using 1
    rw [h14]; norm_num
  · have := (Real.hasDerivAt_sqrt (by norm_num : (4 : ℝ) ≠ 0)).const_mul 2
    convert this using 1
    rw [h4]; norm_num
  · rw [h14, h4]; norm_num

/-- Acemoglu, Exercise 14.25(1), MS p. 560: **only average incumbent effort is pinned down**.
Whatever the incumbent efforts `z(ν)` across lines, (14.52)–(14.54) involve them only through
the quality-weighted average `z̄ = ∫z(ν)q(ν)dν/Q` (14.53); on the BGP the growth rate is `g*`
and entry is `ẑ*`, so `g* = (λ−1)φz̄ + (κ−1)ẑ*η(ẑ*)` forces `z̄ = z*` of (14.57). -/
theorem exercise_14_25_1 {φ lam κ zbar s g : ℝ} (hφ : 0 < φ) (hlam : 1 < lam)
    (hg : g = (lam - 1) * φ * zbar + (κ - 1) * s) :
    zbar = (g - (κ - 1) * s) / ((lam - 1) * φ) :=
  (equation_14_55_57 hφ hlam hg).2

/-- Acemoglu, Exercise 14.25(2), MS p. 561: **incumbents are indifferent on the BGP**. With
`V(q) = vq` and `φ(λ−1)v = 1` (14.47), an incumbent's R&D objective `−zq + φz(V(λq) − V(q))`
is `0` for every effort `z`, so any effort profile across qualities, in particular the
size-dependent one (14.71), is individually optimal. -/
theorem exercise_14_25_2_indifference {φ lam v q : ℝ} (h47 : φ * (lam - 1) * v = 1) (z : ℝ) :
    -(z * q) + φ * z * (v * (lam * q) - v * q) = 0 := by
  linear_combination z * q * h47

/-- Acemoglu, Exercise 14.25(2) with (14.71), MS pp. 538, 561: **the BGP with size-dependent
incumbent effort**. Lines `ν` (finite measure `μ`) have relative quality `q̃(ν) = q(ν)/Q`,
`∫q̃ dμ = 1`; incumbents choose `z̄*` if `q̃ > ε` and `z̄⁺` if `q̃ ≤ ε` (14.71). The
quality-weighted average effort (14.53) is `z̄* + (z̄⁺ − z̄*)S`, where `S = ∫_{q̃ ≤ ε} q̃ dμ` is the
quality share of small lines. Hence, with `S < 1` and `z̄* = (z* − z̄⁺S)/(1 − S)`, the average is
`z*` of (14.57), and the growth rate `(λ−1)φ·z̄ + (κ−1)ẑ*η(ẑ*)` is `g*`: the BGP of
Proposition 14.6 applies (by `exercise_14_25_2_indifference` the efforts are optimal; entry,
`V`, `r*` and `g*` are unchanged). Moreover `z̄* > 0` iff `z̄⁺S < z*`, and `z̄⁺ > z̄*` iff
`z̄⁺ > z*`. -/
theorem exercise_14_25_2 {I : Type*} [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ]
    {qt : I → ℝ} {ε zstar zplus zs φ lam κ s g : ℝ} (hqm : Measurable qt)
    (hqi : Integrable qt μ) (hQ : ∫ ν, qt ν ∂μ = 1)
    (hS1 : ∫ ν, Set.indicator {ν | qt ν ≤ ε} qt ν ∂μ < 1)
    (hzstar : zstar = (zs - zplus * ∫ ν, Set.indicator {ν | qt ν ≤ ε} qt ν ∂μ) /
      (1 - ∫ ν, Set.indicator {ν | qt ν ≤ ε} qt ν ∂μ))
    (hg : g = (lam - 1) * φ * zs + (κ - 1) * s) :
    ∫ ν, (if qt ν ≤ ε then zplus else zstar) * qt ν ∂μ = zs ∧
      g = (lam - 1) * φ * (∫ ν, (if qt ν ≤ ε then zplus else zstar) * qt ν ∂μ) +
        (κ - 1) * s ∧
      (0 < zstar ↔ zplus * ∫ ν, Set.indicator {ν | qt ν ≤ ε} qt ν ∂μ < zs) ∧
      (zstar < zplus ↔ zs < zplus) := by
  set S := ∫ ν, Set.indicator {ν | qt ν ≤ ε} qt ν ∂μ with hSdef
  have h1S : 0 < 1 - S := by linarith
  have hmeas : MeasurableSet {ν | qt ν ≤ ε} := measurableSet_le hqm measurable_const
  have hsplit : (fun ν => (if qt ν ≤ ε then zplus else zstar) * qt ν) =
      fun ν => zstar * qt ν + (zplus - zstar) * Set.indicator {ν | qt ν ≤ ε} qt ν := by
    funext ν
    by_cases h : qt ν ≤ ε
    · simp [Set.indicator, h]; ring
    · simp [Set.indicator, h]
  have hint : ∫ ν, (if qt ν ≤ ε then zplus else zstar) * qt ν ∂μ = zstar + (zplus - zstar) * S := by
    rw [hsplit, integral_add (hqi.const_mul _) ((hqi.indicator hmeas).const_mul _),
      integral_const_mul, integral_const_mul, hQ, mul_one]
  have havg : zstar + (zplus - zstar) * S = zs := by
    rw [hzstar]; field_simp; ring
  refine ⟨hint.trans havg, by rw [hint, havg]; exact hg, ?_, ?_⟩
  · rw [hzstar, div_pos_iff_of_pos_right h1S, sub_pos]
  · constructor
    · intro h; nlinarith
    · intro h
      by_contra hle
      have hle := not_lt.mp hle
      nlinarith

/-- Acemoglu, Exercise 14.26, MS p. 561: **a linear-in-quality technology**. With
`Y = (1−β)⁻¹(∫qx^{1−β})Lᵝ` and a machine of quality `q` costing `ψq = (1−β)q`, the monopolist's
profit `qLᵝx^{1−β} − (1−β)qx` is maximised at `x = L`, independent of `q`; the price is `q` and the
profit `βqL`, as in (14.40). So `V`, the BGP and the decomposition are those of §14.3, but the
quantity sold, the measure of firm size, does not change with innovations. From AKMM
`eq_13_65` with `(A, φ, ψ) = (1, β, 1 − β)`. -/
theorem exercise_14_26 {β q L x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hq : 0 < q) (hL : 0 < L)
    (hx : 0 ≤ x) :
    1 * q * L ^ β * x ^ (1 - β) - (1 - β) * q * x ≤
        1 * q * L ^ β * L ^ (1 - β) - (1 - β) * q * L ∧
      1 * q * L ^ β * L ^ (-β) = (1 - β) * q / (1 - β) ∧
      (1 - β) * q / (1 - β) * L - (1 - β) * q * L = β * q * L := by
  have h1β : 0 < 1 - β := by linarith
  have hX : romerXMon 1 β (1 - β) L = L := by
    unfold romerXMon romerX
    rw [one_mul, div_self h1β.ne', Real.one_rpow, one_mul]
  have h := eq_13_65 (A := 1) (φ := β) (ψ := 1 - β) (q := q) (L := L) one_pos hβ0 hβ1 h1β hq hL hx
  rw [hX] at h
  refine ⟨h.1, h.2.1, ?_⟩
  field_simp
  ring

end IncumbentEntrantPolicyExercises

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Equilibrium firm-size distribution (Acemoglu, §14.3.5)

Acemoglu, *Introduction to Modern Economic Growth*, §14.3.5, MS pp. 535–539.

The normalised size `x̃` of the leading firm of an industry drifts down at the rate `g` of average
size and jumps by the factor `lam` (incumbent innovation, Poisson rate `a = φz*`) or `kap` (entry,
rate `b = ẑ*η(ẑ*)`), with `g = a(lam − 1) + b(kap − 1)` (14.55). Writing `G(y) = Pr[x̃ > y]` and
`f = −G'`, stationarity of the law of motion (14.67)–(14.68) is the flux balance

  `g·y·f(y) = a·(G(y/lam) − G(y)) + b·(G(y/kap) − G(y))`   for all `y > 0`

(downward drift flux across `y` = upward jump flux across `y`), the continuous-time form of (14.68).
This module works with this balance equation (programme decision 6 (i)).

* (14.67): `firmSize_nextSize`, `firmSize_lawOfMotion_probs`.
* (14.70): `equation_14_70` (the `Δt`-derivative of (14.69) at `0` is the exponent function
  `firmSize_chiFn`), `firmSize_chiFn_zero`, `firmSize_chiFn_one`, `firmSize_chiFn_deriv_zero_neg`
  (the slope at `0` is negative), `firmSize_chiFn_roots` (the only roots are `0` and `1`).
* Proposition 14.8: `proposition_14_8_power` (a power law `Γy^{-χ}` balances iff `χ ∈ {0,1}`;
  a power-law ccdf has `χ = 1`), `proposition_14_8` (as printed: true, but vacuously, by
  Corollary 14.1), `proposition_14_8_uniqueness_printed_false` (the balance equation has
  solutions that are not power laws, e.g. `1 + 1/y`).
* Corollary 14.1: `corollary_14_1` — no `C¹` ccdf on `(0, ∞)` satisfies the balance equation.
  Proof: integrate the balance divided by `y` over `[δ, M]`; the jump terms contribute at most
  `a log lam + b log kap` and the drift term `g(G(δ) − G(M)) → g`, but
  `a log lam + b log kap < g` (`log x < x − 1`).
* Proposition 14.9 (barrier at `ε`, firms at `ε` jump to `lam ε`): `firmSize_IsBarrierStationary`,
  `proposition_14_9_printed_false` (the exact Pareto ccdf `min 1 (ε/y)` is NOT stationary),
  `firmSize_pareto_tail_balance` (it balances for `y ≥ kap ε`), `firmSize_pareto_gap_imbalance`
  (it fails on `(lam ε, kap ε)`), `proposition_14_9` (corrected: a stationary solution whose tail
  is a power law has Pareto exponent exactly `1`), `firmSize_BarrierStationaryExists` (existence,
  deferred, with an instance `firmSize_barrierStationary_instance`).
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set

section FirmSize

/-! ### The law of motion (14.67) -/

/-- Acemoglu (14.67), MS p. 535: normalised size after an interval `Δt`, in the three cases
(incumbent innovation `lam`, entry `kap`, no innovation `1`), divided by the growth `1 + gΔt` of
average size. -/
noncomputable def firmSize_nextSize (g Δt jump x : ℝ) : ℝ := jump / (1 + g * Δt) * x

/-- Acemoglu (14.67), MS p. 535: the three probabilities (up to `o(Δt)`) sum to one. -/
theorem firmSize_lawOfMotion_probs (a b Δt : ℝ) :
    a * Δt + b * Δt + (1 - a * Δt - b * Δt) = 1 := by ring

/-! ### The exponent equation (14.70) -/

/-- The left side of Acemoglu (14.70), MS p. 537, with `a = φz*`, `b = ẑ*η(ẑ*)`:
`F(χ) = a(lam^χ − 1) + b(kap^χ − 1) − χg`. -/
noncomputable def firmSize_chiFn (a b lam kap g χ : ℝ) : ℝ :=
  a * (lam ^ χ - 1) + b * (kap ^ χ - 1) - χ * g

/-- Acemoglu, MS p. 537: `χ = 0` solves (14.70). -/
theorem firmSize_chiFn_zero (a b lam kap g : ℝ) : firmSize_chiFn a b lam kap g 0 = 0 := by
  simp [firmSize_chiFn]

/-- Acemoglu, MS p. 537: `χ = 1` solves (14.70) because `g = a(lam − 1) + b(kap − 1)`. -/
theorem firmSize_chiFn_one (a b lam kap : ℝ) :
    firmSize_chiFn a b lam kap (a * (lam - 1) + b * (kap - 1)) 1 = 0 := by
  simp [firmSize_chiFn]

/-- Strict midpoint-type convexity of `χ ↦ exp(χL)` for `L ≠ 0`. -/
theorem firmSize_exp_strict {L x y t : ℝ} (hL : L ≠ 0) (hxy : x ≠ y) (ht0 : 0 < t)
    (ht1 : t < 1) :
    exp ((t * x + (1 - t) * y) * L) < t * exp (x * L) + (1 - t) * exp (y * L) := by
  have hne : x * L ≠ y * L := fun h => hxy (mul_right_cancel₀ hL h)
  have := strictConvexOn_exp.2 (mem_univ (x * L)) (mem_univ (y * L)) hne ht0 (by linarith)
    (by ring : t + (1 - t) = 1)
  simp only [smul_eq_mul] at this
  convert this using 2; ring

/-- Weak version for any `L`. -/
theorem firmSize_exp_weak (L x y t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    exp ((t * x + (1 - t) * y) * L) ≤ t * exp (x * L) + (1 - t) * exp (y * L) := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  rcases eq_or_ne x y with rfl | hxy
  · have : (t * x + (1 - t) * x) = x := by ring
    rw [this]; linarith
  exact (firmSize_exp_strict hL hxy ht0 ht1).le

/-- The exponent function `F` of (14.70) is strictly convex when one jump type is active. -/
theorem firmSize_chiFn_strict {a b lam kap g x y t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlam : 1 < lam) (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) (hxy : x ≠ y) (ht0 : 0 < t)
    (ht1 : t < 1) :
    firmSize_chiFn a b lam kap g (t * x + (1 - t) * y) <
      t * firmSize_chiFn a b lam kap g x + (1 - t) * firmSize_chiFn a b lam kap g y := by
  unfold firmSize_chiFn
  rw [rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith),
    rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith),
    rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith)]
  have hLl : log lam ≠ 0 := (log_pos hlam).ne'
  have hLk : log kap ≠ 0 := (log_pos hkap).ne'
  have e1 : ∀ z, log lam * z = z * log lam := fun z => mul_comm _ _
  have e2 : ∀ z, log kap * z = z * log kap := fun z => mul_comm _ _
  rw [e1, e1, e1, e2, e2, e2]
  have sl := firmSize_exp_strict hLl hxy ht0 ht1
  have sk := firmSize_exp_strict hLk hxy ht0 ht1
  have wl := firmSize_exp_weak (log lam) x y t ht0 ht1
  have wk := firmSize_exp_weak (log kap) x y t ht0 ht1
  rcases hab with ha' | hb'
  · nlinarith [mul_lt_mul_of_pos_left sl ha', mul_le_mul_of_nonneg_left wk hb]
  · nlinarith [mul_le_mul_of_nonneg_left wl ha, mul_lt_mul_of_pos_left sk hb']

/-- Acemoglu, MS p. 537: (14.70) has exactly the two roots `χ = 0` and `χ = 1` (strict convexity of
`F` with `F(0) = F(1) = 0`). -/
theorem firmSize_chiFn_roots {a b lam kap χ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 1 < lam)
    (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) :
    firmSize_chiFn a b lam kap (a * (lam - 1) + b * (kap - 1)) χ = 0 ↔ χ = 0 ∨ χ = 1 := by
  set g := a * (lam - 1) + b * (kap - 1)
  have h0 := firmSize_chiFn_zero a b lam kap g
  have h1 : firmSize_chiFn a b lam kap g 1 = 0 := firmSize_chiFn_one a b lam kap
  constructor
  · intro hχ
    by_contra hne
    push Not at hne
    rcases lt_or_gt_of_ne hne.1 with hneg | hpos
    · -- `0` lies between `χ` and `1`
      have ht0 : 0 < 1 / (1 - χ) := by apply div_pos one_pos; linarith
      have ht1 : 1 / (1 - χ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have := firmSize_chiFn_strict (g := g) ha hb hlam hkap hab (show χ ≠ 1 by linarith)
        ht0 ht1
      have hne1 : (1 : ℝ) - χ ≠ 0 := ne_of_gt (by linarith)
      have hmid : 1 / (1 - χ) * χ + (1 - 1 / (1 - χ)) * 1 = 0 := by
        field_simp; ring
      rw [hmid, hχ, h1, h0] at this; linarith
    · rcases lt_or_gt_of_ne hne.2 with hlt | hgt
      · have := firmSize_chiFn_strict (g := g) ha hb hlam hkap hab
          (show (0 : ℝ) ≠ 1 by norm_num) (t := 1 - χ) (by linarith) (by linarith)
        have hmid : (1 - χ) * 0 + (1 - (1 - χ)) * 1 = χ := by ring
        rw [hmid, hχ, h1, h0] at this; linarith
      · have ht0 : 0 < 1 / χ := by positivity
        have ht1 : 1 / χ < 1 := by rw [div_lt_one (by linarith)]; linarith
        have := firmSize_chiFn_strict (g := g) ha hb hlam hkap hab
          (show χ ≠ 0 by linarith) ht0 ht1
        have hmid : 1 / χ * χ + (1 - 1 / χ) * 0 = 1 := by field_simp; ring
        rw [hmid, hχ, h1, h0] at this; linarith
  · rintro (rfl | rfl)
    · exact h0
    · exact h1

/-- Acemoglu, MS p. 537: the derivative of `F` at `0` is `a log lam + b log kap − g`. -/
theorem firmSize_chiFn_hasDerivAt_zero (a b lam kap g : ℝ) (hlam : 0 < lam) (hkap : 0 < kap) :
    HasDerivAt (firmSize_chiFn a b lam kap g) (a * log lam + b * log kap - g) 0 := by
  have hl : HasDerivAt (fun χ : ℝ => lam ^ χ) (lam ^ (0 : ℝ) * log lam) 0 :=
    (hasStrictDerivAt_const_rpow hlam (0 : ℝ)).hasDerivAt.congr_deriv (by ring)
  have hk : HasDerivAt (fun χ : ℝ => kap ^ χ) (kap ^ (0 : ℝ) * log kap) 0 :=
    (hasStrictDerivAt_const_rpow hkap (0 : ℝ)).hasDerivAt.congr_deriv (by ring)
  have := (((hl.sub_const 1).const_mul a).add ((hk.sub_const 1).const_mul b)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const g)
  convert this using 1
  · funext y; simp [firmSize_chiFn]
  · simp

/-- Acemoglu, MS p. 537 ("`g′(0) < 0`"): the slope of `F` at `0` is negative, because
`log x < x − 1` for `x > 0`, `x ≠ 1`. -/
theorem firmSize_chiFn_deriv_zero_neg {a b lam kap : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlam : 1 < lam) (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) :
    a * log lam + b * log kap - (a * (lam - 1) + b * (kap - 1)) < 0 := by
  have hl := log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < lam) hlam.ne'
  have hk := log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < kap) hkap.ne'
  rcases hab with ha' | hb'
  · nlinarith [mul_lt_mul_of_pos_left hl ha', mul_le_mul_of_nonneg_left hk.le hb]
  · nlinarith [mul_le_mul_of_nonneg_left hl.le ha, mul_lt_mul_of_pos_left hk hb']

/-- Acemoglu (14.69)–(14.70), MS p. 537: with the conjecture `G = Γy^{-χ}`, the bracket of (14.69)
(as a function of `Δt`, without the `o(Δt)` term) equals `1` at `Δt = 0` and its derivative at
`Δt = 0` is `F(χ)`; so "subtract 1, divide by `Δt`, let `Δt → 0`" yields (14.70). -/
theorem equation_14_70 (a b lam kap g χ : ℝ) (hlam : 0 < lam) (hkap : 0 < kap) :
    HasDerivAt (fun Δt : ℝ => a * Δt * ((1 + g * Δt) / lam) ^ (-χ) +
        b * Δt * ((1 + g * Δt) / kap) ^ (-χ) + (1 - a * Δt - b * Δt) * (1 + g * Δt) ^ (-χ))
      (a * (lam ^ χ - 1) + b * (kap ^ χ - 1) - χ * g) 0 := by
  have hb0 : HasDerivAt (fun Δt : ℝ => 1 + g * Δt) g 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul g).const_add 1
  have hp : HasDerivAt (fun Δt : ℝ => (1 + g * Δt) ^ (-χ)) (g * (-χ) * (1 + g * 0) ^ (-χ - 1)) 0 :=
    hb0.rpow_const (by left; simp)
  have hl : HasDerivAt (fun Δt : ℝ => ((1 + g * Δt) / lam) ^ (-χ))
      (g / lam * (-χ) * ((1 + g * 0) / lam) ^ (-χ - 1)) 0 :=
    (hb0.div_const lam).rpow_const (by left; simp [hlam.ne'])
  have hk : HasDerivAt (fun Δt : ℝ => ((1 + g * Δt) / kap) ^ (-χ))
      (g / kap * (-χ) * ((1 + g * 0) / kap) ^ (-χ - 1)) 0 :=
    (hb0.div_const kap).rpow_const (by left; simp [hkap.ne'])
  have hal : HasDerivAt (fun Δt : ℝ => a * Δt) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
  have hbl : HasDerivAt (fun Δt : ℝ => b * Δt) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
  have hc : HasDerivAt (fun Δt : ℝ => 1 - a * Δt - b * Δt) (-a - b) 0 :=
    ((hal.const_sub 1).sub hbl).congr_deriv (by ring)
  have := ((hal.mul hl).add (hbl.mul hk)).add (hc.mul hp)
  convert this using 1
  have e1 : (1 / lam) ^ (-χ) = lam ^ χ := by
    rw [one_div, inv_rpow hlam.le, rpow_neg hlam.le, inv_inv]
  have e2 : (1 / kap) ^ (-χ) = kap ^ χ := by
    rw [one_div, inv_rpow hkap.le, rpow_neg hkap.le, inv_inv]
  simp only [mul_zero, add_zero, one_rpow, e1, e2]
  ring

/-! ### Stationary balance equation and Proposition 14.8 -/

/-- Acemoglu (14.68) in continuous time, MS p. 536: `G` (the complementary cdf of normalised size,
with density `f = −G'`) is a stationary distribution of the law of motion (14.67): `G` is `C¹` on
`(0, ∞)`, takes values in `[0,1]`, `G(0+) = 1`, `G(∞) = 0`, and drift flux equals jump flux at
every `y > 0`. -/
def firmSize_IsStationary (a b lam kap g : ℝ) (G f : ℝ → ℝ) : Prop :=
  (∀ y, 0 < y → HasDerivAt G (-f y) y) ∧ ContinuousOn f (Ioi 0) ∧
  (∀ y, 0 < y → 0 ≤ G y ∧ G y ≤ 1) ∧ Tendsto G (𝓝[>] 0) (𝓝 1) ∧ Tendsto G atTop (𝓝 0) ∧
  ∀ y, 0 < y → g * y * f y = a * (G (y / lam) - G y) + b * (G (y / kap) - G y)

/-- The balance residual of a power law: if `G(u) = Γu^{-χ}` near `y` (and at `y/lam`, `y/kap`),
then the balance at `y` reduces to `Γy^{-χ}F(χ) = 0`. -/
theorem firmSize_power_residual (a b lam kap g Γ χ y : ℝ) (hlam : 0 < lam) (hkap : 0 < kap)
    (hy : 0 < y) :
    a * (Γ * (y / lam) ^ (-χ) - Γ * y ^ (-χ)) + b * (Γ * (y / kap) ^ (-χ) - Γ * y ^ (-χ)) -
        g * y * (χ * Γ * y ^ (-χ - 1)) =
      Γ * y ^ (-χ) * firmSize_chiFn a b lam kap g χ := by
  have e1 : (y / lam) ^ (-χ) = lam ^ χ * y ^ (-χ) := by
    rw [div_rpow hy.le hlam.le, rpow_neg hlam.le]; field_simp
  have e2 : (y / kap) ^ (-χ) = kap ^ χ * y ^ (-χ) := by
    rw [div_rpow hy.le hkap.le, rpow_neg hkap.le]; field_simp
  have e3 : y * y ^ (-χ - 1) = y ^ (-χ) := by
    rw [rpow_sub_one hy.ne']; field_simp
  rw [e1, e2, firmSize_chiFn]
  have : g * y * (χ * Γ * y ^ (-χ - 1)) = g * χ * Γ * (y * y ^ (-χ - 1)) := by ring
  rw [this, e3]; ring

/-- The density of a power-law ccdf: `−(d/dy)(Γy^{-χ}) = χΓy^{-χ-1}`. -/
theorem firmSize_power_hasDerivAt (Γ χ y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ => Γ * u ^ (-χ)) (-(χ * Γ * y ^ (-χ - 1))) y := by
  have := (hasDerivAt_rpow_const (p := -χ) (Or.inl hy.ne')).const_mul Γ
  convert this using 1; ring

/-- Acemoglu, Proposition 14.8, MS p. 536, the power-law analysis: `G(y) = Γy^{-χ}` (`Γ ≠ 0`)
satisfies the stationary balance at some `y > 0` iff `χ ∈ {0, 1}`; and if moreover `G` is a ccdf
(`Γ > 0`, `G(∞) = 0`) then `χ = 1`: Pareto with exponent one. -/
theorem proposition_14_8_power {a b lam kap Γ χ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 1 < lam)
    (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) (hΓ : Γ ≠ 0) :
    ((∃ y, 0 < y ∧ (a * (lam - 1) + b * (kap - 1)) * y * (χ * Γ * y ^ (-χ - 1)) =
        a * (Γ * (y / lam) ^ (-χ) - Γ * y ^ (-χ)) + b * (Γ * (y / kap) ^ (-χ) - Γ * y ^ (-χ)))
      ↔ χ = 0 ∨ χ = 1) ∧
    (0 < Γ → Tendsto (fun y : ℝ => Γ * y ^ (-χ)) atTop (𝓝 0) → (χ = 0 ∨ χ = 1) → χ = 1) := by
  refine ⟨⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨1, one_pos, ?_⟩⟩, fun hΓp hlim h => ?_⟩
  · rw [← firmSize_chiFn_roots ha hb hlam hkap hab]
    have := firmSize_power_residual a b lam kap (a * (lam - 1) + b * (kap - 1)) Γ χ y
      (by linarith) (by linarith) hy
    have hpos : Γ * y ^ (-χ) ≠ 0 := mul_ne_zero hΓ (rpow_pos_of_pos hy _).ne'
    have h0 : Γ * y ^ (-χ) * firmSize_chiFn a b lam kap (a * (lam - 1) + b * (kap - 1)) χ = 0 := by
      rw [← this]; linarith
    exact (mul_eq_zero.1 h0).resolve_left hpos
  · have hF := (firmSize_chiFn_roots (χ := χ) ha hb hlam hkap hab).2 h
    have := firmSize_power_residual a b lam kap (a * (lam - 1) + b * (kap - 1)) Γ χ 1
      (by linarith) (by linarith) one_pos
    rw [hF, mul_zero] at this; linarith
  · rcases h with rfl | h
    · exfalso
      simp only [neg_zero, rpow_zero, mul_one] at hlim
      exact hΓp.ne' (tendsto_nhds_unique tendsto_const_nhds hlim)
    · exact h

/-- Acemoglu, MS p. 537: the balance equation has solutions that are not power laws: for every
`c`, `G(y) = c + 1/y` (density `1/y²`) balances at every `y > 0`. -/
theorem firmSize_affine_pareto_balance (a b lam kap c y : ℝ) (hy : 0 < y) :
    (a * (lam - 1) + b * (kap - 1)) * y * (1 / y ^ 2) =
      a * ((c + 1 / (y / lam)) - (c + 1 / y)) + b * ((c + 1 / (y / kap)) - (c + 1 / y)) := by
  field_simp; ring

/-- Acemoglu, Proposition 14.8, proof, MS p. 537: "no other function than `Γy^{-χ}` can satisfy
this functional equation" is false: `G(y) = 1 + 1/y` satisfies the stationary balance at every
`y > 0` (with `f = −G' = 1/y²`) and is not of the form `Γy^{-χ}`. -/
theorem proposition_14_8_uniqueness_printed_false (a b lam kap : ℝ) :
    ¬ (∀ G f : ℝ → ℝ, (∀ y, 0 < y → HasDerivAt G (-f y) y) →
        (∀ y, 0 < y → (a * (lam - 1) + b * (kap - 1)) * y * f y =
          a * (G (y / lam) - G y) + b * (G (y / kap) - G y)) →
        ∃ Γ χ : ℝ, ∀ y, 0 < y → G y = Γ * y ^ (-χ)) := by
  intro h
  obtain ⟨Γ, χ, hG⟩ := h (fun y => 1 + 1 / y) (fun y => 1 / y ^ 2)
    (fun y hy => by
      have := ((hasDerivAt_inv hy.ne').const_add 1)
      simp only [one_div]
      convert this using 1)
    (fun y hy => firmSize_affine_pareto_balance a b lam kap 1 y hy)
  have h1 := hG 1 one_pos
  have h2 := hG 2 two_pos
  have h3 := hG (1 / 2) (by norm_num)
  have hm : (2 : ℝ) ^ (-χ) * (1 / 2) ^ (-χ) = 1 := by
    rw [← mul_rpow (by norm_num) (by norm_num)]; norm_num
  simp only [one_rpow, mul_one] at h1
  norm_num at h1 h2 h3
  have : (3 / 2 : ℝ) * 3 = Γ * Γ := by
    rw [h2, h3]
    calc Γ * 2 ^ (-χ) * (Γ * (1 / 2) ^ (-χ)) = Γ * Γ * (2 ^ (-χ) * (1 / 2) ^ (-χ)) := by
          ring
      _ = Γ * Γ := by rw [hm, mul_one]
  rw [← h1] at this; norm_num at this

/-! ### Corollary 14.1: no stationary distribution -/

/-- Positive intervals lie in `(0, ∞)`. -/
theorem firmSize_uIcc_subset {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : uIcc p q ⊆ Ioi 0 :=
  fun _ hx => lt_of_lt_of_le (lt_inf_iff.2 ⟨hp, hq⟩) hx.1

/-- The jump-flux integral: if `0 ≤ G ≤ 1` is continuous on `(0, ∞)`, `c > 1` and `0 < δ ≤ M`,
then `∫_δ^M (G(y/c) − G(y))/y dy ≤ log c` (change of variables `u = y/c`). -/
theorem firmSize_jump_integral_le {G : ℝ → ℝ} (hG : ContinuousOn G (Ioi 0))
    (hG01 : ∀ y, 0 < y → 0 ≤ G y ∧ G y ≤ 1) {c δ M : ℝ} (hc : 1 < c) (hδ : 0 < δ)
    (hδM : δ ≤ M) :
    ∫ y in δ..M, (G (y / c) - G y) / y ≤ log c := by
  have hc0 : 0 < c := by linarith
  have hM : 0 < M := by linarith
  set F : ℝ → ℝ := fun u => G u / u with hFdef
  have hFc : ContinuousOn F (Ioi 0) :=
    hG.div continuousOn_id (fun y hy => ne_of_gt (mem_Ioi.1 hy))
  have hFi : ∀ p q, 0 < p → 0 < q → IntervalIntegrable F MeasureTheory.volume p q :=
    fun p q hp hq => (hFc.mono (firmSize_uIcc_subset hp hq)).intervalIntegrable
  have hGc : ContinuousOn (fun y => G (y / c) / y) (Ioi 0) :=
    (hG.comp (continuousOn_id.div_const c) (fun y hy => div_pos (mem_Ioi.1 hy) hc0)).div
      continuousOn_id (fun y hy => ne_of_gt (mem_Ioi.1 hy))
  have hGi : IntervalIntegrable (fun y => G (y / c) / y) MeasureTheory.volume δ M :=
    (hGc.mono (firmSize_uIcc_subset hδ hM)).intervalIntegrable
  have hsplit : ∫ y in δ..M, (G (y / c) - G y) / y =
      (∫ y in δ..M, G (y / c) / y) - ∫ y in δ..M, F y := by
    rw [← intervalIntegral.integral_sub hGi (hFi δ M hδ hM)]
    congr 1; funext y; simp only [hFdef]; ring
  have hsub : ∫ y in δ..M, G (y / c) / y = ∫ u in δ / c..M / c, F u := by
    have h1 : ∫ y in δ..M, G (y / c) / y = ∫ y in δ..M, (1 / c) * F (y / c) := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hy0 : 0 < y := firmSize_uIcc_subset hδ hM hy
      simp only [hFdef]; field_simp
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hc0.ne',
      smul_eq_mul]
    field_simp
  have hδc : 0 < δ / c := div_pos hδ hc0
  have hMc : 0 < M / c := div_pos hM hc0
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals (hFi _ _ hδc hδ) (hFi _ _ hδ hM)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (hFi _ _ hδc hMc)
    (hFi _ _ hMc hM)
  have hlow : ∫ u in δ / c..δ, F u ≤ log c := by
    have hle : δ / c ≤ δ := div_le_self hδ.le hc.le
    have h1 : ∫ u in δ / c..δ, F u ≤ ∫ u in δ / c..δ, 1 / u := by
      apply intervalIntegral.integral_mono_on hle (hFi _ _ hδc hδ)
      · exact (ContinuousOn.div continuousOn_const continuousOn_id
          (fun y hy => ne_of_gt (mem_Ioi.1 hy))).mono (firmSize_uIcc_subset hδc hδ)
          |>.intervalIntegrable
      · intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hδc hu.1
        exact div_le_div_of_nonneg_right (hG01 u hu0).2 hu0.le
    rw [integral_one_div_of_pos hδc hδ] at h1
    have : δ / (δ / c) = c := by field_simp
    rwa [this] at h1
  have hhigh : 0 ≤ ∫ u in M / c..M, F u := by
    apply intervalIntegral.integral_nonneg (div_le_self hM.le hc.le)
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hMc hu.1
    exact div_nonneg (hG01 u hu0).1 hu0.le
  rw [hsplit, hsub]
  linarith

/-- Acemoglu, Corollary 14.1, MS p. 538: with common incumbent R&D `z*` there is no stationary
firm-size distribution: no `C¹` ccdf on `(0, ∞)` satisfies the stationary balance. (Proof:
integrating the balance divided by `y` over `[δ, M]` gives `g(G(δ) − G(M)) ≤ a log lam + b log kap`;
letting `δ → 0`, `M → ∞` gives `g ≤ a log lam + b log kap < g`.) -/
theorem corollary_14_1 {a b lam kap : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 1 < lam)
    (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) :
    ¬ ∃ G f : ℝ → ℝ, firmSize_IsStationary a b lam kap (a * (lam - 1) + b * (kap - 1)) G f := by
  rintro ⟨G, f, hder, hfc, hG01, hlim0, hlimT, hbal⟩
  set g := a * (lam - 1) + b * (kap - 1) with hgdef
  have hg : 0 < g := by
    rcases hab with h | h
    · nlinarith [mul_nonneg hb (by linarith : (0 : ℝ) ≤ kap - 1)]
    · nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ lam - 1)]
  have hD := firmSize_chiFn_deriv_zero_neg ha hb hlam hkap hab
  set D := g - (a * log lam + b * log kap) with hDdef
  have hDpos : 0 < D := by rw [hDdef]; linarith
  set ε := D / (4 * g) with hεdef
  have hε : 0 < ε := by positivity
  have hGc : ContinuousOn G (Ioi 0) :=
    fun y hy => (hder y (mem_Ioi.1 hy)).continuousAt.continuousWithinAt
  obtain ⟨δ, hδG, hδ⟩ :=
    ((hlim0.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))).and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ
  obtain ⟨M, hMG, hMδ⟩ :=
    ((hlimT.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop δ)).exists
  have hM0 : 0 < M := by linarith
  have hsub := firmSize_uIcc_subset hδ0 hM0
  have hfi : IntervalIntegrable f MeasureTheory.volume δ M :=
    (hfc.mono hsub).intervalIntegrable
  have hftc : ∫ y in δ..M, -f y = G M - G δ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hder y (hsub hy)) hfi.neg
  rw [intervalIntegral.integral_neg] at hftc
  have hcont : ∀ c, 0 < c → ContinuousOn (fun y => (G (y / c) - G y) / y) (Ioi 0) := by
    intro c hc
    exact ((hGc.comp (continuousOn_id.div_const c)
      (fun y hy => div_pos (mem_Ioi.1 hy) hc)).sub hGc).div continuousOn_id
      (fun y hy => ne_of_gt (mem_Ioi.1 hy))
  have hil := ((hcont lam (by linarith)).mono hsub).intervalIntegrable (μ := MeasureTheory.volume)
  have hik := ((hcont kap (by linarith)).mono hsub).intervalIntegrable (μ := MeasureTheory.volume)
  have hint : ∫ y in δ..M, g * f y =
      ∫ y in δ..M, (a * ((G (y / lam) - G y) / y) + b * ((G (y / kap) - G y) / y)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 : 0 < y := hsub hy
    have := hbal y hy0
    simp only
    field_simp
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hil.const_mul a)
    (hik.const_mul b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  have hjl := firmSize_jump_integral_le hGc hG01 hlam hδ0 hMδ.le
  have hjk := firmSize_jump_integral_le hGc hG01 hkap hδ0 hMδ.le
  have hint' : g * (G δ - G M) ≤ a * log lam + b * log kap := by
    have h1 : g * (G δ - G M) = g * ∫ y in δ..M, f y := by rw [← neg_sub, ← hftc]; ring
    rw [h1, hint]
    nlinarith [mul_le_mul_of_nonneg_left hjl ha, mul_le_mul_of_nonneg_left hjk hb]
  have hge : g * (1 - 2 * ε) < g * (G δ - G M) := by
    apply mul_lt_mul_of_pos_left _ hg; linarith
  have : g * (2 * ε) = D / 2 := by rw [hεdef]; field_simp; ring
  nlinarith

/-- Acemoglu, Proposition 14.8, MS p. 536, as printed: "if a stationary distribution exists, it is
Pareto with exponent one". True, but only vacuously: by `corollary_14_1` no stationary distribution
exists (the substantive content is `proposition_14_8_power`). -/
theorem proposition_14_8 {a b lam kap : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 1 < lam)
    (hkap : 1 < kap) (hab : 0 < a ∨ 0 < b) (G f : ℝ → ℝ)
    (hG : firmSize_IsStationary a b lam kap (a * (lam - 1) + b * (kap - 1)) G f) :
    ∃ Γ, 0 < Γ ∧ ∀ y, Γ ≤ y → G y = Γ / y :=
  absurd ⟨G, f, hG⟩ (corollary_14_1 ha hb hlam hkap hab)

/-! ### Proposition 14.9: a reflecting barrier at relative size `ε` -/

/-- Acemoglu, Proposition 14.9, MS p. 539: the stationary balance with the barrier of (14.71) in
the limit `z̄⁺ → ∞`: sizes never fall below `ε` (`G = 1` on `(−∞, ε]`), and firms reaching `ε`
jump at once to `lam ε`, adding a constant re-injection flux `J` across every level
`y ∈ (ε, lam ε)`. -/
def firmSize_IsBarrierStationary (a b lam kap g ε : ℝ) (G f : ℝ → ℝ) : Prop :=
  (∀ y, y ≤ ε → G y = 1) ∧ (∀ y, ε < y → HasDerivAt G (-f y) y) ∧
  (∀ y, 0 ≤ G y ∧ G y ≤ 1) ∧ Tendsto G atTop (𝓝 0) ∧
  ∃ J, ∀ y, ε < y → g * y * f y =
    a * (G (y / lam) - G y) + b * (G (y / kap) - G y) + (if y < lam * ε then J else 0)

/-- The Pareto ccdf with exponent one and minimum `ε`: `Pr[x̃ > y] = min(1, ε/y)`. -/
noncomputable def firmSize_paretoCCDF (ε y : ℝ) : ℝ := if y ≤ ε then 1 else ε / y

theorem firmSize_paretoCCDF_of_ge {ε u : ℝ} (hε : 0 < ε) (h : ε ≤ u) :
    firmSize_paretoCCDF ε u = ε / u := by
  unfold firmSize_paretoCCDF
  split_ifs with h'
  · rw [le_antisymm h' h, div_self hε.ne']
  · rfl

theorem firmSize_paretoCCDF_hasDerivAt {ε y : ℝ} (hε : 0 < ε) (hy : ε < y) :
    HasDerivAt (firmSize_paretoCCDF ε) (-(ε / y ^ 2)) y := by
  have hy0 : y ≠ 0 := by linarith
  have h := (hasDerivAt_inv hy0).const_mul ε
  refine (h.congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hy] with u hu
  rw [firmSize_paretoCCDF_of_ge hε hu.le, div_eq_mul_inv]

/-- Acemoglu, Proposition 14.9, MS p. 539: the exact Pareto ccdf satisfies the barrier balance on
the tail `y ≥ kap ε` (there no re-injection term is present, since `y ≥ lam ε`). -/
theorem firmSize_pareto_tail_balance {a b lam kap ε y : ℝ} (hε : 0 < ε) (hlam : 1 < lam)
    (hkl : lam ≤ kap) (hy : kap * ε ≤ y) :
    ¬ y < lam * ε ∧
    (a * (lam - 1) + b * (kap - 1)) * y * (ε / y ^ 2) =
      a * (firmSize_paretoCCDF ε (y / lam) - firmSize_paretoCCDF ε y) +
        b * (firmSize_paretoCCDF ε (y / kap) - firmSize_paretoCCDF ε y) := by
  have hk0 : 0 < kap := by linarith
  have hl0 : 0 < lam := by linarith
  have hy0 : 0 < y := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have h1 : ε ≤ y / lam := by rw [le_div_iff₀ hl0]; nlinarith
  have h2 : ε ≤ y / kap := by rw [le_div_iff₀ hk0]; linarith
  have h3 : ε ≤ y := by nlinarith
  rw [firmSize_paretoCCDF_of_ge hε h1, firmSize_paretoCCDF_of_ge hε h2,
    firmSize_paretoCCDF_of_ge hε h3]
  field_simp

/-- Acemoglu, Proposition 14.9, MS p. 539: with entry (`b > 0`) the exact Pareto ccdf violates the
barrier balance at every `y ∈ [lam ε, kap ε)`: the jump flux falls short of the drift flux by
`b(kap ε/y − 1) > 0` (entry jumps across `y` can only come from `(ε, y]`). -/
theorem firmSize_pareto_gap_imbalance {a b lam kap ε y : ℝ} (hε : 0 < ε) (hlam : 1 < lam)
    (hb : 0 < b) (hy1 : lam * ε ≤ y) (hy2 : y < kap * ε) :
    a * (firmSize_paretoCCDF ε (y / lam) - firmSize_paretoCCDF ε y) +
        b * (firmSize_paretoCCDF ε (y / kap) - firmSize_paretoCCDF ε y) <
      (a * (lam - 1) + b * (kap - 1)) * y * (ε / y ^ 2) := by
  have hl0 : 0 < lam := by linarith
  have hy0 : 0 < y := by nlinarith
  have hk0 : 0 < kap := by
    by_contra h; push Not at h; nlinarith
  have h1 : ε ≤ y / lam := by rw [le_div_iff₀ hl0]; linarith
  have h2 : y / kap ≤ ε := by rw [div_le_iff₀ hk0]; linarith [mul_comm ε kap]
  have h3 : ε ≤ y := by nlinarith
  have hG2 : firmSize_paretoCCDF ε (y / kap) = 1 := by simp [firmSize_paretoCCDF, h2]
  rw [firmSize_paretoCCDF_of_ge hε h1, hG2, firmSize_paretoCCDF_of_ge hε h3]
  have key : 1 < ε / y * kap := by
    rw [div_mul_eq_mul_div, one_lt_div hy0]; linarith [mul_comm ε kap]
  have e : (a * (lam - 1) + b * (kap - 1)) * y * (ε / y ^ 2) =
      a * (ε / (y / lam) - ε / y) + b * (1 - ε / y) - b * (1 - ε / y * kap) := by
    field_simp; ring
  rw [e]
  nlinarith

/-- Acemoglu, Proposition 14.9, MS p. 539: "there exists a unique stationary firm-size
distribution given by the Pareto distribution with an exponent of one" is false: the Pareto ccdf
`min(1, ε/y)` is not a stationary solution of the barrier balance for any density and any
re-injection flux (on `(ε, lam ε)` the flux `J` would have to equal `(g + a + b)ε/y − (a + b)`,
which is not constant in `y`). -/
theorem proposition_14_9_printed_false {a b lam kap g ε : ℝ} (hε : 0 < ε) (hlam : 1 < lam)
    (hkl : lam ≤ kap) (hpos : 0 < g + a + b) (f : ℝ → ℝ) :
    ¬ firmSize_IsBarrierStationary a b lam kap g ε (firmSize_paretoCCDF ε) f := by
  rintro ⟨_, hder, _, _, J, hJ⟩
  have hl0 : 0 < lam := by linarith
  have hk0 : 0 < kap := by linarith
  have key : ∀ y, ε < y → y < lam * ε → J = (g + a + b) * ε / y - (a + b) := by
    intro y hy1 hy2
    have hy0 : 0 < y := by linarith
    have hf : f y = ε / y ^ 2 := by
      have := (hder y hy1).unique (firmSize_paretoCCDF_hasDerivAt hε hy1)
      linarith
    have h1 : y / lam ≤ ε := by rw [div_le_iff₀ hl0]; linarith
    have h2 : y / kap ≤ ε := by rw [div_le_iff₀ hk0]; nlinarith
    have e := hJ y hy1
    rw [show (if y < lam * ε then J else 0) = J by simp [hy2], hf,
      firmSize_paretoCCDF_of_ge hε hy1.le] at e
    rw [show firmSize_paretoCCDF ε (y / lam) = 1 by simp [firmSize_paretoCCDF, h1],
      show firmSize_paretoCCDF ε (y / kap) = 1 by simp [firmSize_paretoCCDF, h2]] at e
    field_simp at e ⊢
    linarith
  set d := lam - 1 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hy1 := key (ε * (1 + d / 3)) (by nlinarith) (by nlinarith)
  have hy2 := key (ε * (1 + 2 * d / 3)) (by nlinarith) (by nlinarith)
  have hne : (g + a + b) * ε / (ε * (1 + d / 3)) ≠ (g + a + b) * ε / (ε * (1 + 2 * d / 3)) := by
    intro h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    nlinarith [mul_pos (mul_pos hpos (mul_pos hε hε)) hd0]
  exact hne (by linarith)

/-- Acemoglu, Proposition 14.9, MS p. 539, corrected (the tail statement): in any stationary
solution of the barrier balance whose tail is a power law, `G(y) = Γy^{-χ}` (`Γ > 0`) for all large
`y`, the exponent is exactly one: the distribution has a Pareto-one tail. -/
theorem proposition_14_9 {a b lam kap ε Γ χ y₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 1 < lam)
    (hkl : lam ≤ kap) (hab : 0 < a ∨ 0 < b) (hε : 0 < ε) (hΓ : 0 < Γ) {G f : ℝ → ℝ}
    (hG : firmSize_IsBarrierStationary a b lam kap (a * (lam - 1) + b * (kap - 1)) ε G f)
    (htail : ∀ y, y₀ ≤ y → G y = Γ * y ^ (-χ)) : χ = 1 := by
  obtain ⟨_, hder, _, hlim, J, hJ⟩ := hG
  have hkap : 1 < kap := by linarith
  have hl0 : 0 < lam := by linarith
  have hk0 : 0 < kap := by linarith
  set y₁ := max y₀ ε + 1 with hy₁
  have hy₁0 : y₀ < y₁ := by rw [hy₁]; linarith [le_max_left y₀ ε]
  have hy₁ε : ε < y₁ := by rw [hy₁]; linarith [le_max_right y₀ ε]
  set y := kap * y₁ with hydef
  have hy₁pos : 0 < y₁ := by linarith
  have hyy₁ : y₁ < y := by rw [hydef]; nlinarith
  have hy0 : 0 < y := by linarith
  have hεy : ε < y := by linarith
  have hlamy : ¬ y < lam * ε := by rw [hydef]; push Not; nlinarith
  have hyk : y / kap = y₁ := by rw [hydef]; field_simp
  have hyl : y₀ ≤ y / lam := by
    rw [le_div_iff₀ hl0, hydef]; nlinarith
  have hf : f y = χ * Γ * y ^ (-χ - 1) := by
    have h1 : HasDerivAt G (-(χ * Γ * y ^ (-χ - 1))) y := by
      refine (firmSize_power_hasDerivAt Γ χ y hy0).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (by linarith : y₀ < y)] with u hu
      exact htail u hu.le
    have := (hder y hεy).unique h1
    linarith
  have e := hJ y hεy
  rw [show (if y < lam * ε then J else 0) = 0 by simp [hlamy], add_zero, hf, htail _ hyl,
    htail y (by linarith),
    htail (y / kap) (by rw [hyk]; exact hy₁0.le)] at e
  have hres := firmSize_power_residual a b lam kap (a * (lam - 1) + b * (kap - 1)) Γ χ y hl0 hk0
    hy0
  have hpos : Γ * y ^ (-χ) ≠ 0 := mul_ne_zero hΓ.ne' (rpow_pos_of_pos hy0 _).ne'
  have h0 : Γ * y ^ (-χ) * firmSize_chiFn a b lam kap (a * (lam - 1) + b * (kap - 1)) χ = 0 := by
    rw [← hres]; linarith
  have hroot := (firmSize_chiFn_roots ha hb hlam hkap hab).1
    ((mul_eq_zero.1 h0).resolve_left hpos)
  rcases hroot with rfl | h
  · exfalso
    have hc : Tendsto G atTop (𝓝 Γ) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop y₀] with u hu
      rw [htail u hu]; simp
    exact hΓ.ne' (tendsto_nhds_unique hc hlim)
  · exact h

/-- Acemoglu, Proposition 14.9, MS p. 539, the existence part: a stationary solution of the
barrier balance exists. Its proof (positive recurrence of the barrier process) is deferred
(programme decision 6 (i)); it enters only as this hypothesis. -/
def firmSize_BarrierStationaryExists (a b lam kap ε : ℝ) : Prop :=
  ∃ G f : ℝ → ℝ, firmSize_IsBarrierStationary a b lam kap (a * (lam - 1) + b * (kap - 1)) ε G f

/-- Non-vacuity of `firmSize_BarrierStationaryExists`: with no innovation (`a = b = 0`, so
`g = 0`) the Pareto ccdf with density `ε/y²` is stationary. -/
theorem firmSize_barrierStationary_instance (lam kap ε : ℝ) (hε : 0 < ε) :
    firmSize_BarrierStationaryExists 0 0 lam kap ε := by
  refine ⟨firmSize_paretoCCDF ε, fun y => ε / y ^ 2, fun y hy => by simp [firmSize_paretoCCDF, hy],
    fun y hy => firmSize_paretoCCDF_hasDerivAt hε hy, fun y => ?_, ?_, 0, fun y _ => ?_⟩
  · unfold firmSize_paretoCCDF
    split_ifs with h
    · norm_num
    · push Not at h
      have hy : 0 < y := by linarith
      exact ⟨by positivity, by rw [div_le_one hy]; exact h.le⟩
  · refine ((tendsto_const_nhds (x := ε)).div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop ε] with u hu
    rw [firmSize_paretoCCDF_of_ge hε hu]; rfl
  · simp

end FirmSize

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Step-by-step innovation (Acemoglu, §14.4)

Acemoglu, *Introduction to Modern Economic Growth*, §14.4, MS pp. 539–552: two Bertrand duopolists
per industry, Cobb–Douglas aggregator, technology gap `n` with leader R&D `zₙ`, neck-and-neck R&D
`z₀` (by each firm), follower R&D `z₋₁`, IPR expiry rate `κ`, normalised values `vₙ = Vₙ/Y`,
labour share `ω = w/Y`, R&D cost `ωG(z)`.

Static block: `equation_14_77`, `exercise_14_27` (= (14.78), the limit price `w/q₋ᵢ`, as a Nash
equilibrium of MWG's `bcGame` with ties to the leader), `equation_14_79`, `equation_14_85`,
`equation_14_86`, `exercise_14_28` (= (14.91)), `equation_14_94` ((14.92) normalised by `Y`).
R&D technology: `equation_14_80_printed_false`, `equation_14_80_concavity_printed_false`
(assumptions on `Φ` inconsistent), `equation_14_81` (`G = Φ⁻¹` strictly convex),
`equation_14_97_concave_printed_false` ("`G` strictly concave", p. 546, is false).

Steady-state Markov perfect equilibrium: `stepByStep_IsValueSystem` ((14.94)–(14.99)),
`stepByStep_IsStationaryDist` ((14.100)–(14.101)), `stepByStep_LabourClears` ((14.103)),
`stepByStep_growthRate` ((14.104)), `definition_14_1`.

* Policies: `equation_14_97` (interior first-order condition), `stepByStep_policy_mono`
  (monotone comparative statics), `stepByStep_policy_unique`.
* Proposition 14.10: `proposition_14_10`. Proposition 14.11: `proposition_14_11`,
  `proposition_14_11_bound` (`vₙ ≤ 1/ρ`). Proposition 14.12 / Exercise 14.29:
  `proposition_14_12`, `exercise_14_29`. Proposition 14.13: `proposition_14_13`,
  `proposition_14_13_neck_strict`; Exercise 14.30 corrected: `exercise_14_30`
  (`z₁ ≤ z₀`, strict iff `z₀ > 0`), `exercise_14_30_printed_false`.
* Stationary distribution (programme decision 6 (ii)): `equation_14_102` (corrected:
  `2z₀μ₀ = (1 − μ₀)(z₋₁ + κ)`), `equation_14_102_printed_false`,
  `stepByStep_stationaryDist_existsUnique` (explicit recursive solution, finite support).
* Existence (programme decision 6 (iii), cited from Acemoglu–Akcigit):
  `stepByStep_SteadyStateExists`
  with the solved instances `stepByStep_instance_positive` (`g = log 2/15 > 0`) and
  `stepByStep_instance_zero` (no R&D, `g = 0`).
* Exercise 14.31: `exercise_14_31_printed_false`, `exercise_14_31_1`, `exercise_14_31_1_instance`,
  `exercise_14_31_2`. Exercise 14.33(2)(a): `exercise_14_33_2a_limit`,
  `exercise_14_33_2a_expected`.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set Finset
open MWG.MarketPower MWG.NoncooperativeGames MWG.SimultaneousMoveGames

section StepByStep

/-! ### Static equilibrium in an industry: (14.75)–(14.91) -/

/-- Acemoglu (14.77), MS p. 541: with `y = q l`, the cost `w y/q` of output `y` has marginal cost
`w/q`. -/
theorem equation_14_77 (w q y : ℝ) : HasDerivAt (fun y => w * (y / q)) (w / q) y := by
  exact (((hasDerivAt_id y).div_const q).const_mul w).congr_deriv (by ring)

/-- The unit-elastic Cobb–Douglas demand (14.75), MS p. 541: `y = Y/p` at positive prices. -/
noncomputable def stepByStep_demand (Y p : ℝ) : ℝ := if 0 < p then Y / p else 0

/-- Leader's profit from selling the whole market at `p ≤ c₂` is at most its profit at `c₂`,
strictly so for `p ≠ c₂` (profit `Y(1 − c₁/p)` is increasing in `p`). -/
theorem stepByStep_leader_best {Y c₁ c₂ p : ℝ} (hY : 0 < Y) (hc₁ : 0 < c₁) (h12 : c₁ < c₂)
    (hp : p ≠ c₂) :
    bcTieProfit₁ (stepByStep_demand Y) c₁ p c₂ < bcTieProfit₁ (stepByStep_demand Y) c₁ c₂ c₂ := by
  have hc₂ : 0 < c₂ := by linarith
  have hrhs : bcTieProfit₁ (stepByStep_demand Y) c₁ c₂ c₂ = (c₂ - c₁) * (Y / c₂) := by
    simp [bcTieProfit₁, stepByStep_demand, hc₂]
  have hpos : 0 < (c₂ - c₁) * (Y / c₂) := mul_pos (by linarith) (div_pos hY hc₂)
  rw [hrhs]
  unfold bcTieProfit₁ stepByStep_demand
  by_cases hle : p ≤ c₂
  · rw [ite_eq_left hle]
    by_cases hp0 : 0 < p
    · rw [ite_eq_left hp0]
      have hlt : p < c₂ := lt_of_le_of_ne hle hp
      have : (p - c₁) * (Y / p) = Y - c₁ * Y / p := by field_simp
      have h2 : (c₂ - c₁) * (Y / c₂) = Y - c₁ * Y / c₂ := by field_simp
      rw [this, h2]
      have : c₁ * Y / c₂ < c₁ * Y / p := div_lt_div_of_pos_left (by positivity) hp0 hlt
      linarith
    · rw [ite_eq_right hp0, mul_zero]; exact hpos
  · rw [ite_eq_right hle, mul_zero]; exact hpos

/-- Acemoglu (14.78), Exercise 14.27, MS pp. 542, 561: with marginal costs `c₁ = w/qᵢ < c₂ = w/q₋ᵢ`
and ties resolved in favour of the leader, both firms pricing at the follower's marginal cost
`w/q₋ᵢ` is a Nash equilibrium of the Bertrand game (MWG's `bcGame`), and it is the leader's unique
best reply to the follower's price `w/q₋ᵢ`. -/
theorem exercise_14_27 {w qL qF Y : ℝ} (hw : 0 < w) (hqF : 0 < qF) (hq : qF < qL) (hY : 0 < Y) :
    IsNashEquilibrium (bcGame ℝ (bcTieProfit₁ (stepByStep_demand Y) (w / qL))
        (bcTieProfit₂ (stepByStep_demand Y) (w / qF))) ![w / qF, w / qF] ∧
      ∀ p, p ≠ w / qF → bcTieProfit₁ (stepByStep_demand Y) (w / qL) p (w / qF) <
        bcTieProfit₁ (stepByStep_demand Y) (w / qL) (w / qF) (w / qF) := by
  have hqL : 0 < qL := by linarith
  have hc₁ : 0 < w / qL := div_pos hw hqL
  have h12 : w / qL < w / qF := div_lt_div_of_pos_left hw hqF hq
  refine ⟨(bcGame_nash_iff _ _ _ _).2 ⟨fun s => ?_, fun s => ?_⟩,
    fun p hp => stepByStep_leader_best hY hc₁ h12 hp⟩
  · rcases eq_or_ne s (w / qF) with rfl | hs
    · exact le_rfl
    · exact (stepByStep_leader_best hY hc₁ h12 hs).le
  · unfold bcTieProfit₂ stepByStep_demand
    simp only [sub_self, zero_mul]
    split_ifs with h1 h2
    · have : 0 < s := h2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_pos hY this).le
    · simp
    · simp

/-- Acemoglu (14.79), MS p. 542: at the limit price `p = w/q₋ᵢ` the demand `Y/p` is
`q₋ᵢY/w`. -/
theorem equation_14_79 {w qF Y : ℝ} (hw : 0 < w) (hqF : 0 < qF) :
    stepByStep_demand Y (w / qF) = qF * Y / w := by
  rw [stepByStep_demand, ite_eq_left (div_pos hw hqF)]; field_simp

/-- Acemoglu (14.85), MS p. 543: with `qᵢ = lam^{nᵢ}`, `q₋ᵢ = lam^{n₋ᵢ}`, operating profit
`(w/q₋ᵢ − w/qᵢ)·Y/(w/q₋ᵢ) = (1 − lam^{−n})Y`, `n = nᵢ − n₋ᵢ`. -/
theorem equation_14_85 {lam w Y : ℝ} (hlam : 0 < lam) (hw : 0 < w) (ni nf : ℤ) :
    (w / lam ^ nf - w / lam ^ ni) * (Y / (w / lam ^ nf)) = (1 - lam ^ (-(ni - nf))) * Y := by
  have h1 : lam ^ ni ≠ 0 := zpow_ne_zero _ hlam.ne'
  have h2 : lam ^ nf ≠ 0 := zpow_ne_zero _ hlam.ne'
  rw [neg_sub, zpow_sub₀ hlam.ne']
  field_simp

/-- Acemoglu (14.86), MS p. 545: production labour of the leader, `l = y/qᵢ = lam^{−n}Y/w`. -/
theorem equation_14_86 {lam w Y : ℝ} (hlam : 0 < lam) (hw : 0 < w) (ni nf : ℤ) :
    (lam ^ nf * Y / w) / lam ^ ni = lam ^ (-(ni - nf)) * Y / w := by
  have h1 : lam ^ ni ≠ 0 := zpow_ne_zero _ hlam.ne'
  rw [neg_sub, zpow_sub₀ hlam.ne']
  field_simp

/-- Acemoglu (14.91), Exercise 14.28, MS pp. 546, 561, for finitely many industry types `j` with
weights `μⱼ` (`∑ μⱼ = 1`), leader quality `qⱼ` and gap `nⱼ`: if
`ln Y = ∑ μⱼ ln(qⱼ lⱼ)` with `lⱼ = lam^{−nⱼ}Y/w` (14.86), then `w = Q·lam^{−∑ μⱼnⱼ}`, where
`ln Q = ∑ μⱼ ln qⱼ` (14.90). -/
theorem exercise_14_28 {ι : Type*} (s : Finset ι) (μ q n : ι → ℝ) {lam w Y : ℝ}
    (hlam : 0 < lam) (hw : 0 < w) (hY : 0 < Y) (hq : ∀ j ∈ s, 0 < q j)
    (hμ : ∑ j ∈ s, μ j = 1)
    (hlnY : log Y = ∑ j ∈ s, μ j * log (q j * (lam ^ (-(n j)) * Y / w))) :
    w = exp (∑ j ∈ s, μ j * log (q j)) * lam ^ (-(∑ j ∈ s, μ j * n j)) := by
  have hexp : ∀ j ∈ s, μ j * log (q j * (lam ^ (-(n j)) * Y / w)) =
      μ j * log (q j) + μ j * (log Y - log w) - μ j * n j * log lam := by
    intro j hj
    have hqj := hq j hj
    rw [log_mul hqj.ne' (by positivity), log_div (by positivity) hw.ne',
      log_mul (by positivity) hY.ne', log_rpow hlam (-(n j))]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, hμ, one_mul] at hlnY
  have hlw : log w = ∑ j ∈ s, μ j * log (q j) + log lam * -(∑ j ∈ s, μ j * n j) := by linarith
  rw [rpow_def_of_pos hlam, ← exp_add, ← hlw, exp_log hw]

/-- Acemoglu (14.92)–(14.94), MS p. 546: with `Vₙ = vₙY`, `V̇ₙ = g vₙY`, `r = g + ρ`, profit
`πₙY` and wage `ωY`, the HJB equation (14.92) at a given R&D level `z` is equivalent to its
normalised form (14.94); so the two maximisation problems coincide. -/
theorem equation_14_94 {Y g ρ v vnext v0 ω pr c z Gz : ℝ} (hY : 0 < Y) :
    ((g + ρ) * (v * Y) - g * (v * Y) =
        pr * Y - ω * Y * Gz + z * (vnext * Y - v * Y) + c * (v0 * Y - v * Y)) ↔
      ρ * v = pr - ω * Gz + z * (vnext - v) + c * (v0 - v) := by
  have e1 : (g + ρ) * (v * Y) - g * (v * Y) = Y * (ρ * v) := by ring
  have e2 : pr * Y - ω * Y * Gz + z * (vnext * Y - v * Y) + c * (v0 * Y - v * Y) =
      Y * (pr - ω * Gz + z * (vnext - v) + c * (v0 - v)) := by ring
  rw [e1, e2]
  exact mul_right_inj' hY.ne'

/-! ### The R&D technology (14.80)–(14.81) -/

/-- Acemoglu (14.80), MS p. 542: the printed assumptions `Φ′ > 0` everywhere and `Φ′(h) = 0` for
`h ≥ h̄` are inconsistent. -/
theorem equation_14_80_printed_false :
    ¬ ∃ (Φ : ℝ → ℝ) (hbar : ℝ), 0 < hbar ∧ (∀ h, 0 < deriv Φ h) ∧ ∀ h, hbar ≤ h → deriv Φ h = 0 :=
  fun ⟨_, hbar, _, hpos, hzero⟩ => (hpos hbar).ne' (hzero hbar le_rfl)

/-- Acemoglu (14.80), MS p. 542: `Φ″ < 0` everywhere is also inconsistent with `Φ′ = 0` on
`[h̄, ∞)` (there `Φ′` is constant, so `Φ″ = 0`). -/
theorem equation_14_80_concavity_printed_false :
    ¬ ∃ (Φ : ℝ → ℝ) (hbar : ℝ), (∀ h, deriv (deriv Φ) h < 0) ∧
      ∀ h, hbar ≤ h → deriv Φ h = 0 := by
  rintro ⟨Φ, hbar, hneg, hzero⟩
  have hev : deriv Φ =ᶠ[𝓝 (hbar + 1)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (by linarith : hbar < hbar + 1)] with h hh
    exact hzero h hh.le
  have := hneg (hbar + 1)
  rw [hev.deriv_eq, deriv_const] at this
  exact lt_irrefl _ this

/-- Acemoglu (14.81), MS p. 542: if `Φ` is strictly increasing and strictly concave on `[0, ∞)`,
its inverse `G` (on a convex set `T` of innovation rates) is strictly convex. -/
theorem equation_14_81 {Φ G : ℝ → ℝ} {T : Set ℝ} (hT : Convex ℝ T)
    (hmono : StrictMonoOn Φ (Ici 0)) (hconc : StrictConcaveOn ℝ (Ici 0) Φ)
    (hG : ∀ z ∈ T, 0 ≤ G z ∧ Φ (G z) = z) : StrictConvexOn ℝ T G := by
  refine ⟨hT, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab => ?_⟩
  obtain ⟨h₁, e₁⟩ := hG z₁ hz₁
  obtain ⟨h₂, e₂⟩ := hG z₂ hz₂
  have hne' : G z₁ ≠ G z₂ := fun h => hne (by rw [← e₁, ← e₂, h])
  have hc := hconc.2 (mem_Ici.2 h₁) (mem_Ici.2 h₂) hne' ha hb hab
  have hz : a • z₁ + b • z₂ ∈ T := hT hz₁ hz₂ ha.le hb.le hab
  obtain ⟨h₃, e₃⟩ := hG _ hz
  simp only [smul_eq_mul] at hc hz h₃ e₃ ⊢
  rw [e₁, e₂] at hc
  have hmem : a * G z₁ + b * G z₂ ∈ Ici (0 : ℝ) := mem_Ici.2 (by positivity)
  rw [← e₃] at hc
  exact (hmono.lt_iff_lt (mem_Ici.2 h₃) hmem).1 hc

/-- Acemoglu, MS p. 546: "since `G` is ... strictly concave" is false. For `Φ = √·` (strictly
increasing, strictly concave on `[0, ∞)`), the inverse `G(z) = z²` is strictly convex by
`equation_14_81`, hence not strictly concave. -/
theorem equation_14_97_concave_printed_false :
    StrictConvexOn ℝ (Ici 0) (fun z : ℝ => z ^ 2) ∧
      ¬ StrictConcaveOn ℝ (Ici 0) (fun z : ℝ => z ^ 2) := by
  have hconv : StrictConvexOn ℝ (Ici 0) (fun z : ℝ => z ^ 2) :=
    equation_14_81 (convex_Ici 0) (fun x hx y _ hxy => sqrt_lt_sqrt hx hxy) strictConcaveOn_sqrt
      (fun z hz => ⟨sq_nonneg z, sqrt_sq hz⟩)
  refine ⟨hconv, fun hcc => ?_⟩
  have h1 := hconv.2 (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 zero_le_one) zero_ne_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 := hcc.2 (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 zero_le_one) zero_ne_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  linarith

/-! ### The steady-state value system (14.94)–(14.99) -/

/-- Normalised operating profit of a leader `n` steps ahead, `1 − lam^{−n}` (14.85). -/
noncomputable def stepByStep_profit (lam : ℝ) (n : ℕ) : ℝ := 1 - (lam ^ n)⁻¹

theorem stepByStep_profit_nonneg {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) :
    0 ≤ stepByStep_profit lam n :=
  sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ hlam))

theorem stepByStep_profit_le_one {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    stepByStep_profit lam n ≤ 1 := by
  unfold stepByStep_profit; have := inv_nonneg.2 (pow_pos hlam n).le; linarith

theorem stepByStep_profit_zero (lam : ℝ) : stepByStep_profit lam 0 = 0 := by
  simp [stepByStep_profit]

theorem stepByStep_profit_succ (lam : ℝ) (n : ℕ) :
    stepByStep_profit lam (n + 1) - stepByStep_profit lam n = (lam ^ n)⁻¹ * (1 - lam⁻¹) := by
  unfold stepByStep_profit
  rw [pow_succ, mul_inv]; ring

theorem stepByStep_profit_second (lam : ℝ) (n : ℕ) :
    stepByStep_profit lam (n + 2) - 2 * stepByStep_profit lam (n + 1) + stepByStep_profit lam n =
      -((lam ^ n)⁻¹ * (1 - lam⁻¹) ^ 2) := by
  unfold stepByStep_profit
  rw [pow_succ, pow_succ, mul_inv, mul_inv]; ring

theorem stepByStep_profit_lt {lam : ℝ} (hlam : 1 < lam) (n : ℕ) :
    stepByStep_profit lam n < stepByStep_profit lam (n + 1) := by
  have h := stepByStep_profit_succ lam n
  have h1 : 0 < (lam ^ n)⁻¹ := inv_pos.2 (pow_pos (by linarith) n)
  have h2 : 0 < 1 - lam⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)
  nlinarith [mul_pos h1 h2]

/-- The right side of (14.94), MS p. 546, for a leader `n ≥ 1` steps ahead choosing `z`, with
`c = z₋₁* + κ` the rate at which the follower catches up. -/
noncomputable def stepByStep_leaderObj (lam ω c : ℝ) (G : ℝ → ℝ) (v : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    ℝ :=
  stepByStep_profit lam n - ω * G z + z * (v (n + 1) - v n) + c * (v 0 - v n)

/-- The right side of (14.95), MS p. 546, for a neck-and-neck firm choosing `z` when its rival
chooses `z0`. -/
def stepByStep_neckObj (ω : ℝ) (G : ℝ → ℝ) (v : ℕ → ℝ) (vm1 z0 z : ℝ) : ℝ :=
  -(ω * G z) + z * (v 1 - v 0) + z0 * (vm1 - v 0)

/-- The right side of (14.96), MS p. 547, for a follower choosing `z`. -/
def stepByStep_followerObj (ω κ : ℝ) (G : ℝ → ℝ) (v : ℕ → ℝ) (vm1 z : ℝ) : ℝ :=
  -(ω * G z) + (z + κ) * (v 0 - vm1)

/-- `z ≥ 0` maximises `F` over `[0, ∞)`. -/
def stepByStep_IsMax (F : ℝ → ℝ) (z : ℝ) : Prop := 0 ≤ z ∧ ∀ z', 0 ≤ z' → F z' ≤ F z

/-- Acemoglu (14.94)–(14.99), MS pp. 546–547: the normalised values `v` (`vₙ`, `n ≥ 0`) and
`vm1` (`v₋₁`) satisfy the Bellman equations, the maxima being attained at the equilibrium
policies `z` (`zₙ`, with `z 0` the neck-and-neck rate) and `zm1` (`z₋₁`). -/
def stepByStep_IsValueSystem (lam ρ κ ω : ℝ) (G : ℝ → ℝ) (v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ)
    (zm1 : ℝ) : Prop :=
  (∀ n, 1 ≤ n → ρ * v n = stepByStep_leaderObj lam ω (zm1 + κ) G v n (z n) ∧
      stepByStep_IsMax (stepByStep_leaderObj lam ω (zm1 + κ) G v n) (z n)) ∧
  ρ * v 0 = stepByStep_neckObj ω G v vm1 (z 0) (z 0) ∧
  stepByStep_IsMax (stepByStep_neckObj ω G v vm1 (z 0)) (z 0) ∧
  ρ * vm1 = stepByStep_followerObj ω κ G v vm1 zm1 ∧
  stepByStep_IsMax (stepByStep_followerObj ω κ G v vm1) zm1

/-! ### Optimal R&D policies (14.97)–(14.99) -/

/-- Acemoglu (14.97)–(14.99), MS p. 547: at a positive optimal R&D rate the first-order
condition `ωG′(z) = Δv` holds (for objectives `K + zΔ − ωG(z)`). -/
theorem equation_14_97 {G F : ℝ → ℝ} {K Δ ω z d : ℝ} (hF : ∀ x, F x = K + x * Δ - ω * G x)
    (hz : stepByStep_IsMax F z) (hpos : 0 < z) (hd : HasDerivAt G d z) : Δ = ω * d := by
  have hmax : IsLocalMax F z :=
    Filter.eventually_of_mem (Ioi_mem_nhds hpos) (fun x hx => hz.2 x (le_of_lt hx))
  have hFd : HasDerivAt F (Δ - ω * d) z := by
    have h : HasDerivAt (fun x => K + x * Δ - ω * G x) (Δ - ω * d) z :=
      ((((hasDerivAt_id z).mul_const Δ).const_add K).sub (hd.const_mul ω)).congr_deriv (by ring)
    have hfun : F = fun x => K + x * Δ - ω * G x := funext fun x => hF x
    rw [hfun]; exact h
  have := hmax.hasDerivAt_eq_zero hFd
  linarith

/-- Monotone comparative statics of R&D (MS p. 547: "innovation rates are increasing in the
incremental value"): maximisers of `K + zΔ − ωG(z)` and `K′ + zΔ′ − ωG(z)` with `Δ < Δ′` satisfy
`z ≤ z′`. -/
theorem stepByStep_policy_mono {G F F' : ℝ → ℝ} {K K' Δ Δ' ω z z' : ℝ}
    (hF : ∀ x, F x = K + x * Δ - ω * G x) (hF' : ∀ x, F' x = K' + x * Δ' - ω * G x)
    (hz : stepByStep_IsMax F z) (hz' : stepByStep_IsMax F' z') (h : Δ < Δ') : z ≤ z' := by
  have h1 := hz.2 z' hz'.1
  have h2 := hz'.2 z hz.1
  rw [hF, hF] at h1
  rw [hF', hF'] at h2
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h)]

/-- With `G` strictly convex and `ω > 0`, the optimal R&D rate for a given increment `Δ` is
unique (objectives that differ by a constant). -/
theorem stepByStep_policy_unique {G F F' : ℝ → ℝ} {K K' Δ ω z z' : ℝ}
    (hconv : StrictConvexOn ℝ (Ici 0) G) (hω : 0 < ω)
    (hF : ∀ x, F x = K + x * Δ - ω * G x) (hF' : ∀ x, F' x = K' + x * Δ - ω * G x)
    (hz : stepByStep_IsMax F z) (hz' : stepByStep_IsMax F' z') : z = z' := by
  by_contra hne
  have h1 := hz.2 z' hz'.1
  have h2 := hz'.2 z hz.1
  rw [hF, hF] at h1
  rw [hF', hF'] at h2
  have hm := hz.2 ((1 / 2) * z + (1 / 2) * z') (by linarith [hz.1, hz'.1])
  have hc := hconv.2 (mem_Ici.2 hz.1) (mem_Ici.2 hz'.1) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [hF, hF] at hm
  nlinarith [mul_lt_mul_of_pos_left hc hω]

/-! ### Proposition 14.11 -/

/-- Acemoglu, Proposition 14.11, MS p. 549, first step: values are nonnegative (each firm can
choose `z = 0`). -/
theorem stepByStep_values_nonneg {lam ρ κ ω : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 ≤ lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hG0 : G 0 = 0)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) :
    0 ≤ v 0 ∧ 0 ≤ vm1 ∧ ∀ n, 0 ≤ v n := by
  obtain ⟨hL, hN, hNm, hF, hFm⟩ := hV
  have hz0 := hNm.1
  have hzm1 := hFm.1
  have hn0 := hNm.2 0 le_rfl
  have hf0 := hFm.2 0 le_rfl
  rw [← hN] at hn0
  rw [← hF] at hf0
  simp only [stepByStep_neckObj, stepByStep_followerObj, hG0, mul_zero, neg_zero, zero_mul,
    zero_add] at hn0 hf0
  have hv0 : 0 ≤ v 0 := by
    by_contra h
    push Not at h
    have hlt : v 0 < vm1 := by nlinarith
    nlinarith [mul_nonneg hz0 (sub_nonneg.2 hlt.le)]
  have hvm1 : 0 ≤ vm1 := by nlinarith
  refine ⟨hv0, hvm1, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hv0
  have h := (hL n hn).2.2 0 le_rfl
  rw [← (hL n hn).1] at h
  simp only [stepByStep_leaderObj, hG0, mul_zero, sub_zero, zero_mul, add_zero] at h
  have hp := stepByStep_profit_nonneg hlam n
  nlinarith [mul_nonneg (add_nonneg hzm1 hκ) hv0]

/-- Acemoglu, Proposition 14.11, MS pp. 549–550: `v₋₁ ≤ v₀`, `v₀ ≥ 0`, `v₋₁ ≥ 0` and `(vₙ)_{n≥0}`
is strictly increasing; if the values are bounded (finite net present values) they converge to
some `v∞ > 0` from below. -/
theorem proposition_14_11 {lam ρ κ ω : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 ≤ ω)
    (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) :
    0 ≤ v 0 ∧ 0 ≤ vm1 ∧ vm1 ≤ v 0 ∧ StrictMono v ∧
      (BddAbove (range v) → ∃ vinf, 0 < vinf ∧ Tendsto v atTop (𝓝 vinf) ∧ ∀ n, v n < vinf) := by
  obtain ⟨hv0, hvm1, hvn⟩ := stepByStep_values_nonneg hlam.le hρ hκ hG0 hV
  obtain ⟨hL, hN, hNm, hF, hFm⟩ := hV
  have hz0 := hNm.1
  have hzm1 := hFm.1
  have hc : 0 ≤ zm1 + κ := add_nonneg hzm1 hκ
  -- `v₋₁ ≤ v₀`
  have hfv : vm1 ≤ v 0 := by
    by_contra h
    push Not at h
    have : ρ * vm1 ≤ 0 := by
      rw [hF, stepByStep_followerObj]
      nlinarith [hGnn zm1 hzm1, mul_nonneg hω (hGnn zm1 hzm1),
        mul_nonneg (add_nonneg hzm1 hκ) (sub_nonneg.2 h.le)]
    nlinarith
  -- `v₀ < v₁`
  have h01 : v 0 < v 1 := by
    by_contra h
    push Not at h
    have h1 := (hL 1 le_rfl).2.2 0 le_rfl
    rw [← (hL 1 le_rfl).1] at h1
    simp only [stepByStep_leaderObj, hG0, mul_zero, sub_zero, zero_mul, add_zero] at h1
    have hp1 : 0 < stepByStep_profit lam 1 := by
      have := stepByStep_profit_lt hlam 0; rwa [stepByStep_profit_zero] at this
    have hρv0 : stepByStep_profit lam 1 ≤ ρ * v 0 := by nlinarith [mul_nonneg hc (sub_nonneg.2 h)]
    have : ρ * v 0 ≤ 0 := by
      rw [hN, stepByStep_neckObj]
      nlinarith [mul_nonneg hω (hGnn _ hz0), mul_nonneg hz0 (sub_nonneg.2 h),
        mul_nonneg hz0 (sub_nonneg.2 hfv)]
    linarith
  -- `vₙ < vₙ₊₁` for `n ≥ 1`
  have hstep : ∀ n, 1 ≤ n → v n < v (n + 1) := by
    intro n hn
    by_contra h
    push Not at h
    have he := (hL n hn).1
    have hzn := (hL n hn).2.1
    have h1 := (hL (n + 1) (by omega)).2.2 0 le_rfl
    rw [← (hL (n + 1) (by omega)).1] at h1
    simp only [stepByStep_leaderObj, hG0, mul_zero, sub_zero, zero_mul, add_zero] at h1
    rw [stepByStep_leaderObj] at he
    have hp := stepByStep_profit_lt hlam n
    nlinarith [mul_nonneg hω (hGnn _ hzn), mul_nonneg hzn (sub_nonneg.2 h)]
  have hmono : StrictMono v := strictMono_nat_of_lt_succ fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h01
    · exact hstep n hn
  refine ⟨hv0, hvm1, hfv, hmono, fun hbdd => ?_⟩
  refine ⟨⨆ n, v n, lt_of_lt_of_le (lt_of_le_of_lt hv0 h01) (le_ciSup hbdd 1),
    tendsto_atTop_ciSup hmono.monotone hbdd, fun n => ?_⟩
  exact lt_of_lt_of_le (hmono (Nat.lt_succ_self n)) (le_ciSup hbdd (n + 1))

/-- Increments of a bounded increasing value sequence vanish: `vₙ₊₁ − vₙ → 0`. -/
theorem stepByStep_increments_tendsto {v : ℕ → ℝ} (hmono : Monotone v)
    (hbdd : BddAbove (range v)) : Tendsto (fun n => v (n + 1) - v n) atTop (𝓝 0) := by
  have h := tendsto_atTop_ciSup hmono hbdd
  have h1 : Tendsto (fun n => v (n + 1)) atTop (𝓝 (⨆ n, v n)) := (tendsto_add_atTop_iff_nat 1).2 h
  simpa using h1.sub h

/-! ### Proposition 14.12 -/

/-- Acemoglu, Proposition 14.12 (Exercise 14.29), MS p. 550: there is `n* ≥ 1` with `zₙ = 0` for
all `n ≥ n*`. Hypotheses: `ω > 0` and `G(z) ≥ γz` with `γ > 0` (from `G(0) = 0`, `G′(0) > 0` and
convexity); bounded values. Proof: `vₙ₊₁ − vₙ → 0`, while `zₙ > 0` forces `vₙ₊₁ − vₙ ≥ ωγ`. -/
theorem proposition_14_12 {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hγ : 0 < γ) (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) :
    ∃ nstar, 1 ≤ nstar ∧ ∀ n, nstar ≤ n → z n = 0 := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨-, -, -, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have hD := stepByStep_increments_tendsto hmono.monotone hbdd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hD.eventually (gt_mem_nhds (mul_pos hω hγ)))
  refine ⟨N + 1, by omega, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨-, hzn, hmax⟩ := hV.1 n hn1
  have h0 := hmax 0 le_rfl
  simp only [stepByStep_leaderObj, hG0, mul_zero, sub_zero, zero_mul, add_zero] at h0
  have hlt := hN n (by omega)
  by_contra hne
  have hpos : 0 < z n := lt_of_le_of_ne hzn (Ne.symm hne)
  have := hGγ (z n) hzn
  nlinarith [mul_lt_mul_of_pos_left hlt hpos, mul_le_mul_of_nonneg_left this hω.le]

/-- Acemoglu, Exercise 14.29, MS p. 561: prove Proposition 14.12. -/
theorem exercise_14_29 {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hγ : 0 < γ) (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) :
    ∃ nstar, 1 ≤ nstar ∧ ∀ n, nstar ≤ n → z n = 0 :=
  proposition_14_12 hlam hρ hκ hω hγ hG0 hGγ hV hbdd

/-- Acemoglu, Proposition 14.11, MS p. 549, the bound: `vₙ ≤ 1/ρ` for all `n` and the limit
`v∞ ∈ (0, 1/ρ]` (flow profits are below one). -/
theorem proposition_14_11_bound {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hγ : 0 < γ) (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) :
    (∀ n, v n ≤ 1 / ρ) ∧ 0 < ⨆ n, v n ∧ ⨆ n, v n ≤ 1 / ρ := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨hv0, -, -, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  obtain ⟨nstar, hns, hz⟩ := proposition_14_12 hlam hρ hκ hω hγ hG0 hGγ hV hbdd
  have hzm1 := hV.2.2.2.2.1
  have htail : ∀ n, nstar ≤ n → v n ≤ 1 / ρ := by
    intro n hn
    have he := (hV.1 n (by omega)).1
    rw [stepByStep_leaderObj, hz n hn, hG0] at he
    have hp := stepByStep_profit_le_one (by linarith : (0 : ℝ) < lam) n
    have h0n : v 0 ≤ v n := hmono.monotone (Nat.zero_le n)
    rw [le_div_iff₀ hρ]
    nlinarith [mul_nonneg (add_nonneg hzm1 hκ) (sub_nonneg.2 h0n)]
  have hall : ∀ n, v n ≤ 1 / ρ := fun n =>
    le_trans (hmono.monotone (Nat.le_add_right n nstar)) (htail _ (by omega))
  refine ⟨hall, ?_, ciSup_le hall⟩
  exact lt_of_lt_of_le (lt_of_le_of_lt hv0 (hmono Nat.zero_lt_one)) (le_ciSup hbdd 1)

/-! ### Proposition 14.13 -/

/-- The second-difference inequality in the proof of Proposition 14.13, MS p. 551, for `m ≥ 1`
(states `m, m+1, m+2` are all leader states, so (14.108) applies); with `Dₙ = vₙ₊₁ − vₙ` and
`ρ̄ = ρ + z₋₁ + κ`: `(ρ̄ + zₘ)(Dₘ₊₁ − Dₘ) ≤ −lam^{−m}(1 − lam⁻¹)² + zₘ₊₂(Dₘ₊₂ − Dₘ₊₁)`. -/
theorem stepByStep_second_diff {lam ρ κ ω : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ}
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) {m : ℕ} (hm : 1 ≤ m) :
    (ρ + (zm1 + κ) + z m) * ((v (m + 2) - v (m + 1)) - (v (m + 1) - v m)) ≤
      -((lam ^ m)⁻¹ * (1 - lam⁻¹) ^ 2) +
        z (m + 2) * ((v (m + 3) - v (m + 2)) - (v (m + 2) - v (m + 1))) := by
  have e2 := (hV.1 (m + 2) (by omega)).1
  have i1 := (hV.1 (m + 1) (by omega)).2.2 (z (m + 2)) (hV.1 (m + 2) (by omega)).2.1
  have i1' := (hV.1 (m + 1) (by omega)).2.2 (z m) (hV.1 m hm).2.1
  have e0 := (hV.1 m hm).1
  have e1 := (hV.1 (m + 1) (by omega)).1
  rw [← e1] at i1 i1'
  have hp := stepByStep_profit_second lam m
  simp only [stepByStep_leaderObj] at e2 i1 i1' e0
  have h3 : m + 2 + 1 = m + 3 := rfl
  have h2 : m + 1 + 1 = m + 2 := rfl
  rw [h3] at e2
  rw [h2] at i1 i1'
  nlinarith

/-- Acemoglu, Proposition 14.13, MS p. 550, (14.107) re-indexed: the increments
`Dₘ = vₘ₊₁ − vₘ` are strictly decreasing from `m = 1` on. (The book's (14.107) compares
`vₙ₊₁ − vₙ` with `vₙ − vₙ₋₁` for `zₙ₊₁ ≤ zₙ`; the relevant comparison is `Dₙ₊₁ < Dₙ`.) -/
theorem stepByStep_increments_decreasing {lam ρ κ ω : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 ≤ ω)
    (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v))
    {m : ℕ} (hm : 1 ≤ m) : v (m + 2) - v (m + 1) < v (m + 1) - v m := by
  obtain ⟨-, -, -, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω hG0 hGnn hV
  have hzm1 := hV.2.2.2.2.1
  set D : ℕ → ℝ := fun n => v (n + 1) - v n with hDdef
  have hkey : ∀ j, 1 ≤ j → D j ≤ D (j + 1) → D (j + 1) < D (j + 2) := by
    intro j hj h
    have hs := stepByStep_second_diff hV hj
    have hk : 0 < (lam ^ j)⁻¹ * (1 - lam⁻¹) ^ 2 :=
      mul_pos (inv_pos.2 (pow_pos (by linarith) j))
        (pow_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)) 2)
    have hzj := (hV.1 j hj).2.1
    have hzj2 := (hV.1 (j + 2) (by omega)).2.1
    simp only [hDdef] at h ⊢
    by_contra hc
    push Not at hc
    have hnn : 0 ≤ (ρ + (zm1 + κ) + z j) * ((v (j + 2) - v (j + 1)) - (v (j + 1) - v j)) :=
      mul_nonneg (by linarith) (by linarith)
    have hnp : z (j + 2) * ((v (j + 3) - v (j + 2)) - (v (j + 2) - v (j + 1))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hzj2 (by linarith)
    linarith
  by_contra hc
  push Not at hc
  have hchain : ∀ i, D (m + i) ≤ D (m + i + 1) := by
    intro i
    induction i with
    | zero => simpa [hDdef] using hc
    | succ i ih =>
      have := hkey (m + i) (by omega) ih
      exact this.le
  have hge : ∀ i, D m ≤ D (m + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => exact le_trans ih (hchain i)
  have hDpos : 0 < D m := sub_pos.2 (hmono (Nat.lt_succ_self m))
  have hlim := stepByStep_increments_tendsto hmono.monotone hbdd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hDpos))
  have := hN (m + N) (by omega)
  have := hge N
  simp only [hDdef] at *
  linarith

/-- Acemoglu, Proposition 14.13, MS p. 550: in any steady-state equilibrium `zₙ₊₁ ≤ zₙ` for all
`n ≥ 1`, with `zₙ₊₁ < zₙ` whenever `zₙ > 0` (`G` differentiable on `(0, ∞)`), and
`z₀ ≥ z₋₁` (`G` strictly convex, `ω > 0`). -/
theorem proposition_14_13 {lam ρ κ ω : ℝ} {G G' : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x) (hconv : StrictConvexOn ℝ (Ici 0) G)
    (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) :
    (∀ n, 1 ≤ n → z (n + 1) ≤ z n) ∧ (∀ n, 1 ≤ n → 0 < z n → z (n + 1) < z n) ∧
      zm1 ≤ z 0 := by
  obtain ⟨hv0, hvm1, hfv, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have hdec := fun n (hn : 1 ≤ n) =>
    stepByStep_increments_decreasing hlam hρ hκ hω.le hG0 hGnn hV hbdd hn
  have hL : ∀ n, ∀ x, stepByStep_leaderObj lam ω (zm1 + κ) G v n x =
      (stepByStep_profit lam n + (zm1 + κ) * (v 0 - v n)) + x * (v (n + 1) - v n) - ω * G x :=
    fun n x => by unfold stepByStep_leaderObj; ring
  have hmonoz : ∀ n, 1 ≤ n → z (n + 1) ≤ z n := fun n hn =>
    stepByStep_policy_mono (hL (n + 1)) (hL n) (hV.1 (n + 1) (by omega)).2
      (hV.1 n hn).2 (hdec n hn)
  refine ⟨hmonoz, fun n hn hpos => ?_, ?_⟩
  · rcases lt_or_eq_of_le (hmonoz n hn) with h | h
    · exact h
    · exfalso
      have h1 := equation_14_97 (hL (n + 1)) (hV.1 (n + 1) (by omega)).2 (h ▸ hpos)
        (hGd _ (h ▸ hpos))
      have h2 := equation_14_97 (hL n) (hV.1 n hn).2 hpos (hGd _ hpos)
      rw [h] at h1
      have := hdec n hn
      linarith
  · have hNo : ∀ x, stepByStep_neckObj ω G v vm1 (z 0) x =
        z 0 * (vm1 - v 0) + x * (v 1 - v 0) - ω * G x :=
      fun x => by unfold stepByStep_neckObj; ring
    have hFo : ∀ x, stepByStep_followerObj ω κ G v vm1 x =
        κ * (v 0 - vm1) + x * (v 0 - vm1) - ω * G x :=
      fun x => by unfold stepByStep_followerObj; ring
    have hz0 := hV.2.2.1.1
    have hcmp : v 0 - vm1 ≤ v 1 - v 0 := by
      rcases eq_or_lt_of_le hz0 with h0 | h0
      · have he := hV.2.1
        rw [stepByStep_neckObj, ← h0, hG0] at he
        have : v 0 = 0 := by nlinarith
        have h01 := hmono (Nat.zero_lt_one)
        linarith
      · have he := hV.2.1
        rw [stepByStep_neckObj] at he
        have := mul_nonneg hω.le (hGnn _ hz0)
        by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc h0]
    rcases lt_or_eq_of_le hcmp with h | h
    · exact stepByStep_policy_mono hFo hNo hV.2.2.2.2 hV.2.2.1 h
    · rw [h] at hFo
      exact (stepByStep_policy_unique hconv hω hFo hNo hV.2.2.2.2 hV.2.2.1).le

/-- Acemoglu, Proposition 14.13, proof, MS p. 551: if `v₀ > 0` then `z₀ > z₋₁`. -/
theorem proposition_14_13_neck_strict {lam ρ κ ω : ℝ} {G G' : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hρ : 0 < ρ) (hω : 0 < ω)
    (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hv : 0 < v 0) : zm1 < z 0 := by
  have hNo : ∀ x, stepByStep_neckObj ω G v vm1 (z 0) x =
      z 0 * (vm1 - v 0) + x * (v 1 - v 0) - ω * G x :=
    fun x => by unfold stepByStep_neckObj; ring
  have hFo : ∀ x, stepByStep_followerObj ω κ G v vm1 x =
      κ * (v 0 - vm1) + x * (v 0 - vm1) - ω * G x :=
    fun x => by unfold stepByStep_followerObj; ring
  have hz0 := hV.2.2.1.1
  have he := hV.2.1
  rw [stepByStep_neckObj] at he
  have hz0p : 0 < z 0 := by
    rcases eq_or_lt_of_le hz0 with h0 | h0
    · rw [← h0, hG0] at he; nlinarith
    · exact h0
  have hcmp : v 0 - vm1 < v 1 - v 0 := by
    have := mul_nonneg hω.le (hGnn _ hz0)
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hz0]
  have hle := stepByStep_policy_mono hFo hNo hV.2.2.2.2 hV.2.2.1 hcmp
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have h1 := equation_14_97 hNo hV.2.2.1 hz0p (hGd _ hz0p)
    have h2 := equation_14_97 hFo hV.2.2.2.2 (h ▸ hz0p) (hGd _ (h ▸ hz0p))
    rw [h] at h2
    linarith

/-- Acemoglu, Exercise 14.30 (Proposition 14.13, `z₀* > z₁*`), MS pp. 551, 561, corrected:
`z₁ ≤ z₀` always, and `z₁ < z₀` whenever `z₀ > 0`. (When `z₀ = 0`, also `z₁ = 0`; see
`exercise_14_30_printed_false`.) The proof compares the neck-and-neck equation (14.95) with the
leader equations at `n = 1, 2`, as the hint suggests. -/
theorem exercise_14_30 {lam ρ κ ω : ℝ} {G G' : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) :
    z 1 ≤ z 0 ∧ (0 < z 0 → z 1 < z 0) := by
  obtain ⟨-, -, hfv, -, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have hD21 := stepByStep_increments_decreasing hlam hρ hκ hω.le hG0 hGnn hV hbdd le_rfl
  have hz0 := hV.2.2.1.1
  have hzm1 := hV.2.2.2.2.1
  -- `D₁ < D₀`
  have hD10 : v 2 - v 1 < v 1 - v 0 := by
    have ia := (hV.1 1 le_rfl).2.2 (z 0) hz0
    rw [← (hV.1 1 le_rfl).1] at ia
    have eb := hV.2.1
    have ec := (hV.1 2 (by norm_num)).1
    have id := (hV.1 1 le_rfl).2.2 (z 2) (hV.1 2 (by norm_num)).2.1
    rw [← (hV.1 1 le_rfl).1] at id
    have hp := stepByStep_profit_second lam 0
    rw [stepByStep_profit_zero, pow_zero, inv_one, one_mul] at hp
    have hk : 0 < (1 - lam⁻¹) ^ 2 := pow_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)) 2
    simp only [stepByStep_leaderObj, stepByStep_neckObj] at ia eb ec id
    have hz2 := (hV.1 2 (by norm_num)).2.1
    by_contra hc
    push Not at hc
    have hnp : z 2 * ((v 3 - v 2) - (v 2 - v 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hz2 (by linarith)
    have hnn : 0 ≤ (ρ + (zm1 + κ) + z 0) * ((v 2 - v 1) - (v 1 - v 0)) :=
      mul_nonneg (by linarith) (by linarith)
    have hvm : z 0 * (vm1 - v 0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz0 (by linarith)
    nlinarith
  have hL : ∀ x, stepByStep_leaderObj lam ω (zm1 + κ) G v 1 x =
      (stepByStep_profit lam 1 + (zm1 + κ) * (v 0 - v 1)) + x * (v (1 + 1) - v 1) - ω * G x :=
    fun x => by unfold stepByStep_leaderObj; ring
  have hNo : ∀ x, stepByStep_neckObj ω G v vm1 (z 0) x =
      z 0 * (vm1 - v 0) + x * (v 1 - v 0) - ω * G x :=
    fun x => by unfold stepByStep_neckObj; ring
  have hle := stepByStep_policy_mono hL hNo (hV.1 1 le_rfl).2 hV.2.2.1 hD10
  refine ⟨hle, fun hpos => ?_⟩
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have h1 := equation_14_97 hNo hV.2.2.1 hpos (hGd _ hpos)
    have h2 := equation_14_97 hL (hV.1 1 le_rfl).2 (h ▸ hpos) (hGd _ (h ▸ hpos))
    rw [h] at h2
    norm_num at h2
    linarith

/-! ### The stationary distribution of the technology gap (14.100)–(14.102) -/

/-- Acemoglu (14.100)–(14.101), MS p. 547: `μ` is a distribution over gaps `n ≤ N` (finite support,
cf. Proposition 14.12) balancing exit and entry for every state `n ≥ 1`. -/
def stepByStep_IsStationaryDist (κ zm1 : ℝ) (z : ℕ → ℝ) (N : ℕ) (μ : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ μ n) ∧ (∀ n, N < n → μ n = 0) ∧ ∑ n ∈ range (N + 1), μ n = 1 ∧
  (∀ n, 1 ≤ n → (z (n + 1) + zm1 + κ) * μ (n + 1) = z n * μ n) ∧
  (z 1 + zm1 + κ) * μ 1 = 2 * z 0 * μ 0

/-- Acemoglu (14.102), MS p. 547, corrected: exit from the neck-and-neck state equals entry from
all states `n ≥ 1`, `2z₀μ₀ = (1 − μ₀)(z₋₁ + κ)`; it follows from (14.100)–(14.101). -/
theorem equation_14_102 {κ zm1 : ℝ} {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ}
    (hμ : stepByStep_IsStationaryDist κ zm1 z N μ) :
    2 * z 0 * μ 0 = (1 - μ 0) * (zm1 + κ) := by
  obtain ⟨-, hsupp, hsum, h100, h101⟩ := hμ
  have hpart : ∀ k, 1 ≤ k →
      (zm1 + κ) * ∑ m ∈ Ico 1 (k + 1), μ m + z k * μ k = 2 * z 0 * μ 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp; linarith
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      have := h100 k hk
      linarith
  have h := hpart (N + 1) (by omega)
  rw [hsupp (N + 1) (by omega), mul_zero, add_zero] at h
  have hs : ∑ m ∈ Ico 1 (N + 1 + 1), μ m = 1 - μ 0 := by
    have h1 : ∑ m ∈ range (N + 1 + 1), μ m = μ 0 + ∑ m ∈ Ico 1 (N + 1 + 1), μ m := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [Finset.sum_range_succ, hsum, hsupp (N + 1) (by omega)] at h1
    linarith
  rw [hs] at h
  linarith

/-- Acemoglu (14.102), MS p. 547, as printed (`2z₀μ₀ = z₋₁ + κ`) is false: together with
(14.100)–(14.101) it has no solution when `z₋₁ + κ > 0`. -/
theorem equation_14_102_printed_false {κ zm1 : ℝ} {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ}
    (hc : 0 < zm1 + κ) :
    ¬ (stepByStep_IsStationaryDist κ zm1 z N μ ∧ 2 * z 0 * μ 0 = zm1 + κ) := by
  rintro ⟨hμ, hp⟩
  have h := equation_14_102 hμ
  have hμ0 : μ 0 = 0 := by nlinarith
  rw [hμ0, mul_zero] at hp
  linarith

/-- The unnormalised solution of (14.100)–(14.101) with `μ₀ = 1`:
`m₁ = 2z₀/(z₁ + c)`, `mₙ₊₁ = zₙmₙ/(zₙ₊₁ + c)`. -/
noncomputable def stepByStep_unnormDist (c : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * z 0 / (z 1 + c)
  | (n + 2) => z (n + 1) * stepByStep_unnormDist c z (n + 1) / (z (n + 2) + c)

theorem stepByStep_unnormDist_nonneg {c : ℝ} {z : ℕ → ℝ} (hc : 0 < c) (hz : ∀ n, 0 ≤ z n)
    (n : ℕ) : 0 ≤ stepByStep_unnormDist c z n := by
  have : ∀ n, 0 ≤ stepByStep_unnormDist c z n ∧ 0 ≤ stepByStep_unnormDist c z (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [stepByStep_unnormDist], ?_⟩
      simp only [stepByStep_unnormDist]
      exact div_nonneg (mul_nonneg zero_le_two (hz 0)) (add_nonneg (hz 1) hc.le)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      simp only [stepByStep_unnormDist]
      exact div_nonneg (mul_nonneg (hz _) ih.2) (add_nonneg (hz _) hc.le)
  exact (this n).1

/-- Programme decision 6 (ii): for given R&D policies (`z ≥ 0`, `c = z₋₁ + κ > 0`) with
`z_N = 0` for some `N ≥ 1` (Proposition 14.12), the stationary distribution of the technology gap
exists and is unique: `μₙ = mₙ / ∑_{k ≤ N} m_k` with `m = stepByStep_unnormDist`. -/
theorem stepByStep_stationaryDist_existsUnique {κ zm1 : ℝ} {z : ℕ → ℝ} {N : ℕ}
    (hc : 0 < zm1 + κ) (hz : ∀ n, 0 ≤ z n) (hN : 1 ≤ N) (hzN : z N = 0) :
    ∃! μ, stepByStep_IsStationaryDist κ zm1 z N μ := by
  set c := zm1 + κ with hcdef
  set m := stepByStep_unnormDist c z with hmdef
  have hm0 : m 0 = 1 := rfl
  have hm1 : m 1 = 2 * z 0 / (z 1 + c) := rfl
  have hm2 : ∀ n, m (n + 2) = z (n + 1) * m (n + 1) / (z (n + 2) + c) := fun _ => rfl
  have hmnn := stepByStep_unnormDist_nonneg hc hz
  have hden : ∀ n, 0 < z n + c := fun n => add_pos_of_nonneg_of_pos (hz n) hc
  -- support
  have hsupp : ∀ n, N < n → m n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [hm2, hzN, zero_mul, zero_div]
    | succ n hn ih =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hm2, ih, mul_zero, zero_div]
  set S := ∑ n ∈ range (N + 1), m n with hSdef
  have hS : 0 < S := by
    have := Finset.single_le_sum (fun n _ => hmnn n) (Finset.mem_range.2 (Nat.succ_pos N))
    rw [← hSdef] at this
    have h1 : m 0 = 1 := hm0
    linarith
  -- recursion for any solution
  have hrec : ∀ μ, stepByStep_IsStationaryDist κ zm1 z N μ → ∀ n, μ n = μ 0 * m n := by
    intro μ ⟨_, _, _, h100, h101⟩
    have : ∀ n, μ n = μ 0 * m n ∧ μ (n + 1) = μ 0 * m (n + 1) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by rw [hm0, mul_one], ?_⟩
        change μ 1 = μ 0 * m 1
        rw [hm1]
        have hd := hden 1
        have h' : (z 1 + c) * μ 1 = 2 * z 0 * μ 0 := by rw [hcdef]; linarith
        rw [mul_div_assoc', eq_div_iff hd.ne']
        linarith
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        change μ (n + 2) = μ 0 * m (n + 2)
        rw [hm2]
        have h := h100 (n + 1) (by omega)
        have hd := hden (n + 2)
        have h' : (z (n + 2) + c) * μ (n + 2) = z (n + 1) * (μ 0 * m (n + 1)) := by
          rw [← ih.2, hcdef]; linarith
        rw [mul_div_assoc', eq_div_iff hd.ne']
        linarith
    exact fun n => (this n).1
  refine ⟨fun n => m n / S, ⟨fun n => div_nonneg (hmnn n) hS.le, fun n hn => ?_, ?_, ?_, ?_⟩,
    fun μ hμ => ?_⟩
  · simp [hsupp n hn]
  · rw [← Finset.sum_div, ← hSdef, div_self hS.ne']
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only
    rw [show k + 1 + 1 = k + 2 from rfl, hm2]
    have hd := hden (k + 2)
    field_simp
    ring
  · simp only
    rw [hm1, hm0]
    have hd := hden 1
    field_simp
    ring
  · funext n
    have h := hrec μ hμ n
    have hsum := hμ.2.2.1
    rw [Finset.sum_congr rfl (fun k _ => hrec μ hμ k), ← Finset.mul_sum, ← hSdef] at hsum
    rw [h, eq_div_iff hS.ne']
    calc μ 0 * m n * S = m n * (μ 0 * S) := by ring
      _ = m n := by rw [hsum, mul_one]

/-! ### Labour market, growth and Definition 14.1 -/

/-- R&D labour (14.87), MS p. 545: `2G(z₀)` in neck-and-neck industries, `G(zₙ) + G(z₋₁)`
otherwise. -/
noncomputable def stepByStep_rdLabour (G : ℝ → ℝ) (z : ℕ → ℝ) (zm1 : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 2 * G (z 0) else G (z n) + G zm1

/-- Acemoglu (14.103), MS p. 548: labour market clearing with `ω > 0` (so with equality). -/
def stepByStep_LabourClears (lam ω : ℝ) (G : ℝ → ℝ) (z : ℕ → ℝ) (zm1 : ℝ) (N : ℕ) (μ : ℕ → ℝ) :
    Prop :=
  0 < ω ∧ ∑ n ∈ range (N + 1), μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) = 1

/-- Acemoglu (14.104), MS p. 548: the steady-state growth rate
`g = ln lam · (2μ₀z₀ + ∑_{n≥1} μₙzₙ)` (innovation rate times log step size). -/
noncomputable def stepByStep_growthRate (lam : ℝ) (z : ℕ → ℝ) (N : ℕ) (μ : ℕ → ℝ) : ℝ :=
  log lam * (2 * μ 0 * z 0 + ∑ n ∈ Ico 1 (N + 1), μ n * z n)

/-- Acemoglu, Proposition 14.10, MS p. 548: with `Y = w/ω` and `w = Q·lam^{−∑nμₙ}` (14.91), a
constant labour share and a constant gap distribution, output grows at the growth rate of `Q`;
in particular at the rate (14.104) when `ln Q` increases at the mean-field innovation rate. -/
theorem proposition_14_10 {Q Y : ℝ → ℝ} {lam S ω g t : ℝ} (hlam : 0 < lam) (hω : 0 < ω)
    (hQ : ∀ s, 0 < Q s) (hY : ∀ s, Y s = Q s * lam ^ (-S) / ω)
    (hg : HasDerivAt (fun s => log (Q s)) g t) : HasDerivAt (fun s => log (Y s)) g t := by
  have hK : 0 < lam ^ (-S) / ω := div_pos (rpow_pos_of_pos hlam _) hω
  have hfun : (fun s => log (Y s)) = fun s => log (Q s) + log (lam ^ (-S) / ω) := by
    funext s
    rw [hY s, mul_div_assoc, log_mul (hQ s).ne' hK.ne']
  rw [hfun]
  exact hg.add_const _

/-- The growth rate (14.104) is nonnegative for `lam ≥ 1`, `z, μ ≥ 0`. -/
theorem stepByStep_growthRate_nonneg {lam : ℝ} {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ}
    (hlam : 1 ≤ lam) (hz : ∀ n, 0 ≤ z n) (hμ : ∀ n, 0 ≤ μ n) :
    0 ≤ stepByStep_growthRate lam z N μ :=
  mul_nonneg (log_nonneg hlam) (add_nonneg (by have := hz 0; have := hμ 0; positivity)
    (Finset.sum_nonneg fun n _ => mul_nonneg (hμ n) (hz n)))

/-- Acemoglu, Definition 14.1, MS p. 549: a steady-state (Markov perfect) equilibrium
`⟨μ*, v, z*, ω*, g*⟩`: stationary gap distribution (14.100)–(14.101) (with finite support `N`, cf.
Proposition 14.12; (14.102) corrected is then implied, `equation_14_102`), bounded values solving
(14.94)–(14.96) with the maximising policies (14.97)–(14.99), labour market clearing (14.103) and
growth (14.104). -/
def definition_14_1 (lam ρ κ : ℝ) (G : ℝ → ℝ) (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ)
    (zm1 ω g : ℝ) : Prop :=
  stepByStep_IsStationaryDist κ zm1 z N μ ∧ stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1 ∧
  BddAbove (range v) ∧ stepByStep_LabourClears lam ω G z zm1 N μ ∧
  g = stepByStep_growthRate lam z N μ

/-- Existence of a steady-state equilibrium (Acemoglu, MS p. 552, citing Acemoglu–Akcigit, 2006):
deferred (programme decision 6 (iii)); it enters only as this hypothesis, with the solved instances
`stepByStep_instance_positive` and `stepByStep_instance_zero`. -/
def stepByStep_SteadyStateExists (lam ρ κ : ℝ) (G : ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
    definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω g

/-! ### Solved instances -/

/-- The R&D cost function of the positive instance, `G(z) = (65/32)z + (75/16)z²`. -/
noncomputable def stepByStep_instG (x : ℝ) : ℝ := 65 / 32 * x + 75 / 16 * x ^ 2

/-- Policies of the positive instance: `z₀ = 1/10`, `zₙ = 0` for `n ≥ 1`. -/
noncomputable def stepByStep_instZ (n : ℕ) : ℝ := if n = 0 then 1 / 10 else 0

/-- Gap distribution of the positive instance: `μ₀ = 1/3`, `μ₁ = 2/3`. -/
noncomputable def stepByStep_instMu (n : ℕ) : ℝ :=
  if n = 0 then 1 / 3 else if n = 1 then 2 / 3 else 0

/-- Values of the positive instance: `v₀ = 1/4`, `vₙ = 41/8 − 5·2^{−n}` for `n ≥ 1`. -/
noncomputable def stepByStep_instV (n : ℕ) : ℝ :=
  if n = 0 then 1 / 4 else 41 / 8 - 5 * ((2 : ℝ) ^ n)⁻¹

theorem stepByStep_instZ_pos {n : ℕ} (hn : 1 ≤ n) : stepByStep_instZ n = 0 := by
  simp [stepByStep_instZ, show n ≠ 0 by omega]

theorem stepByStep_instV_pos {n : ℕ} (hn : 1 ≤ n) :
    stepByStep_instV n = 41 / 8 - 5 * ((2 : ℝ) ^ n)⁻¹ := by
  simp [stepByStep_instV, show n ≠ 0 by omega]

theorem stepByStep_instMu_ge {n : ℕ} (hn : 2 ≤ n) : stepByStep_instMu n = 0 := by
  simp [stepByStep_instMu, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- A solved steady-state equilibrium with positive growth (`n* = 1`): `lam = 2`, `ρ = κ = 1/10`,
`G(z) = (65/32)z + (75/16)z²`; `ω = 4/5`, `z₀ = 1/10`, `zₙ = 0` (`n ≥ 1`), `z₋₁ = 0`,
`v₀ = 1/4`, `v₋₁ = 1/8`, `vₙ = 41/8 − 5·2^{−n}` (`n ≥ 1`), `μ₀ = 1/3`, `μ₁ = 2/3`,
`g = (log 2)/15`. -/
theorem stepByStep_instance_positive :
    definition_14_1 2 (1 / 10) (1 / 10) stepByStep_instG 1 stepByStep_instMu stepByStep_instV
      (1 / 8) stepByStep_instZ 0 (4 / 5) (log 2 / 15) := by
  have ht : ∀ n : ℕ, 1 ≤ n → ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 2 := by
    intro n hn
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 2 : ℝ)⁻¹ = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hsucc : ∀ n : ℕ, ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ / 2 := by
    intro n; rw [pow_succ, mul_inv]; ring
  have htp : ∀ n : ℕ, 0 < ((2 : ℝ) ^ n)⁻¹ := fun n => by positivity
  have hz0 : stepByStep_instZ 0 = 1 / 10 := by simp [stepByStep_instZ]
  have hv0 : stepByStep_instV 0 = 1 / 4 := by simp [stepByStep_instV]
  have hv1 : stepByStep_instV 1 = 21 / 8 := by
    rw [stepByStep_instV_pos le_rfl]; norm_num
  have hμ0 : stepByStep_instMu 0 = 1 / 3 := by simp [stepByStep_instMu]
  have hμ1 : stepByStep_instMu 1 = 2 / 3 := by simp [stepByStep_instMu]
  refine ⟨⟨fun n => ?_, fun n hn => stepByStep_instMu_ge (by omega), ?_, fun n hn => ?_, ?_⟩,
    ⟨fun n hn => ⟨?_, ?_, fun x hx => ?_⟩, ?_, ⟨by rw [hz0]; norm_num, fun x hx => ?_⟩, ?_,
      ⟨le_rfl, fun x hx => ?_⟩⟩, ⟨41 / 8, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · unfold stepByStep_instMu; split_ifs <;> norm_num
  · simp [Finset.sum_range_succ, hμ0, hμ1]; norm_num
  · rw [stepByStep_instMu_ge (by omega), stepByStep_instZ_pos hn]; ring
  · rw [hμ0, hμ1, hz0, stepByStep_instZ_pos le_rfl]; norm_num
  · simp only [stepByStep_leaderObj, stepByStep_profit, stepByStep_instG]
    rw [stepByStep_instZ_pos hn, stepByStep_instV_pos hn, stepByStep_instV_pos (by omega), hv0]
    ring
  · rw [stepByStep_instZ_pos hn]
  · simp only [stepByStep_leaderObj, stepByStep_profit, stepByStep_instG]
    rw [stepByStep_instZ_pos hn, stepByStep_instV_pos hn, stepByStep_instV_pos (by omega), hv0,
      hsucc]
    have := ht n hn
    nlinarith [sq_nonneg x, htp n, mul_nonneg hx (htp n).le]
  · simp only [stepByStep_neckObj, stepByStep_instG]
    rw [hz0, hv0, hv1]; norm_num
  · simp only [stepByStep_neckObj, stepByStep_instG]
    rw [hz0, hv0, hv1]
    nlinarith [sq_nonneg (x - 1 / 10)]
  · simp only [stepByStep_followerObj, stepByStep_instG]
    rw [hv0]; norm_num
  · simp only [stepByStep_followerObj, stepByStep_instG]
    rw [hv0]
    nlinarith [sq_nonneg x]
  · rintro y ⟨n, rfl⟩
    unfold stepByStep_instV
    split_ifs
    · norm_num
    · have := htp n; linarith
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, stepByStep_rdLabour,
      stepByStep_instG]
    rw [hμ0, hμ1, hz0, stepByStep_instZ_pos le_rfl]; norm_num
  · simp only [stepByStep_growthRate]
    rw [hμ0, hz0]
    simp only [Finset.Ico_self, Finset.sum_empty, show (1 + 1 : ℕ) = 2 from rfl,
      Finset.sum_Ico_succ_top (le_refl 1)]
    rw [hμ1, stepByStep_instZ_pos le_rfl]
    ring

/-- Gap distribution of the zero instance: all industries neck and neck. -/
noncomputable def stepByStep_instZeroMu (n : ℕ) : ℝ := if n = 0 then 1 else 0

/-- A solved steady-state equilibrium with no R&D and zero growth: `lam = 2`, `ρ = κ = 1`,
`G(z) = z + z²`, `ω = 1`, `z ≡ 0`, `z₋₁ = 0`, `vₙ = (1 − 2^{−n})/2`, `v₋₁ = 0`, all industries
neck and neck. -/
theorem stepByStep_instance_zero :
    definition_14_1 2 1 1 (fun x => x + x ^ 2) 0 stepByStep_instZeroMu
      (fun n => (1 - ((2 : ℝ) ^ n)⁻¹) / 2) 0 (fun _ => 0) 0 1 0 := by
  have ht : ∀ n : ℕ, ((2 : ℝ) ^ n)⁻¹ ≤ 1 := fun n => inv_le_one_of_one_le₀ (one_le_pow₀
    (by norm_num))
  have hsucc : ∀ n : ℕ, ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ / 2 := by
    intro n; rw [pow_succ, mul_inv]; ring
  have htp : ∀ n : ℕ, 0 < ((2 : ℝ) ^ n)⁻¹ := fun n => by positivity
  have hμ0 : stepByStep_instZeroMu 0 = 1 := by simp [stepByStep_instZeroMu]
  have hμn : ∀ n, 0 < n → stepByStep_instZeroMu n = 0 := fun n hn => by
    simp [stepByStep_instZeroMu, show n ≠ 0 by omega]
  refine ⟨⟨fun n => ?_, fun n hn => hμn n hn, ?_, fun n hn => ?_, ?_⟩,
    ⟨fun n hn => ⟨?_, le_rfl, fun x hx => ?_⟩, ?_, ⟨le_rfl, fun x hx => ?_⟩, ?_,
      ⟨le_rfl, fun x hx => ?_⟩⟩, ⟨1 / 2, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · unfold stepByStep_instZeroMu; split_ifs <;> norm_num
  · simp [hμ0]
  · rw [hμn (n + 1) (by omega)]; ring
  · rw [hμn 1 (by omega)]; ring
  · simp only [stepByStep_leaderObj, stepByStep_profit]; ring
  · simp only [stepByStep_leaderObj, stepByStep_profit]
    rw [hsucc]
    nlinarith [sq_nonneg x, ht n, mul_nonneg hx (htp n).le]
  · simp [stepByStep_neckObj]
  · simp [stepByStep_neckObj]; nlinarith [sq_nonneg x]
  · simp [stepByStep_followerObj]
  · simp [stepByStep_followerObj]; nlinarith [sq_nonneg x]
  · rintro y ⟨n, rfl⟩
    have := htp n
    change (1 - ((2 : ℝ) ^ n)⁻¹) / 2 ≤ 1 / 2
    linarith
  · simp [stepByStep_rdLabour, hμ0]
  · simp [stepByStep_growthRate]

/-- Programme decision 6 (iii): the existence hypothesis has a solved instance with positive
growth. -/
theorem stepByStep_existence_instance : stepByStep_SteadyStateExists 2 (1 / 10) (1 / 10)
    stepByStep_instG :=
  ⟨_, _, _, _, _, _, _, _, stepByStep_instance_positive⟩

/-- The positive instance has strictly positive growth `log 2/15`. -/
theorem stepByStep_instance_positive_growth : 0 < log 2 / 15 := by
  have := log_pos (by norm_num : (1 : ℝ) < 2); positivity

/-- Acemoglu, Proposition 14.13 / Exercise 14.30, MS pp. 550, 561: "`z₀* > z₁*`" is false as
stated: in the no-R&D steady state `stepByStep_instance_zero`, `z₀ = z₁ = 0`. -/
theorem exercise_14_30_printed_false :
    ¬ ∀ (lam ρ κ : ℝ) (G : ℝ → ℝ) (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
      definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω g → z 1 < z 0 := fun h =>
  lt_irrefl (0 : ℝ) (h _ _ _ _ _ _ _ _ _ _ _ _ stepByStep_instance_zero)

/-! ### Exercise 14.31 -/

/-- Acemoglu, Exercise 14.31, MS p. 561: the printed hypothesis `G′(0) < (1 − lam)/ρ` is
impossible, since `G′(0) > 0 > (1 − lam)/ρ` (the intended bound uses `1 − lam⁻¹`). -/
theorem exercise_14_31_printed_false {lam ρ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (Gd0 : ℝ) :
    ¬ (0 < Gd0 ∧ Gd0 < (1 - lam) / ρ) := by
  rintro ⟨h1, h2⟩
  have : (1 - lam) / ρ < 0 := div_neg_of_neg_of_pos (by linarith) hρ
  linarith

/-- Acemoglu, Exercise 14.31(1), MS p. 561: with `κ = 0` and no follower R&D (`z₋₁ = 0`, which the
exercise's corrected conditions are meant to ensure), every stationary gap distribution has
zero growth: no industry ever returns to neck and neck, and all mass sits where `zₙμₙ = 0`. -/
theorem exercise_14_31_1 {lam : ℝ} {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ}
    (hμ : stepByStep_IsStationaryDist 0 0 z N μ) : stepByStep_growthRate lam z N μ = 0 := by
  have h102 := equation_14_102 hμ
  simp only [add_zero, mul_zero] at h102
  obtain ⟨-, -, -, h100, h101⟩ := hμ
  simp only [add_zero] at h100 h101
  have hz : ∀ n, 1 ≤ n → z n * μ n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih => rw [h100 n hn, ih]
  unfold stepByStep_growthRate
  rw [Finset.sum_eq_zero (fun n hn => by
    rw [mul_comm]; exact hz n (Finset.mem_Ico.1 hn).1)]
  have : 2 * μ 0 * z 0 = 0 := by linarith
  rw [this]; ring

/-- Non-vacuity for `exercise_14_31_1`: with `κ = 0`, `z ≡ 0` the point mass at the neck-and-neck
state is stationary. -/
theorem exercise_14_31_1_instance :
    stepByStep_IsStationaryDist 0 0 (fun _ => 0) 0 stepByStep_instZeroMu := by
  refine ⟨fun n => ?_, fun n hn => ?_, by simp [stepByStep_instZeroMu], fun n hn => ?_, by simp⟩
  · unfold stepByStep_instZeroMu; split_ifs <;> norm_num
  · simp [stepByStep_instZeroMu, show n ≠ 0 by omega]
  · simp

/-- Acemoglu, Exercise 14.31(2), MS p. 561: with `κ > 0`, any stationary distribution has a
positive share of neck-and-neck industries, and hence positive growth whenever neck-and-neck
firms do R&D (`z₀ > 0`). -/
theorem exercise_14_31_2 {lam κ zm1 : ℝ} {z : ℕ → ℝ} {N : ℕ} {μ : ℕ → ℝ} (hlam : 1 < lam)
    (hκ : 0 < κ) (hzm1 : 0 ≤ zm1) (hz : ∀ n, 0 ≤ z n) (hz0 : 0 < z 0)
    (hμ : stepByStep_IsStationaryDist κ zm1 z N μ) :
    0 < μ 0 ∧ 0 < stepByStep_growthRate lam z N μ := by
  have h102 := equation_14_102 hμ
  have hμ0 : 0 < μ 0 := by
    rcases eq_or_lt_of_le (hμ.1 0) with h | h
    · rw [← h] at h102; nlinarith
    · exact h
  refine ⟨hμ0, mul_pos (log_pos hlam) ?_⟩
  have hs : 0 ≤ ∑ n ∈ Ico 1 (N + 1), μ n * z n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hμ.1 n) (hz n)
  have : 0 < 2 * μ 0 * z 0 := by positivity
  linarith

/-! ### Exercise 14.33(2)(a) -/

/-- Acemoglu, Exercise 14.33(2)(a), MS p. 562: with demand `Q = A − P` and `A > 2 max{c̄₁, c̄₂}`,
the low-cost duopolist's monopoly price `(A + c₁)/2` exceeds the rival's cost `c₂`, so it prices
at `c₂` (limit pricing, as in `exercise_14_27`) and earns `(c₂ − c₁)(A − c₂)`. -/
theorem exercise_14_33_2a_limit {A c₁ c₂ cb : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ cb) (hA : 2 * cb < A) :
    c₂ < (A + c₁) / 2 := by linarith

/-- Acemoglu, Exercise 14.33(2)(a), MS p. 562, symmetric case `c̄₁ = c̄₂ = c̄`: firm 1's expected
profit `E[(c₂ − c₁)(A − c₂)·1{c₁ < c₂}]` with independent uniform costs on `[0, c̄]` is
`Ac̄/6 − c̄²/8`. -/
theorem exercise_14_33_2a_expected {A cb : ℝ} (hcb : 0 < cb) :
    (∫ c₂ in (0 : ℝ)..cb, ∫ c₁ in (0 : ℝ)..c₂, (c₂ - c₁) * (A - c₂)) / cb ^ 2 =
      A * cb / 6 - cb ^ 2 / 8 := by
  have inner : ∀ c₂ : ℝ,
      ∫ c₁ in (0 : ℝ)..c₂, (c₂ - c₁) * (A - c₂) = A / 2 * c₂ ^ 2 - c₂ ^ 3 / 2 := by
    intro c₂
    have e : (fun c₁ : ℝ => (c₂ - c₁) * (A - c₂)) = fun c₁ => c₂ * (A - c₂) - (A - c₂) * c₁ := by
      funext c₁; ring
    rw [e, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun c₁ : ℝ => (A - c₂) * c₁).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, smul_eq_mul]
    ring
  simp only [inner]
  have e2 : (fun c₂ : ℝ => A / 2 * c₂ ^ 2 - c₂ ^ 3 / 2) =
      fun c₂ => A / 2 * c₂ ^ 2 - (1 / 2) * c₂ ^ 3 := by funext c₂; ring
  rw [e2, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun c₂ : ℝ => A / 2 * c₂ ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun c₂ : ℝ => 1 / 2 * c₂ ^ 3).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  field_simp
  ring

end StepByStep

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Existence of a steady-state equilibrium with step-by-step innovation (Acemoglu, §14.4)

Acemoglu, *Introduction to Modern Economic Growth*, §14.4.3, MS p. 552: "it can be proved that a
steady state equilibrium exists" (citing Acemoglu and Akcigit, 2006). We prove it:
`stepByStep_steadyStateExists_holds` gives `stepByStep_SteadyStateExists lam ρ κ G` (a
steady-state equilibrium in the sense of `definition_14_1`, with finite support of the gap
distribution) for every `lam > 1`, `ρ > 0`, `κ > 0` and every R&D cost `G` that is convex and
continuous on `[0, ∞)`, with `G(0) = 0`, `G(z) ≥ γz` for some `γ > 0` (from `G′(0) = γ > 0`
and convexity) and superlinear (`G(z)/z` unbounded, e.g. `G′(z) → ∞`).

The proof applies Kakutani's theorem (`LeanEconomics.FixedPoint.kakutani`) to a finite-dimensional
system. With `lo` a lower bound for the labour share, a gap `N + 1` beyond which no leader does
R&D is fixed in advance (`lam^{−(N+1)} < loγρ`, as in Proposition 14.12), and the values of
leaders more than `N` steps ahead are given in closed form, `vₙ = (πₙ + cv₀)/(ρ + c)`. The
unknowns are `(v₀, …, v_N; z₀, …, z_N; v₋₁; z₋₁; ω)` in a box `K`; the correspondence `F`
updates the values by solving each Bellman equation for its own state given the policies, picks
policies maximising `z min(Δv, 1/ρ) − ωG(z)` over `[0, Z̄]`, and updates `ω` by the labour
market (`ω′ = clamp(ω · labour demand)`), the gap distribution being the explicit stationary law
`stepByStep_unnormDist`. Then:

* `stepByStepEx_values_bounds`: at a fixed point all values lie in `[0, 1/ρ]`, so the clipping
  of `Δv` at `1/ρ` is inactive;
* `stepByStepEx_isMax_extend`: a maximiser over `[0, Z̄]` is a maximiser over `[0, ∞)` (choice
  of `Z̄` and concavity);
* the tail leaders (`n > N`) optimally choose `zₙ = 0`; the labour market clears (the clamp is
  inactive by the bounds `stepByStepEx_ld_lt_hi` and `stepByStepEx_ld_gt`);
* `stepByStepEx_stationary`: the explicit stationary distribution.

Main results: `stepByStep_steadyStateExists_holds` and `stepByStep_steadyStateExists_quadratic`
(for `G(z) = az + bz²`, `a, b > 0`). No theorem of the project takes
`stepByStep_SteadyStateExists` as a hypothesis, so no `_unconditional` corollaries are needed.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set Finset

section StepByStepExistence

/-! ### The finite-dimensional system -/

/-- The unknowns `(v₀, …, v_N; z₀, …, z_N; v₋₁; z₋₁; ω)`. -/
abbrev stepByStepEx_E (N : ℕ) : Type := (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) × ℝ × ℝ × ℝ

/-- The catch-up rate `c = z₋₁ + κ` (with `z₋₁` replaced by `max z₋₁ 0`). -/
noncomputable def stepByStepEx_c (κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) : ℝ :=
  max x.2.2.2.1 0 + κ

/-- The R&D cost extended to the whole line by `G(max w 0)`. -/
noncomputable def stepByStepEx_Gc (G : ℝ → ℝ) (w : ℝ) : ℝ := G (max w 0)

/-- The values `vₙ`: unknowns for `n ≤ N`, the no-R&D closed form `(πₙ + cv₀)/(ρ + c)` for
`n > N`. -/
noncomputable def stepByStepEx_v (lam ρ κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : ℝ :=
  if h : n < N + 1 then x.1 ⟨n, h⟩ else
    (stepByStep_profit lam n + stepByStepEx_c κ x * x.1 0) / (ρ + stepByStepEx_c κ x)

/-- The policies `zₙ`: unknowns for `n ≤ N` (as `max zₙ 0`), zero for `n > N`. -/
noncomputable def stepByStepEx_z {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : ℝ :=
  if h : n < N + 1 then max (x.2.1 ⟨n, h⟩) 0 else 0

/-- The value update: each Bellman equation (14.94)–(14.95) solved for the value of its own
state, given the policies and the other values. -/
noncomputable def stepByStepEx_Tv (lam ρ κ : ℝ) (G : ℝ → ℝ) {N : ℕ} (x : stepByStepEx_E N) :
    Fin (N + 1) → ℝ := fun i =>
  if i.val = 0 then
    (-(x.2.2.2.2 * stepByStepEx_Gc G (stepByStepEx_z x 0)) +
      stepByStepEx_z x 0 * stepByStepEx_v lam ρ κ x 1 + stepByStepEx_z x 0 * x.2.2.1) /
      (ρ + 2 * stepByStepEx_z x 0)
  else
    (stepByStep_profit lam i.val - x.2.2.2.2 * stepByStepEx_Gc G (stepByStepEx_z x i.val) +
      stepByStepEx_z x i.val * stepByStepEx_v lam ρ κ x (i.val + 1) +
      stepByStepEx_c κ x * stepByStepEx_v lam ρ κ x 0) /
      (ρ + stepByStepEx_z x i.val + stepByStepEx_c κ x)

/-- The follower's value update from (14.96). -/
noncomputable def stepByStepEx_Tvm1 (lam ρ κ : ℝ) (G : ℝ → ℝ) {N : ℕ} (x : stepByStepEx_E N) :
    ℝ :=
  (-(x.2.2.2.2 * stepByStepEx_Gc G x.2.2.2.1) + stepByStepEx_c κ x * stepByStepEx_v lam ρ κ x 0) /
    (ρ + stepByStepEx_c κ x)

/-- The R&D objective with the value increment clipped at `1/ρ`: `w min(Δ, 1/ρ) − ωG(w)`. -/
noncomputable def stepByStepEx_obj (ρ : ℝ) (G : ℝ → ℝ) {N : ℕ} (x : stepByStepEx_E N)
    (Δ w : ℝ) : ℝ :=
  w * min Δ (1 / ρ) - x.2.2.2.2 * stepByStepEx_Gc G w

/-- The value increment `vₙ₊₁ − vₙ`. -/
noncomputable def stepByStepEx_d (lam ρ κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : ℝ :=
  stepByStepEx_v lam ρ κ x (n + 1) - stepByStepEx_v lam ρ κ x n

/-- The unnormalised stationary gap distribution of the policies of `x`. -/
noncomputable def stepByStepEx_m (κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : ℝ :=
  stepByStep_unnormDist (stepByStepEx_c κ x) (stepByStepEx_z x) n

/-- The stationary gap distribution of the policies of `x` (support `{0, …, N + 1}`). -/
noncomputable def stepByStepEx_mu (κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : ℝ :=
  stepByStepEx_m κ x n / ∑ k ∈ range (N + 2), stepByStepEx_m κ x k

/-- `ω` times the labour demand (14.103). -/
noncomputable def stepByStepEx_ld (lam κ : ℝ) (G : ℝ → ℝ) {N : ℕ} (x : stepByStepEx_E N) : ℝ :=
  ∑ n ∈ range (N + 2), stepByStepEx_mu κ x n * ((lam ^ n)⁻¹ +
    x.2.2.2.2 * stepByStep_rdLabour (stepByStepEx_Gc G) (stepByStepEx_z x) x.2.2.2.1 n)

/-- The box of unknowns. -/
def stepByStepEx_K (N : ℕ) (V Zb lo hi : ℝ) : Set (stepByStepEx_E N) :=
  (univ.pi fun _ => Icc (-V) V) ×ˢ (univ.pi fun _ => Icc 0 Zb) ×ˢ Icc (-V) V ×ˢ Icc 0 Zb ×ˢ
    Icc lo hi

/-- The fixed-point correspondence. -/
def stepByStepEx_F (lam ρ κ : ℝ) (G : ℝ → ℝ) (Zb lo hi : ℝ) {N : ℕ} (x : stepByStepEx_E N) :
    Set (stepByStepEx_E N) :=
  {y | y.1 = stepByStepEx_Tv lam ρ κ G x ∧
    (∀ i : Fin (N + 1), y.2.1 i ∈ Icc 0 Zb ∧ ∀ w ∈ Icc 0 Zb,
      stepByStepEx_obj ρ G x (stepByStepEx_d lam ρ κ x i) w ≤
        stepByStepEx_obj ρ G x (stepByStepEx_d lam ρ κ x i) (y.2.1 i)) ∧
    y.2.2.1 = stepByStepEx_Tvm1 lam ρ κ G x ∧
    (y.2.2.2.1 ∈ Icc 0 Zb ∧ ∀ w ∈ Icc 0 Zb,
      stepByStepEx_obj ρ G x (stepByStepEx_v lam ρ κ x 0 - x.2.2.1) w ≤
        stepByStepEx_obj ρ G x (stepByStepEx_v lam ρ κ x 0 - x.2.2.1) y.2.2.2.1) ∧
    y.2.2.2.2 = max lo (min hi (stepByStepEx_ld lam κ G x))}

/-! ### Continuity -/

theorem stepByStepEx_continuous_Gc {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0)) :
    Continuous (stepByStepEx_Gc G) :=
  hcont.comp_continuous (continuous_id.max continuous_const) fun w => le_max_right w 0

theorem stepByStepEx_continuous_c (κ : ℝ) (N : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_c κ x := by
  unfold stepByStepEx_c; fun_prop

theorem stepByStepEx_c_pos {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (x : stepByStepEx_E N) :
    0 < stepByStepEx_c κ x := by
  unfold stepByStepEx_c; have := le_max_right x.2.2.2.1 0; linarith

theorem stepByStepEx_z_nonneg {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) : 0 ≤ stepByStepEx_z x n := by
  unfold stepByStepEx_z; split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem stepByStepEx_continuous_v (lam : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (N : ℕ)
    (n : ℕ) : Continuous fun x : stepByStepEx_E N => stepByStepEx_v lam ρ κ x n := by
  unfold stepByStepEx_v
  by_cases h : n < N + 1
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]
    refine Continuous.div (continuous_const.add
      ((stepByStepEx_continuous_c κ N).mul (by fun_prop)))
      (continuous_const.add (stepByStepEx_continuous_c κ N)) fun x => ?_
    have := stepByStepEx_c_pos hκ x; positivity

theorem stepByStepEx_continuous_z (N : ℕ) (n : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_z x n := by
  unfold stepByStepEx_z
  by_cases h : n < N + 1
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

theorem stepByStepEx_continuous_m {κ : ℝ} (hκ : 0 < κ) (N : ℕ) (n : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_m κ x n := by
  have hden : ∀ k (x : stepByStepEx_E N), stepByStepEx_z x k + stepByStepEx_c κ x ≠ 0 :=
    fun k x => (add_pos_of_nonneg_of_pos (stepByStepEx_z_nonneg x k)
      (stepByStepEx_c_pos hκ x)).ne'
  have hcz : ∀ k, Continuous fun x : stepByStepEx_E N =>
      stepByStepEx_z x k + stepByStepEx_c κ x :=
    fun k => (stepByStepEx_continuous_z N k).add (stepByStepEx_continuous_c κ N)
  have : ∀ n, (Continuous fun x : stepByStepEx_E N => stepByStepEx_m κ x n) ∧
      Continuous fun x : stepByStepEx_E N => stepByStepEx_m κ x (n + 1) := by
    intro n
    induction n with
    | zero =>
        refine ⟨by simp only [stepByStepEx_m, stepByStep_unnormDist]; fun_prop, ?_⟩
        simp only [stepByStepEx_m, stepByStep_unnormDist]
        exact (continuous_const.mul (stepByStepEx_continuous_z N 0)).div (hcz 1) (hden 1)
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        simp only [stepByStepEx_m, stepByStep_unnormDist]
        exact ((stepByStepEx_continuous_z N (n + 1)).mul ih.2).div (hcz (n + 2)) (hden (n + 2))
  exact (this n).1

theorem stepByStepEx_m_nonneg {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (x : stepByStepEx_E N) (n : ℕ) :
    0 ≤ stepByStepEx_m κ x n :=
  stepByStep_unnormDist_nonneg (stepByStepEx_c_pos hκ x) (stepByStepEx_z_nonneg x) n

theorem stepByStepEx_m_sum_pos {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (x : stepByStepEx_E N) :
    0 < ∑ k ∈ range (N + 2), stepByStepEx_m κ x k := by
  have h := Finset.single_le_sum (f := fun k => stepByStepEx_m κ x k)
    (fun k _ => stepByStepEx_m_nonneg hκ x k) (Finset.mem_range.2 (Nat.succ_pos (N + 1)))
  have h0 : stepByStepEx_m κ x 0 = 1 := rfl
  simp only [h0] at h
  linarith

theorem stepByStepEx_continuous_mu {κ : ℝ} (hκ : 0 < κ) (N : ℕ) (n : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_mu κ x n :=
  (stepByStepEx_continuous_m hκ N n).div
    (continuous_finsetSum _ fun k _ => stepByStepEx_continuous_m hκ N k)
    fun x => (stepByStepEx_m_sum_pos hκ x).ne'

theorem stepByStepEx_continuous_ld (lam : ℝ) {κ : ℝ} (hκ : 0 < κ) {G : ℝ → ℝ}
    (hcont : ContinuousOn G (Ici 0)) (N : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_ld lam κ G x := by
  have hGc := stepByStepEx_continuous_Gc hcont
  refine continuous_finsetSum _ fun n _ => (stepByStepEx_continuous_mu hκ N n).mul
    (continuous_const.add (Continuous.mul (by fun_prop) ?_))
  unfold stepByStep_rdLabour
  split_ifs
  · exact continuous_const.mul (hGc.comp (stepByStepEx_continuous_z N 0))
  · exact (hGc.comp (stepByStepEx_continuous_z N n)).add (hGc.comp (by fun_prop))

theorem stepByStepEx_continuous_Tv (lam : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) {G : ℝ → ℝ}
    (hcont : ContinuousOn G (Ici 0)) (N : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_Tv lam ρ κ G x := by
  have hGc := stepByStepEx_continuous_Gc hcont
  have hv := stepByStepEx_continuous_v lam hρ hκ N
  have hz := stepByStepEx_continuous_z N
  have hc := stepByStepEx_continuous_c κ N
  refine continuous_pi fun i => ?_
  unfold stepByStepEx_Tv
  split_ifs
  · refine Continuous.div ?_ (continuous_const.add (continuous_const.mul (hz 0))) fun x => ?_
    · exact ((Continuous.mul (by fun_prop) (hGc.comp (hz 0))).neg.add ((hz 0).mul (hv 1))).add
        ((hz 0).mul (by fun_prop))
    · have := stepByStepEx_z_nonneg x 0; positivity
  · refine Continuous.div ?_ ((continuous_const.add (hz _)).add hc) fun x => ?_
    · exact ((continuous_const.sub (Continuous.mul (by fun_prop) (hGc.comp (hz _)))).add
        ((hz _).mul (hv _))).add (hc.mul (hv 0))
    · have := stepByStepEx_z_nonneg x i.val; have := stepByStepEx_c_pos hκ x; positivity

theorem stepByStepEx_continuous_Tvm1 (lam : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0)) (N : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_Tvm1 lam ρ κ G x := by
  have hGc := stepByStepEx_continuous_Gc hcont
  have hc := stepByStepEx_continuous_c κ N
  refine Continuous.div ?_ (continuous_const.add hc) fun x => ?_
  · exact (Continuous.mul (by fun_prop) (hGc.comp (by fun_prop))).neg.add
      (hc.mul (stepByStepEx_continuous_v lam hρ hκ N 0))
  · have := stepByStepEx_c_pos hκ x; positivity

theorem stepByStepEx_continuous_d (lam : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (N : ℕ) (n : ℕ) :
    Continuous fun x : stepByStepEx_E N => stepByStepEx_d lam ρ κ x n :=
  (stepByStepEx_continuous_v lam hρ hκ N (n + 1)).sub (stepByStepEx_continuous_v lam hρ hκ N n)

/-! ### Elementary facts on the box and on `G` -/

/-- Convexity and `G(0) = 0`: `G(a)/a ≤ G(z)/z` for `0 < a ≤ z`. -/
theorem stepByStepEx_ratio {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) {a z : ℝ}
    (ha : 0 < a) (haz : a ≤ z) : G a * z ≤ a * G z := by
  have hz : 0 < z := lt_of_lt_of_le ha haz
  have h := hconv.2 (mem_Ici.2 hz.le) (mem_Ici.2 le_rfl) (div_nonneg ha.le hz.le)
    (sub_nonneg.2 ((div_le_one hz).2 haz)) (by ring : a / z + (1 - a / z) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, hG0] at h
  rw [div_mul_cancel₀ a hz.ne'] at h
  have := mul_le_mul_of_nonneg_right h hz.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hz.ne'] at this
  linarith

theorem stepByStepEx_G_le {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0)
    (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x) {w Zb : ℝ} (hw : w ∈ Icc 0 Zb) : G w ≤ G Zb := by
  rcases eq_or_lt_of_le hw.1 with h | h
  · rw [← h, hG0]; exact hGnn Zb (le_trans hw.1 hw.2)
  · have h1 := stepByStepEx_ratio hconv hG0 h hw.2
    have h2 := mul_le_mul_of_nonneg_right hw.2 (hGnn Zb (le_trans hw.1 hw.2))
    have h3 : G w * Zb ≤ G Zb * Zb := by linarith
    exact le_of_mul_le_mul_right h3 (lt_of_lt_of_le h hw.2)

theorem stepByStepEx_Gc_eq (G : ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) : stepByStepEx_Gc G w = G w := by
  simp [stepByStepEx_Gc, max_eq_left hw]

theorem stepByStepEx_mem_K {N : ℕ} {V Zb lo hi : ℝ} {x : stepByStepEx_E N} :
    x ∈ stepByStepEx_K N V Zb lo hi ↔ (∀ i, x.1 i ∈ Icc (-V) V) ∧ (∀ i, x.2.1 i ∈ Icc 0 Zb) ∧
      x.2.2.1 ∈ Icc (-V) V ∧ x.2.2.2.1 ∈ Icc 0 Zb ∧ x.2.2.2.2 ∈ Icc lo hi := by
  simp only [stepByStepEx_K, Set.mem_prod, Set.mem_univ_pi]

theorem stepByStepEx_isCompact_K (N : ℕ) (V Zb lo hi : ℝ) :
    IsCompact (stepByStepEx_K N V Zb lo hi) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))

theorem stepByStepEx_convex_K (N : ℕ) (V Zb lo hi : ℝ) : Convex ℝ (stepByStepEx_K N V Zb lo hi) :=
  (convex_pi fun _ _ => convex_Icc _ _).prod ((convex_pi fun _ _ => convex_Icc _ _).prod
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))))

theorem stepByStepEx_isClosed_K (N : ℕ) (V Zb lo hi : ℝ) :
    IsClosed (stepByStepEx_K N V Zb lo hi) :=
  (stepByStepEx_isCompact_K N V Zb lo hi).isClosed

theorem stepByStepEx_z_eq {N : ℕ} {V Zb lo hi : ℝ} {x : stepByStepEx_E N}
    (hx : x ∈ stepByStepEx_K N V Zb lo hi) {n : ℕ} (h : n < N + 1) :
    stepByStepEx_z x n = x.2.1 ⟨n, h⟩ := by
  simp [stepByStepEx_z, h, max_eq_left ((stepByStepEx_mem_K.1 hx).2.1 ⟨n, h⟩).1]

theorem stepByStepEx_z_le {N : ℕ} {V Zb lo hi : ℝ} {x : stepByStepEx_E N}
    (hx : x ∈ stepByStepEx_K N V Zb lo hi) (hZb : 0 ≤ Zb) (n : ℕ) :
    stepByStepEx_z x n ∈ Icc 0 Zb := by
  by_cases h : n < N + 1
  · rw [stepByStepEx_z_eq hx h]; exact (stepByStepEx_mem_K.1 hx).2.1 ⟨n, h⟩
  · simp [stepByStepEx_z, h, hZb]

theorem stepByStepEx_c_eq {N : ℕ} {κ V Zb lo hi : ℝ} {x : stepByStepEx_E N}
    (hx : x ∈ stepByStepEx_K N V Zb lo hi) : stepByStepEx_c κ x = x.2.2.2.1 + κ := by
  simp [stepByStepEx_c, max_eq_left (stepByStepEx_mem_K.1 hx).2.2.2.1.1]

theorem stepByStepEx_div_mem {num den V : ℝ} (hden : 0 < den) (h1 : -(V * den) ≤ num)
    (h2 : num ≤ V * den) : num / den ∈ Icc (-V) V :=
  ⟨by rw [le_div_iff₀ hden]; linarith, by rw [div_le_iff₀ hden]; linarith⟩

/-- On the box, all values (including the closed-form tail) lie in `[-V, V]` when `ρV ≥ 1`. -/
theorem stepByStepEx_v_mem {lam ρ κ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 < κ) {N : ℕ}
    {V Zb lo hi : ℝ} {x : stepByStepEx_E N} (hx : x ∈ stepByStepEx_K N V Zb lo hi)
    (hV : 1 ≤ ρ * V) (n : ℕ) : stepByStepEx_v lam ρ κ x n ∈ Icc (-V) V := by
  have hxK := stepByStepEx_mem_K.1 hx
  unfold stepByStepEx_v
  split_ifs with h
  · exact hxK.1 _
  · have hc := stepByStepEx_c_pos hκ x
    have h0 := hxK.1 0
    have hp0 := stepByStep_profit_nonneg hlam.le n
    have hp1 := stepByStep_profit_le_one (by linarith : (0 : ℝ) < lam) n
    have hV0 : 0 ≤ V := by nlinarith
    have e1 := mul_le_mul_of_nonneg_left h0.2 hc.le
    have e2 := mul_le_mul_of_nonneg_left h0.1 hc.le
    exact stepByStepEx_div_mem (by positivity) (by nlinarith) (by nlinarith)

/-! ### The correspondence: values in the box, nonempty, convex, closed graph -/

theorem stepByStepEx_obj_concave {ρ : ℝ} {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) {N : ℕ}
    {x : stepByStepEx_E N} (hω : 0 ≤ x.2.2.2.2) (Δ : ℝ) {z₁ z₂ a b : ℝ} (h₁ : 0 ≤ z₁)
    (h₂ : 0 ≤ z₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * stepByStepEx_obj ρ G x Δ z₁ + b * stepByStepEx_obj ρ G x Δ z₂ ≤
      stepByStepEx_obj ρ G x Δ (a * z₁ + b * z₂) := by
  have hc := hconv.2 (mem_Ici.2 h₁) (mem_Ici.2 h₂) ha hb hab
  simp only [smul_eq_mul] at hc
  have hpos : 0 ≤ a * z₁ + b * z₂ := by positivity
  simp only [stepByStepEx_obj, stepByStepEx_Gc_eq G h₁, stepByStepEx_Gc_eq G h₂,
    stepByStepEx_Gc_eq G hpos]
  nlinarith [mul_le_mul_of_nonneg_left hc hω]

theorem stepByStepEx_continuous_obj {ρ : ℝ} {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0)) {N : ℕ}
    (x : stepByStepEx_E N) (Δ : ℝ) : Continuous fun w => stepByStepEx_obj ρ G x Δ w := by
  unfold stepByStepEx_obj
  exact (continuous_id.mul continuous_const).sub
    (continuous_const.mul (stepByStepEx_continuous_Gc hcont))

theorem stepByStepEx_exists_max {ρ : ℝ} {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0)) {N : ℕ}
    (x : stepByStepEx_E N) (Δ : ℝ) {Zb : ℝ} (hZb : 0 ≤ Zb) :
    ∃ z ∈ Icc 0 Zb, ∀ w ∈ Icc 0 Zb, stepByStepEx_obj ρ G x Δ w ≤ stepByStepEx_obj ρ G x Δ z := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hZb)
    (stepByStepEx_continuous_obj hcont x Δ).continuousOn
  exact ⟨z, hz, fun w hw => hmax hw⟩

theorem stepByStepEx_F_nonempty {lam ρ κ : ℝ} {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0))
    {N : ℕ} {Zb lo hi : ℝ} (hZb : 0 ≤ Zb) (x : stepByStepEx_E N) :
    (stepByStepEx_F lam ρ κ G Zb lo hi x).Nonempty := by
  choose zs hzs using fun i : Fin (N + 1) =>
    stepByStepEx_exists_max (ρ := ρ) hcont x (stepByStepEx_d lam ρ κ x i) hZb
  obtain ⟨zm, hzm⟩ := stepByStepEx_exists_max (ρ := ρ) hcont x
    (stepByStepEx_v lam ρ κ x 0 - x.2.2.1) hZb
  exact ⟨(stepByStepEx_Tv lam ρ κ G x, zs, stepByStepEx_Tvm1 lam ρ κ G x, zm,
    max lo (min hi (stepByStepEx_ld lam κ G x))), rfl, hzs, rfl, hzm, rfl⟩

theorem stepByStepEx_F_convex {lam ρ κ : ℝ} {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) {N : ℕ}
    {Zb lo hi : ℝ} {x : stepByStepEx_E N} (hω : 0 ≤ x.2.2.2.2) :
    Convex ℝ (stepByStepEx_F lam ρ κ G Zb lo hi x) := by
  rintro y₁ ⟨h1v, h1z, h1vm, h1zm, h1ω⟩ y₂ ⟨h2v, h2z, h2vm, h2zm, h2ω⟩ a b ha hb hab
  have hopt : ∀ Δ (z₁ z₂ : ℝ), z₁ ∈ Icc 0 Zb → z₂ ∈ Icc 0 Zb →
      (∀ w ∈ Icc 0 Zb, stepByStepEx_obj ρ G x Δ w ≤ stepByStepEx_obj ρ G x Δ z₁) →
      (∀ w ∈ Icc 0 Zb, stepByStepEx_obj ρ G x Δ w ≤ stepByStepEx_obj ρ G x Δ z₂) →
      a * z₁ + b * z₂ ∈ Icc 0 Zb ∧ ∀ w ∈ Icc 0 Zb,
        stepByStepEx_obj ρ G x Δ w ≤ stepByStepEx_obj ρ G x Δ (a * z₁ + b * z₂) := by
    intro Δ z₁ z₂ hz₁ hz₂ hm₁ hm₂
    refine ⟨(convex_Icc 0 Zb) hz₁ hz₂ ha hb hab, fun w hw => ?_⟩
    have hc := stepByStepEx_obj_concave (ρ := ρ) hconv hω Δ hz₁.1 hz₂.1 ha hb hab
    have e1 := mul_le_mul_of_nonneg_left (hm₁ w hw) ha
    have e2 := mul_le_mul_of_nonneg_left (hm₂ w hw) hb
    have e3 : a * stepByStepEx_obj ρ G x Δ w + b * stepByStepEx_obj ρ G x Δ w =
        stepByStepEx_obj ρ G x Δ w := by rw [← add_mul, hab, one_mul]
    linarith
  refine ⟨?_, fun i => ?_, ?_, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, h1v, h2v, ← add_smul, hab, one_smul]
  · simpa using hopt _ _ _ (h1z i).1 (h2z i).1 (h1z i).2 (h2z i).2
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1vm, h2vm,
      ← add_mul, hab, one_mul]
  · simpa using hopt _ _ _ h1zm.1 h2zm.1 h1zm.2 h2zm.2
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h1ω, h2ω, ← add_mul, hab, one_mul]

theorem stepByStepEx_continuous_obj_pair {ρ : ℝ} {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0))
    {N : ℕ} {Δ : stepByStepEx_E N → ℝ} (hΔ : Continuous Δ)
    {w : stepByStepEx_E N × stepByStepEx_E N → ℝ} (hw : Continuous w) :
    Continuous fun p : stepByStepEx_E N × stepByStepEx_E N =>
      stepByStepEx_obj ρ G p.1 (Δ p.1) (w p) := by
  unfold stepByStepEx_obj
  exact (hw.mul ((hΔ.comp continuous_fst).min continuous_const)).sub
    (Continuous.mul (by fun_prop) ((stepByStepEx_continuous_Gc hcont).comp hw))

theorem stepByStepEx_F_subset {lam ρ κ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 < κ)
    {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x)
    {N : ℕ} {V Zb lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi) (hZb : 0 ≤ Zb)
    (hV : 1 + hi * G Zb ≤ ρ * V) {x : stepByStepEx_E N} (hx : x ∈ stepByStepEx_K N V Zb lo hi) :
    stepByStepEx_F lam ρ κ G Zb lo hi x ⊆ stepByStepEx_K N V Zb lo hi := by
  rintro y ⟨hyv, hyz, hyvm, hyzm, hyω⟩
  have hxK := stepByStepEx_mem_K.1 hx
  have hω := hxK.2.2.2.2
  have hGZb : 0 ≤ G Zb := hGnn Zb hZb
  have hV1 : 1 ≤ ρ * V := by nlinarith [mul_nonneg (hlo.le.trans hlohi) hGZb]
  have hV0 : 0 ≤ V := by nlinarith
  have hvm := fun n => stepByStepEx_v_mem (κ := κ) hlam hρ hκ hx hV1 n
  have hc := stepByStepEx_c_pos hκ x
  -- the cost terms `ωG(z)` lie in `[0, hi G(Z̄)]`
  have hcost : ∀ w ∈ Icc 0 Zb, 0 ≤ x.2.2.2.2 * stepByStepEx_Gc G w ∧
      x.2.2.2.2 * stepByStepEx_Gc G w ≤ hi * G Zb := by
    intro w hw
    rw [stepByStepEx_Gc_eq G hw.1]
    exact ⟨mul_nonneg (hlo.le.trans hω.1) (hGnn w hw.1),
      mul_le_mul hω.2 (stepByStepEx_G_le hconv hG0 hGnn hw) (hGnn w hw.1)
        (hlo.le.trans hlohi)⟩
  refine stepByStepEx_mem_K.2 ⟨fun i => ?_, fun i => (hyz i).1, ?_, hyzm.1, ?_⟩
  · rw [hyv]
    unfold stepByStepEx_Tv
    have hz := stepByStepEx_z_le hx hZb i.val
    have hz0 := stepByStepEx_z_le hx hZb 0
    split_ifs with h0
    · obtain ⟨k1, k2⟩ := hcost _ hz0
      have e1 := mul_le_mul_of_nonneg_left (hvm 1).2 hz0.1
      have e2 := mul_le_mul_of_nonneg_left (hvm 1).1 hz0.1
      have e3 := mul_le_mul_of_nonneg_left hxK.2.2.1.2 hz0.1
      have e4 := mul_le_mul_of_nonneg_left hxK.2.2.1.1 hz0.1
      exact stepByStepEx_div_mem (by linarith [hz0.1]) (by nlinarith) (by nlinarith)
    · obtain ⟨k1, k2⟩ := hcost _ hz
      have hp0 := stepByStep_profit_nonneg hlam.le i.val
      have hp1 := stepByStep_profit_le_one (by linarith : (0 : ℝ) < lam) i.val
      have e1 := mul_le_mul_of_nonneg_left (hvm (i.val + 1)).2 hz.1
      have e2 := mul_le_mul_of_nonneg_left (hvm (i.val + 1)).1 hz.1
      have e3 := mul_le_mul_of_nonneg_left (hvm 0).2 hc.le
      have e4 := mul_le_mul_of_nonneg_left (hvm 0).1 hc.le
      exact stepByStepEx_div_mem (by linarith [hz.1]) (by nlinarith) (by nlinarith)
  · rw [hyvm]
    unfold stepByStepEx_Tvm1
    obtain ⟨k1, k2⟩ := hcost _ hxK.2.2.2.1
    have e3 := mul_le_mul_of_nonneg_left (hvm 0).2 hc.le
    have e4 := mul_le_mul_of_nonneg_left (hvm 0).1 hc.le
    exact stepByStepEx_div_mem (by linarith) (by nlinarith) (by nlinarith)
  · rw [hyω]
    exact ⟨le_max_left _ _, max_le hlohi (min_le_left _ _)⟩

theorem stepByStepEx_isClosed_graph (lam : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) {G : ℝ → ℝ}
    (hcont : ContinuousOn G (Ici 0)) (N : ℕ) (V Zb lo hi : ℝ) :
    IsClosed (LeanEconomics.FixedPoint.graphOn (stepByStepEx_K N V Zb lo hi)
      (stepByStepEx_F lam ρ κ G Zb lo hi)) := by
  have e : LeanEconomics.FixedPoint.graphOn (stepByStepEx_K N V Zb lo hi)
      (stepByStepEx_F lam ρ κ G Zb lo hi) =
      {p : stepByStepEx_E N × stepByStepEx_E N | p.1 ∈ stepByStepEx_K N V Zb lo hi} ∩
      ({p | p.2.1 = stepByStepEx_Tv lam ρ κ G p.1} ∩
      ({p | ∀ i : Fin (N + 1), p.2.2.1 i ∈ Icc 0 Zb ∧ ∀ w ∈ Icc 0 Zb,
        stepByStepEx_obj ρ G p.1 (stepByStepEx_d lam ρ κ p.1 i) w ≤
          stepByStepEx_obj ρ G p.1 (stepByStepEx_d lam ρ κ p.1 i) (p.2.2.1 i)} ∩
      ({p | p.2.2.2.1 = stepByStepEx_Tvm1 lam ρ κ G p.1} ∩
      ({p | p.2.2.2.2.1 ∈ Icc 0 Zb ∧ ∀ w ∈ Icc 0 Zb,
        stepByStepEx_obj ρ G p.1 (stepByStepEx_v lam ρ κ p.1 0 - p.1.2.2.1) w ≤
          stepByStepEx_obj ρ G p.1 (stepByStepEx_v lam ρ κ p.1 0 - p.1.2.2.1) p.2.2.2.2.1} ∩
      {p | p.2.2.2.2.2 = max lo (min hi (stepByStepEx_ld lam κ G p.1))})))) := rfl
  have hd := stepByStepEx_continuous_d lam hρ hκ N
  have hvm : Continuous fun x : stepByStepEx_E N => stepByStepEx_v lam ρ κ x 0 - x.2.2.1 :=
    (stepByStepEx_continuous_v lam hρ hκ N 0).sub (by fun_prop)
  rw [e]
  refine ((stepByStepEx_isClosed_K N V Zb lo hi).preimage continuous_fst).inter
    ((isClosed_eq (by fun_prop) ((stepByStepEx_continuous_Tv lam hρ hκ hcont N).comp
      continuous_fst)).inter (IsClosed.inter ?_ ((isClosed_eq (by fun_prop)
      ((stepByStepEx_continuous_Tvm1 lam hρ hκ hcont N).comp continuous_fst)).inter
      (IsClosed.inter ?_ (isClosed_eq (by fun_prop) ((continuous_const.max (continuous_const.min
        (stepByStepEx_continuous_ld lam hκ hcont N))).comp continuous_fst))))))
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [Set.ofPred_and]
    refine (isClosed_Icc.preimage (by fun_prop)).inter ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun w => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le
      (stepByStepEx_continuous_obj_pair hcont (hd i) continuous_const)
      (stepByStepEx_continuous_obj_pair hcont (hd i) (by fun_prop))
  · rw [Set.ofPred_and]
    refine (isClosed_Icc.preimage (by fun_prop)).inter ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun w => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le
      (stepByStepEx_continuous_obj_pair hcont hvm continuous_const)
      (stepByStepEx_continuous_obj_pair hcont hvm (by fun_prop))

/-! ### Optimality over `[0, ∞)` and the stationary distribution -/

/-- A maximiser of `wΔ − ωG(w)` over `[0, Z̄]` maximises it over `[0, ∞)` when `Δ ≤ 1/ρ`,
`ω ≥ lo` and `Z̄/ρ < lo·G(Z̄)` (so the maximiser is interior), by convexity of `G`. -/
theorem stepByStepEx_isMax_extend {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0)
    (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x) {ρ ω lo Zb Δ z : ℝ} (hρ : 0 < ρ) (hlo : 0 < lo) (hω : lo ≤ ω)
    (hZbG : Zb < ρ * lo * G Zb) (hΔ : Δ ≤ 1 / ρ) (hz : z ∈ Icc 0 Zb)
    (hmax : ∀ w ∈ Icc 0 Zb, w * Δ - ω * G w ≤ z * Δ - ω * G z) :
    ∀ w, 0 ≤ w → w * Δ - ω * G w ≤ z * Δ - ω * G z := by
  intro w hw
  have hZb0 : 0 ≤ Zb := le_trans hz.1 hz.2
  by_cases hwZ : w ≤ Zb
  · exact hmax w ⟨hw, hwZ⟩
  push Not at hwZ
  have hF0 := hmax 0 ⟨le_rfl, hZb0⟩
  simp only [zero_mul, hG0, mul_zero, sub_zero] at hF0
  have hGZ := hGnn Zb hZb0
  have hFZ : Zb * Δ - ω * G Zb < 0 := by
    have h1 : Zb * Δ ≤ Zb * (1 / ρ) := mul_le_mul_of_nonneg_left hΔ hZb0
    have h2 : Zb * (1 / ρ) < lo * G Zb := by
      rw [mul_one_div, div_lt_iff₀ hρ]; linarith
    have h3 : lo * G Zb ≤ ω * G Zb := mul_le_mul_of_nonneg_right hω hGZ
    linarith
  have hzZ : z < Zb := by
    rcases eq_or_lt_of_le hz.2 with h | h
    · rw [h] at hF0; linarith
    · exact h
  by_contra hgt
  push Not at hgt
  have hwz : 0 < w - z := by linarith
  set a := (w - Zb) / (w - z) with ha
  set b := (Zb - z) / (w - z) with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hwz.le
  have hb0 : 0 < b := div_pos (by linarith) hwz
  have hab : a + b = 1 := by rw [ha, hb, ← add_div]; field_simp; ring
  have hcomb : a * z + b * w = Zb := by
    rw [ha, hb]; field_simp; ring
  have hc := hconv.2 (mem_Ici.2 hz.1) (mem_Ici.2 hw) ha0 hb0.le hab
  simp only [smul_eq_mul, hcomb] at hc
  have hωnn : 0 ≤ ω := hlo.le.trans hω
  have hZmax := hmax Zb ⟨hZb0, le_rfl⟩
  have key : a * (z * Δ - ω * G z) + b * (w * Δ - ω * G w) ≤ Zb * Δ - ω * G Zb := by
    have e2 : a * (z * Δ - ω * G z) + b * (w * Δ - ω * G w) =
        (a * z + b * w) * Δ - ω * (a * G z + b * G w) := by ring
    rw [e2, hcomb]
    nlinarith [mul_le_mul_of_nonneg_left hc hωnn]
  have hstrict := mul_lt_mul_of_pos_left hgt hb0
  have e : a * (z * Δ - ω * G z) + b * (z * Δ - ω * G z) = z * Δ - ω * G z := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- The explicit stationary distribution `μₙ = mₙ / ∑ m` (the existence half of
`stepByStep_stationaryDist_existsUnique`). -/
theorem stepByStepEx_stationary {κ zm1 : ℝ} {z : ℕ → ℝ} {N : ℕ} (hc : 0 < zm1 + κ)
    (hz : ∀ n, 0 ≤ z n) (hN : 1 ≤ N) (hzN : z N = 0) :
    stepByStep_IsStationaryDist κ zm1 z N (fun n => stepByStep_unnormDist (zm1 + κ) z n /
      ∑ k ∈ range (N + 1), stepByStep_unnormDist (zm1 + κ) z k) := by
  set c := zm1 + κ with hcdef
  set m := stepByStep_unnormDist c z with hmdef
  have hm0 : m 0 = 1 := rfl
  have hm1 : m 1 = 2 * z 0 / (z 1 + c) := rfl
  have hm2 : ∀ n, m (n + 2) = z (n + 1) * m (n + 1) / (z (n + 2) + c) := fun _ => rfl
  have hmnn := stepByStep_unnormDist_nonneg hc hz
  have hden : ∀ n, 0 < z n + c := fun n => add_pos_of_nonneg_of_pos (hz n) hc
  have hsupp : ∀ n, N < n → m n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [hm2, hzN, zero_mul, zero_div]
    | succ n hn ih =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hm2, ih, mul_zero, zero_div]
  set S := ∑ n ∈ range (N + 1), m n with hSdef
  have hS : 0 < S := by
    have := Finset.single_le_sum (fun n _ => hmnn n) (Finset.mem_range.2 (Nat.succ_pos N))
    rw [← hSdef] at this
    linarith
  refine ⟨fun n => div_nonneg (hmnn n) hS.le, fun n hn => ?_, ?_, ?_, ?_⟩
  · simp [hsupp n hn]
  · rw [← Finset.sum_div, ← hSdef, div_self hS.ne']
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only
    rw [show k + 1 + 1 = k + 2 from rfl, hm2]
    have hd := hden (k + 2)
    field_simp
    ring
  · simp only
    rw [hm1, hm0]
    have hd := hden 1
    field_simp
    ring

/-! ### At a fixed point: the Bellman equations -/

theorem stepByStepEx_v_fin (lam ρ κ : ℝ) {N : ℕ} (x : stepByStepEx_E N) {n : ℕ} (h : n < N + 1) :
    stepByStepEx_v lam ρ κ x n = x.1 ⟨n, h⟩ := by
  simp [stepByStepEx_v, h]

/-- At a fixed point the Bellman equations (14.94)–(14.96) hold, multiplied out. -/
theorem stepByStepEx_fix_eqs {lam ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) {G : ℝ → ℝ} {N : ℕ}
    {V Zb lo hi : ℝ} {x : stepByStepEx_E N} (hx : x ∈ stepByStepEx_K N V Zb lo hi)
    (hfix : x ∈ stepByStepEx_F lam ρ κ G Zb lo hi x) :
    (ρ + 2 * stepByStepEx_z x 0) * stepByStepEx_v lam ρ κ x 0 =
      -(x.2.2.2.2 * G (stepByStepEx_z x 0)) +
        stepByStepEx_z x 0 * stepByStepEx_v lam ρ κ x 1 + stepByStepEx_z x 0 * x.2.2.1 ∧
    (∀ n, 1 ≤ n → n < N + 1 →
      (ρ + stepByStepEx_z x n + (x.2.2.2.1 + κ)) * stepByStepEx_v lam ρ κ x n =
        stepByStep_profit lam n - x.2.2.2.2 * G (stepByStepEx_z x n) +
          stepByStepEx_z x n * stepByStepEx_v lam ρ κ x (n + 1) +
          (x.2.2.2.1 + κ) * stepByStepEx_v lam ρ κ x 0) ∧
    (∀ n, N + 1 ≤ n → (ρ + (x.2.2.2.1 + κ)) * stepByStepEx_v lam ρ κ x n =
        stepByStep_profit lam n + (x.2.2.2.1 + κ) * stepByStepEx_v lam ρ κ x 0 ∧
      stepByStepEx_z x n = 0) ∧
    (ρ + (x.2.2.2.1 + κ)) * x.2.2.1 =
      -(x.2.2.2.2 * G x.2.2.2.1) + (x.2.2.2.1 + κ) * stepByStepEx_v lam ρ κ x 0 := by
  have hxK := stepByStepEx_mem_K.1 hx
  have hc := stepByStepEx_c_eq (κ := κ) hx
  have hcpos := stepByStepEx_c_pos hκ x
  rw [hc] at hcpos
  have hzn := stepByStepEx_z_nonneg x
  have hTv : ∀ n (h : n < N + 1), stepByStepEx_v lam ρ κ x n =
      stepByStepEx_Tv lam ρ κ G x ⟨n, h⟩ := fun n h => by
    rw [stepByStepEx_v_fin lam ρ κ x h, hfix.1]
  refine ⟨?_, fun n hn1 hn => ?_, fun n hn => ?_, ?_⟩
  · have h := hTv 0 (Nat.succ_pos N)
    simp only [stepByStepEx_Tv, ite_true, stepByStepEx_Gc_eq G (hzn 0)] at h
    rw [h, mul_div_cancel₀]
    have := hzn 0; positivity
  · have h := hTv n hn
    have hn0 : n ≠ 0 := by omega
    simp only [stepByStepEx_Tv, hn0, ite_false, stepByStepEx_Gc_eq G (hzn n), hc] at h
    rw [h, mul_div_cancel₀]
    have := hzn n; positivity
  · have hnot : ¬ n < N + 1 := by omega
    refine ⟨?_, by simp [stepByStepEx_z, hnot]⟩
    have h0 : 0 < N + 1 := Nat.succ_pos N
    simp only [stepByStepEx_v, hnot, dite_false, hc, h0, dite_true]
    rw [mul_div_cancel₀ _ (by positivity)]
    rfl
  · have h := hfix.2.2.1
    simp only [stepByStepEx_Tvm1, stepByStepEx_Gc_eq G hxK.2.2.2.1.1, hc] at h
    rw [h, mul_div_cancel₀]
    positivity

/-- At a fixed point the policies maximise the clipped objectives over `[0, Z̄]`. -/
theorem stepByStepEx_fix_opt {lam ρ κ : ℝ} {G : ℝ → ℝ} {N : ℕ} {V Zb lo hi : ℝ}
    {x : stepByStepEx_E N} (hx : x ∈ stepByStepEx_K N V Zb lo hi)
    (hfix : x ∈ stepByStepEx_F lam ρ κ G Zb lo hi x) :
    (∀ n, n < N + 1 → ∀ w ∈ Icc 0 Zb,
      w * min (stepByStepEx_d lam ρ κ x n) (1 / ρ) - x.2.2.2.2 * G w ≤
        stepByStepEx_z x n * min (stepByStepEx_d lam ρ κ x n) (1 / ρ) -
          x.2.2.2.2 * G (stepByStepEx_z x n)) ∧
    ∀ w ∈ Icc 0 Zb, w * min (stepByStepEx_v lam ρ κ x 0 - x.2.2.1) (1 / ρ) - x.2.2.2.2 * G w ≤
      x.2.2.2.1 * min (stepByStepEx_v lam ρ κ x 0 - x.2.2.1) (1 / ρ) -
        x.2.2.2.2 * G x.2.2.2.1 := by
  have hxK := stepByStepEx_mem_K.1 hx
  refine ⟨fun n hn w hw => ?_, fun w hw => ?_⟩
  · have h := (hfix.2.1 ⟨n, hn⟩).2 w hw
    rw [← stepByStepEx_z_eq hx hn] at h
    simpa only [stepByStepEx_obj, stepByStepEx_Gc_eq G hw.1,
      stepByStepEx_Gc_eq G (stepByStepEx_z_nonneg x n)] using h
  · have h := hfix.2.2.2.1.2 w hw
    simpa only [stepByStepEx_obj, stepByStepEx_Gc_eq G hw.1,
      stepByStepEx_Gc_eq G hxK.2.2.2.1.1] using h

/-- At a fixed point all values lie in `[0, 1/ρ]` (Proposition 14.11's bounds). -/
theorem stepByStepEx_values_bounds {lam ρ κ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 < κ)
    {G : ℝ → ℝ} (hG0 : G 0 = 0) (hGnn : ∀ x, 0 ≤ x → 0 ≤ G x) {N : ℕ} {V Zb lo hi : ℝ}
    (hlo : 0 < lo) {x : stepByStepEx_E N} (hx : x ∈ stepByStepEx_K N V Zb lo hi)
    (hfix : x ∈ stepByStepEx_F lam ρ κ G Zb lo hi x) :
    (∀ n, 0 ≤ stepByStepEx_v lam ρ κ x n ∧ stepByStepEx_v lam ρ κ x n ≤ 1 / ρ) ∧
      0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 / ρ := by
  have hxK := stepByStepEx_mem_K.1 hx
  obtain ⟨E0, En, Et, Em1⟩ := stepByStepEx_fix_eqs (lam := lam) hρ hκ hx hfix
  obtain ⟨O, Om⟩ := stepByStepEx_fix_opt hx hfix
  have hZb : 0 ≤ Zb := le_trans hxK.2.2.2.1.1 hxK.2.2.2.1.2
  have hω : 0 < x.2.2.2.2 := lt_of_lt_of_le hlo hxK.2.2.2.2.1
  have hzm := hxK.2.2.2.1.1
  have hzn := stepByStepEx_z_nonneg x
  have hcost : ∀ w, 0 ≤ w → 0 ≤ x.2.2.2.2 * G w := fun w hw => mul_nonneg hω.le (hGnn w hw)
  set v := stepByStepEx_v lam ρ κ x with hvdef
  set z := stepByStepEx_z x with hzdef
  set vm1 := x.2.2.1
  set zm1 := x.2.2.2.1
  set ω := x.2.2.2.2
  -- the R&D surplus is nonnegative (`z = 0` is feasible)
  have hQ : ∀ n, n < N + 1 → 0 ≤ z n * (v (n + 1) - v n) - ω * G (z n) := by
    intro n hn
    have h := O n hn 0 ⟨le_rfl, hZb⟩
    simp only [zero_mul, hG0, mul_zero, sub_zero] at h
    have := mul_le_mul_of_nonneg_left (min_le_left (stepByStepEx_d lam ρ κ x n) (1 / ρ)) (hzn n)
    simp only [stepByStepEx_d] at h this
    linarith
  have hQm : 0 ≤ zm1 * (v 0 - vm1) - ω * G zm1 := by
    have h := Om 0 ⟨le_rfl, hZb⟩
    simp only [zero_mul, hG0, mul_zero, sub_zero] at h
    have := mul_le_mul_of_nonneg_left (min_le_left (v 0 - vm1) (1 / ρ)) hzm
    linarith
  have hQ0 := hQ 0 (Nat.succ_pos N)
  have hp := stepByStep_profit_nonneg hlam.le
  have hp1 := stepByStep_profit_le_one (by linarith : (0 : ℝ) < lam)
  -- lower bounds
  have hv0 : 0 ≤ v 0 := by
    by_contra hneg
    push Not at hneg
    rcases le_or_gt (v 0) vm1 with h | h
    · have := mul_nonneg (hzn 0) (sub_nonneg.2 h)
      nlinarith
    · nlinarith
  have hvm0 : 0 ≤ vm1 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hvn0 : ∀ n, 0 ≤ v n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · exact hv0
    by_cases hn : n < N + 1
    · have e := En n hn1 hn
      have q := hQ n hn
      by_contra hneg
      push Not at hneg
      have := mul_nonneg (add_pos_of_nonneg_of_pos hzm hκ).le hv0
      nlinarith [hp n]
    · have e := (Et n (by omega)).1
      by_contra hneg
      push Not at hneg
      have := mul_nonneg (add_pos_of_nonneg_of_pos hzm hκ).le hv0
      nlinarith [hp n]
  -- upper bounds, at the largest value
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => x.1 i)
    Finset.univ_nonempty
  set U := max (x.1 i0) vm1 with hU
  have hUρ : U ≤ 1 / ρ := by
    by_contra hgt
    push Not at hgt
    have hρU : 1 < ρ * U := by rwa [div_lt_iff₀' hρ] at hgt
    have hU0 : 0 < U := lt_trans (by positivity) hgt
    have hc : 0 < zm1 + κ := add_pos_of_nonneg_of_pos hzm hκ
    have hvU : ∀ n, v n ≤ U := by
      intro n
      by_cases hn : n < N + 1
      · rw [hvdef, stepByStepEx_v_fin lam ρ κ x hn]
        exact le_trans (hi0 _ (Finset.mem_univ _)) (le_max_left _ _)
      · have e := (Et n (by omega)).1
        have h0 : v 0 ≤ U := by
          rw [hvdef, stepByStepEx_v_fin lam ρ κ x (Nat.succ_pos N)]
          exact le_trans (hi0 _ (Finset.mem_univ _)) (le_max_left _ _)
        have := mul_le_mul_of_nonneg_left h0 hc.le
        by_contra hgt'
        push Not at hgt'
        have := mul_lt_mul_of_pos_left hgt' (by linarith : 0 < ρ + (zm1 + κ))
        nlinarith [hp1 n]
    have hvmU : vm1 ≤ U := le_max_right _ _
    rcases le_total vm1 (x.1 i0) with h | h
    · have hUi : U = v i0.val := by
        rw [hU, max_eq_left h, hvdef, stepByStepEx_v_fin lam ρ κ x i0.2]
      by_cases hi : i0.val = 0
      · rw [hi] at hUi
        have e1 := mul_le_mul_of_nonneg_left (hvU 1) (hzn 0)
        have e2 := mul_le_mul_of_nonneg_left hvmU (hzn 0)
        have := hcost _ (hzn 0)
        rw [← hUi] at E0
        nlinarith
      · have e := En i0.val (by omega) i0.2
        have e1 := mul_le_mul_of_nonneg_left (hvU (i0.val + 1)) (hzn i0.val)
        have e2 := mul_le_mul_of_nonneg_left (hvU 0) hc.le
        have := hcost _ (hzn i0.val)
        rw [← hUi] at e
        nlinarith [hp1 i0.val]
    · have hUm : U = vm1 := by rw [hU, max_eq_right h]
      have e2 := mul_le_mul_of_nonneg_left (hvU 0) hc.le
      have := hcost _ hzm
      rw [← hUm] at Em1
      nlinarith
  refine ⟨fun n => ⟨hvn0 n, ?_⟩, hvm0, le_trans (le_max_right _ _) hUρ⟩
  by_cases hn : n < N + 1
  · rw [hvdef, stepByStepEx_v_fin lam ρ κ x hn]
    exact le_trans (hi0 _ (Finset.mem_univ _)) (le_trans (le_max_left _ _) hUρ)
  · have e := (Et n (by omega)).1
    have h0 : v 0 ≤ 1 / ρ := by
      rw [hvdef, stepByStepEx_v_fin lam ρ κ x (Nat.succ_pos N)]
      exact le_trans (hi0 _ (Finset.mem_univ _)) (le_trans (le_max_left _ _) hUρ)
    have hc : 0 < zm1 + κ := add_pos_of_nonneg_of_pos hzm hκ
    have h2 := mul_le_mul_of_nonneg_left h0 hc.le
    have h3 : (ρ + (zm1 + κ)) * (1 / ρ) = 1 + (zm1 + κ) * (1 / ρ) := by field_simp
    have h4 : (ρ + (zm1 + κ)) * v n ≤ (ρ + (zm1 + κ)) * (1 / ρ) := by
      rw [e, h3]; linarith [hp1 n]
    exact le_of_mul_le_mul_left h4 (by linarith)

/-- The labour demand of the neck-and-neck industries exceeds supply at low labour shares:
with `μ₀ = c/(c + 2z₀)` (corrected (14.102)), `ω ≤ lo = κ/(2(κ + 2A))` and `G(z) ≥ (1 + 1/κ)z`
beyond `A ≥ 1`, `μ₀(1 + 2ωG(z₀)) > ω`. -/
theorem stepByStepEx_mu0_bound {κ c μ0 z0 ω lo A Gz : ℝ} (hκ : 0 < κ) (hc : κ ≤ c)
    (hμ0 : 0 ≤ μ0) (hμ1 : μ0 ≤ 1) (h102 : 2 * z0 * μ0 = (1 - μ0) * c)
    (hω : 0 < ω) (hωl : ω ≤ lo) (hloA : lo = κ / (2 * (κ + 2 * A))) (hA1 : 1 ≤ A)
    (hGz : 0 ≤ Gz) (hAG : A < z0 → (1 + 1 / κ) * z0 ≤ Gz) :
    ω < μ0 * (1 + ω * (2 * Gz)) := by
  have hkey : κ ≤ μ0 * (κ + 2 * z0) := by
    have := mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 hc)
    nlinarith
  have hμpos : 0 < μ0 := by
    rcases eq_or_lt_of_le hμ0 with h | h
    · rw [← h] at hkey; linarith
    · exact h
  have hextra : 0 ≤ μ0 * (ω * (2 * Gz)) := by positivity
  rcases le_or_gt z0 A with hzA | hzA
  · have h1 : κ ≤ μ0 * (κ + 2 * A) := by
      have := mul_le_mul_of_nonneg_left (by linarith : κ + 2 * z0 ≤ κ + 2 * A) hμ0
      linarith
    have h2 : 2 * lo ≤ μ0 := by
      rw [hloA, show 2 * (κ / (2 * (κ + 2 * A))) = κ / (κ + 2 * A) by field_simp,
        div_le_iff₀ (by linarith)]
      linarith
    have : lo < 2 * lo := by
      rw [hloA]; have : 0 < κ / (2 * (κ + 2 * A)) := by positivity
      linarith
    nlinarith
  · have hG := hAG hzA
    have h1 : μ0 * (2 * ((1 + 1 / κ) * z0)) ≤ μ0 * (2 * Gz) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0
    have h2 : κ * (μ0 * (2 * ((1 + 1 / κ) * z0))) = μ0 * (2 * κ * z0 + 2 * z0) := by
      field_simp
    have h3 : μ0 * (κ + 2 * z0) < μ0 * (2 * κ * z0 + 2 * z0) :=
      mul_lt_mul_of_pos_left (by nlinarith) hμpos
    have h4 : κ * 1 < κ * (μ0 * (2 * Gz)) := by
      have := mul_le_mul_of_nonneg_left h1 hκ.le
      linarith
    have h5 : 1 < μ0 * (2 * Gz) := lt_of_mul_lt_mul_left h4 hκ.le
    have h6 := mul_lt_mul_of_pos_left h5 hω
    nlinarith

/-! ### At a fixed point: a steady-state equilibrium -/

/-- **A fixed point is a steady-state equilibrium** (`definition_14_1`), given the choice of the
constants: `lo = κ/(2(κ + 2A))` with `G(z) ≥ (1 + 1/κ)z` beyond `A ≥ 1`, `Z̄/ρ < lo·G(Z̄)`,
`lam^{−(N+1)} < loγρ` and `hi > 1 + 2Z̄/ρ`. -/
theorem stepByStepEx_fix_eqm {lam ρ κ γ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 < κ)
    {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x) {N : ℕ} {V Zb lo hi A : ℝ} (hlo : 0 < lo)
    (hZbG : Zb < ρ * lo * G Zb) (hN : (lam⁻¹) ^ (N + 1) < lo * γ * ρ)
    (hhi : 1 + 2 * Zb / ρ < hi) (hloA : lo = κ / (2 * (κ + 2 * A))) (hA1 : 1 ≤ A)
    (hAG : ∀ z, A < z → (1 + 1 / κ) * z ≤ G z) {x : stepByStepEx_E N}
    (hx : x ∈ stepByStepEx_K N V Zb lo hi) (hfix : x ∈ stepByStepEx_F lam ρ κ G Zb lo hi x) :
    definition_14_1 lam ρ κ G (N + 1) (stepByStepEx_mu κ x) (stepByStepEx_v lam ρ κ x) x.2.2.1
      (stepByStepEx_z x) x.2.2.2.1 x.2.2.2.2
      (stepByStep_growthRate lam (stepByStepEx_z x) (N + 1) (stepByStepEx_mu κ x)) := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  have hxK := stepByStepEx_mem_K.1 hx
  obtain ⟨E0, En, Et, Em1⟩ := stepByStepEx_fix_eqs (lam := lam) hρ hκ hx hfix
  obtain ⟨O, Om⟩ := stepByStepEx_fix_opt hx hfix
  obtain ⟨hvb, hvm0, hvm1⟩ := stepByStepEx_values_bounds hlam hρ hκ hG0 hGnn hlo hx hfix
  have hZb0 : 0 ≤ Zb := le_trans hxK.2.2.2.1.1 hxK.2.2.2.1.2
  have hωlo := hxK.2.2.2.2.1
  have hω : 0 < x.2.2.2.2 := lt_of_lt_of_le hlo hωlo
  have hzm := hxK.2.2.2.1
  have hzn := stepByStepEx_z_nonneg x
  have hzZ := stepByStepEx_z_le hx hZb0
  have hc := stepByStepEx_c_eq (κ := κ) hx
  have hcpos : 0 < x.2.2.2.1 + κ := add_pos_of_nonneg_of_pos hzm.1 hκ
  set v := stepByStepEx_v lam ρ κ x with hvdef
  set z := stepByStepEx_z x with hzdef
  set vm1 := x.2.2.1 with hvm1def
  set zm1 := x.2.2.2.1 with hzm1def
  set ω := x.2.2.2.2 with hωdef
  set c := zm1 + κ with hcdef
  -- the clipping is inactive and the policies are optimal over `[0, ∞)`
  have hd : ∀ n, v (n + 1) - v n ≤ 1 / ρ := fun n => by linarith [(hvb (n + 1)).2, (hvb n).1]
  have hdm : v 0 - vm1 ≤ 1 / ρ := by linarith [(hvb 0).2]
  have hopt : ∀ n, n < N + 1 → ∀ w, 0 ≤ w →
      w * (v (n + 1) - v n) - ω * G w ≤ z n * (v (n + 1) - v n) - ω * G (z n) := by
    intro n hn
    refine stepByStepEx_isMax_extend hconv hG0 hGnn hρ hlo hωlo hZbG (hd n) (hzZ n)
      fun w hw => ?_
    have h := O n hn w hw
    have hmin : min (stepByStepEx_d lam ρ κ x n) (1 / ρ) = v (n + 1) - v n := min_eq_left (hd n)
    rw [hmin] at h
    exact h
  have hoptm : ∀ w, 0 ≤ w → w * (v 0 - vm1) - ω * G w ≤ zm1 * (v 0 - vm1) - ω * G zm1 := by
    refine stepByStepEx_isMax_extend hconv hG0 hGnn hρ hlo hωlo hZbG hdm hzm fun w hw => ?_
    have h := Om w hw
    have hmin : min (v 0 - vm1) (1 / ρ) = v 0 - vm1 := min_eq_left hdm
    rw [hmin] at h
    exact h
  -- the tail: no R&D is optimal
  have htail : ∀ n, N + 1 ≤ n → ∀ w, 0 ≤ w → w * (v (n + 1) - v n) ≤ ω * G w := by
    intro n hn w hw
    have e1 := (Et n hn).1
    have e2 := (Et (n + 1) (by omega)).1
    have hps := stepByStep_profit_succ lam n
    have hinv : (lam ^ n)⁻¹ ≤ (lam⁻¹) ^ (N + 1) := by
      rw [← inv_pow]
      exact pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hlam.le) hn
    have hl1 : 0 ≤ 1 - lam⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hlam.le)
    have hl2 : 1 - lam⁻¹ ≤ 1 := by have := inv_nonneg.2 (by linarith : (0 : ℝ) ≤ lam); linarith
    have hpow : 0 ≤ (lam ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) n)
    have hdiff : (ρ + c) * (v (n + 1) - v n) ≤ (lam ^ n)⁻¹ := by
      have : (ρ + c) * (v (n + 1) - v n) = (lam ^ n)⁻¹ * (1 - lam⁻¹) := by
        rw [← hps]; linear_combination e2 - e1
      rw [this]; exact mul_le_of_le_one_right hpow hl2
    have hlt : v (n + 1) - v n < ω * γ := by
      have h1 : lo * γ * ρ ≤ ω * γ * ρ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hωlo hγ.le) hρ.le
      have h1' : ω * γ * ρ ≤ ω * γ * (ρ + c) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hω.le hγ.le)
      have e3 : ω * γ * (ρ + c) = (ρ + c) * (ω * γ) := by ring
      have h2 : (ρ + c) * (v (n + 1) - v n) < (ρ + c) * (ω * γ) := by linarith
      exact lt_of_mul_lt_mul_left h2 (by linarith)
    have h3 := mul_le_mul_of_nonneg_left hlt.le hw
    have h4 := mul_le_mul_of_nonneg_left (hGγ w hw) hω.le
    have e4 : w * (ω * γ) = ω * (γ * w) := by ring
    linarith
  -- the stationary distribution
  have hmu : stepByStepEx_mu κ x = fun n => stepByStep_unnormDist (zm1 + κ) z n /
      ∑ k ∈ range (N + 1 + 1), stepByStep_unnormDist (zm1 + κ) z k := by
    funext n; simp only [stepByStepEx_mu, stepByStepEx_m, hc]; rfl
  have hμ : stepByStep_IsStationaryDist κ zm1 z (N + 1) (stepByStepEx_mu κ x) := by
    rw [hmu]
    exact stepByStepEx_stationary hcpos hzn (by omega) (Et (N + 1) le_rfl).2
  set μ := stepByStepEx_mu κ x with hμdef
  -- labour market
  have hrdeq : ∀ n, stepByStep_rdLabour (stepByStepEx_Gc G) z zm1 n =
      stepByStep_rdLabour G z zm1 n := by
    intro n
    unfold stepByStep_rdLabour
    split_ifs
    · rw [stepByStepEx_Gc_eq G (hzn 0)]
    · rw [stepByStepEx_Gc_eq G (hzn n), stepByStepEx_Gc_eq G hzm.1]
  have hωG : ∀ n, ω * G (z n) ≤ Zb / ρ := by
    intro n
    by_cases hn : n < N + 1
    · have h := O n hn 0 ⟨le_rfl, hZb0⟩
      simp only [zero_mul, hG0, mul_zero, sub_zero] at h
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (stepByStepEx_d lam ρ κ x n) (1 / ρ))
        (hzn n)
      have h2 := mul_le_mul_of_nonneg_right (hzZ n).2 (by positivity : (0 : ℝ) ≤ 1 / ρ)
      rw [div_eq_mul_one_div Zb ρ]
      linarith
    · rw [(Et n (by omega)).2, hG0, mul_zero]; positivity
  have hωGm : ω * G zm1 ≤ Zb / ρ := by
    have h := Om 0 ⟨le_rfl, hZb0⟩
    simp only [zero_mul, hG0, mul_zero, sub_zero] at h
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (v 0 - vm1) (1 / ρ)) hzm.1
    have h2 := mul_le_mul_of_nonneg_right hzm.2 (by positivity : (0 : ℝ) ≤ 1 / ρ)
    rw [div_eq_mul_one_div Zb ρ]
    linarith
  have hrd : ∀ n, 0 ≤ stepByStep_rdLabour G z zm1 n ∧
      ω * stepByStep_rdLabour G z zm1 n ≤ 2 * Zb / ρ := by
    intro n
    unfold stepByStep_rdLabour
    split_ifs
    · refine ⟨by have := hGnn _ (hzn 0); positivity, ?_⟩
      have := hωG 0; rw [mul_div_assoc]; linarith
    · refine ⟨add_nonneg (hGnn _ (hzn n)) (hGnn _ hzm.1), ?_⟩
      have := hωG n; rw [mul_div_assoc, mul_add]; linarith
  have hμnn := hμ.1
  have hμsum := hμ.2.2.1
  set ld := stepByStepEx_ld lam κ G x with hlddef
  have hld : ld = ∑ n ∈ range (N + 1 + 1),
      μ n * ((lam ^ n)⁻¹ + ω * stepByStep_rdLabour G z zm1 n) := by
    rw [hlddef, stepByStepEx_ld]
    exact Finset.sum_congr rfl fun n _ => by rw [hrdeq n]
  have hterm_nn : ∀ n, 0 ≤ μ n * ((lam ^ n)⁻¹ + ω * stepByStep_rdLabour G z zm1 n) := fun n =>
    mul_nonneg (hμnn n) (add_nonneg (inv_nonneg.2 (pow_nonneg (by linarith) n))
      (mul_nonneg hω.le (hrd n).1))
  have hld_hi : ld < hi := by
    have h : ld ≤ ∑ n ∈ range (N + 1 + 1), μ n * (1 + 2 * Zb / ρ) := by
      rw [hld]
      refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (hμnn n)
      have := inv_le_one_of_one_le₀ (one_le_pow₀ hlam.le : (1 : ℝ) ≤ lam ^ n)
      linarith [(hrd n).2]
    rw [← Finset.sum_mul, hμsum, one_mul] at h
    linarith
  have hld_lo : ω ≤ lo → ω < ld := by
    intro hωl
    have h0 := Finset.single_le_sum (fun n _ => hterm_nn n) (Finset.mem_range.2
      (Nat.succ_pos (N + 1)))
    rw [← hld] at h0
    simp only [pow_zero, inv_one, stepByStep_rdLabour, ite_true] at h0
    have h102 := equation_14_102 hμ
    have hμ1 : μ 0 ≤ 1 := by
      have := Finset.single_le_sum (fun n _ => hμnn n) (Finset.mem_range.2
        (Nat.succ_pos (N + 1)))
      linarith
    have hb := stepByStepEx_mu0_bound hκ (c := c) (by linarith [hzm.1]) (hμnn 0) hμ1
      h102 hω hωl hloA hA1 (hGnn _ (hzn 0)) (hAG (z 0))
    linarith
  have hωld : ω = ld := by
    have h := hfix.2.2.2.2
    rw [← hωdef, ← hlddef, min_eq_right hld_hi.le] at h
    rcases le_or_gt lo ld with hl | hl
    · rw [max_eq_right hl] at h; exact h
    · rw [max_eq_left hl.le] at h
      have := hld_lo h.le
      linarith
  -- assembly
  refine ⟨hμ, ⟨fun n hn1 => ?_, ?_, ?_, ?_, ?_⟩, ⟨1 / ρ, ?_⟩, ⟨hω, ?_⟩, rfl⟩
  · have eL : ∀ u, stepByStep_leaderObj lam ω c G v n u = stepByStep_profit lam n +
        (u * (v (n + 1) - v n) - ω * G u) + c * (v 0 - v n) := fun u => by
      simp only [stepByStep_leaderObj]; ring
    by_cases hn : n < N + 1
    · refine ⟨?_, hzn n, fun w hw => ?_⟩
      · rw [eL]; linear_combination En n hn1 hn
      · rw [eL, eL]; linarith [hopt n hn w hw]
    · have ht := Et n (by omega)
      refine ⟨?_, hzn n, fun w hw => ?_⟩
      · rw [eL, ht.2, hG0]; linear_combination ht.1
      · rw [eL, eL, ht.2, hG0]; linarith [htail n (by omega) w hw]
  · simp only [stepByStep_neckObj]; linear_combination E0
  · refine ⟨hzn 0, fun w hw => ?_⟩
    simp only [stepByStep_neckObj]
    linarith [hopt 0 (Nat.succ_pos N) w hw]
  · simp only [stepByStep_followerObj]; linear_combination Em1
  · refine ⟨hzm.1, fun w hw => ?_⟩
    have eF : ∀ u, stepByStep_followerObj ω κ G v vm1 u =
        u * (v 0 - vm1) - ω * G u + κ * (v 0 - vm1) := fun u => by
      simp only [stepByStep_followerObj]; ring
    rw [eF, eF]
    linarith [hoptm w hw]
  · rintro _ ⟨n, rfl⟩; exact (hvb n).2
  · have e : ∀ n ∈ range (N + 1 + 1), μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) =
        μ n * ((lam ^ n)⁻¹ + ω * stepByStep_rdLabour G z zm1 n) / ω := fun n _ => by
      have : (0 : ℝ) < lam ^ n := pow_pos (by linarith) n
      field_simp
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, ← hld, ← hωld, div_self hω.ne']

/-! ### Existence -/

/-- **Existence of a steady-state equilibrium** (Acemoglu, §14.4.3, MS p. 552; Acemoglu and
Akcigit, 2006): for `lam > 1`, `ρ > 0`, `κ > 0` and an R&D cost `G` that is convex and continuous
on `[0, ∞)`, with `G(0) = 0`, `G(z) ≥ γz` (`γ > 0`) and superlinear, a steady-state equilibrium
(`definition_14_1`, with a gap distribution of finite support) exists. Proof: Kakutani's theorem
on the finite-dimensional system of this module (`stepByStepEx_fix_eqm`). -/
theorem stepByStep_steadyStateExists_holds {lam ρ κ γ : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hκ : 0 < κ) (hconv : ConvexOn ℝ (Ici 0) G) (hcont : ContinuousOn G (Ici 0))
    (hG0 : G 0 = 0) (hγ : 0 < γ) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hsup : ∀ B : ℝ, ∃ z, 0 < z ∧ B * z < G z) : stepByStep_SteadyStateExists lam ρ κ G := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  -- `G(z) ≥ (1 + 1/κ) z` beyond `A`
  obtain ⟨A0, hA0, hA0G⟩ := hsup (1 + 1 / κ)
  set A := max A0 1 with hAdef
  have hA1 : 1 ≤ A := le_max_right _ _
  have hAG : ∀ z, A < z → (1 + 1 / κ) * z ≤ G z := by
    intro z hz
    have hz0 : A0 < z := lt_of_le_of_lt (le_max_left _ _) hz
    have hr := stepByStepEx_ratio hconv hG0 hA0 hz0.le
    have hzpos : 0 < z := lt_trans hA0 hz0
    have h1 := mul_lt_mul_of_pos_right hA0G hzpos
    have h2 : A0 * ((1 + 1 / κ) * z) < A0 * G z := by nlinarith
    exact (lt_of_mul_lt_mul_left h2 hA0.le).le
  -- the constants
  set lo := κ / (2 * (κ + 2 * A)) with hlodef
  have hlo : 0 < lo := by positivity
  have hlo1 : lo < 1 := by
    rw [hlodef, div_lt_one (by positivity)]; linarith
  obtain ⟨Zb, hZb, hZbG'⟩ := hsup (1 / (ρ * lo))
  have hZbG : Zb < ρ * lo * G Zb := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)] at hZbG'
    linarith
  set hi := 2 + 2 * Zb / ρ with hhidef
  have hhi : 1 + 2 * Zb / ρ < hi := by rw [hhidef]; linarith
  have hlohi : lo ≤ hi := by
    have : 0 ≤ 2 * Zb / ρ := by positivity
    linarith
  set V := (1 + hi * G Zb) / ρ with hVdef
  have hV : 1 + hi * G Zb ≤ ρ * V := by rw [hVdef, mul_div_cancel₀ _ hρ.ne']
  have hV0 : 0 ≤ V := by
    have := hGnn Zb hZb.le
    have : 0 ≤ hi := by linarith
    positivity
  obtain ⟨N, hN'⟩ := exists_pow_lt_of_lt_one (mul_pos (mul_pos hlo hγ) hρ)
    (inv_lt_one_of_one_lt₀ hlam)
  have hN : (lam⁻¹) ^ (N + 1) < lo * γ * ρ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (inv_nonneg.2 (by linarith))
      (inv_le_one_of_one_le₀ hlam.le) (Nat.le_succ N)) hN'
  -- Kakutani
  have hne : (stepByStepEx_K N V Zb lo hi).Nonempty :=
    ⟨(fun _ => 0, fun _ => 0, 0, 0, lo), stepByStepEx_mem_K.2
      ⟨fun _ => ⟨by linarith, hV0⟩, fun _ => ⟨le_rfl, hZb.le⟩, ⟨by linarith, hV0⟩,
        ⟨le_rfl, hZb.le⟩, ⟨le_rfl, hlohi⟩⟩⟩
  obtain ⟨x, hxK, hxF⟩ := LeanEconomics.FixedPoint.kakutani
    (stepByStepEx_isCompact_K N V Zb lo hi) (stepByStepEx_convex_K N V Zb lo hi) hne
    (fun x _ => stepByStepEx_F_nonempty (lam := lam) (κ := κ) hcont hZb.le x)
    (fun x hx => stepByStepEx_F_convex hconv
      (hlo.le.trans (stepByStepEx_mem_K.1 hx).2.2.2.2.1))
    (fun x hx => stepByStepEx_F_subset hlam hρ hκ hconv hG0 hGnn hlo hlohi hZb.le hV hx)
    (stepByStepEx_isClosed_graph lam hρ hκ hcont N V Zb lo hi)
  exact ⟨_, _, _, _, _, _, _, _, stepByStepEx_fix_eqm hlam hρ hκ hconv hG0 hγ hGγ hlo hZbG hN
    hhi hlodef hA1 hAG hxK hxF⟩

/-- Existence for quadratic R&D costs `G(z) = az + bz²` (`a, b > 0`), for every `lam > 1`,
`ρ > 0`, `κ > 0`. -/
theorem stepByStep_steadyStateExists_quadratic {lam ρ κ a b : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ)
    (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b) :
    stepByStep_SteadyStateExists lam ρ κ (fun z => a * z + b * z ^ 2) := by
  refine stepByStep_steadyStateExists_holds hlam hρ hκ ?_ (by fun_prop : Continuous
    fun z : ℝ => a * z + b * z ^ 2).continuousOn (by ring) ha (fun x hx => by nlinarith)
    fun B => ⟨(|B| + 1) / b, by positivity, ?_⟩
  · have h1 : ConvexOn ℝ (Ici 0) fun z : ℝ => a * z :=
      (convexOn_id (convex_Ici 0)).smul ha.le
    have h2 : ConvexOn ℝ (Ici 0) fun z : ℝ => b * z ^ 2 := (convexOn_pow 2).smul hb.le
    exact h1.add h2
  · have hz : 0 < (|B| + 1) / b := by positivity
    have e : b * ((|B| + 1) / b) = |B| + 1 := by field_simp
    have hB := le_abs_self B
    nlinarith [mul_pos ha hz]

/-- The R&D cost `stepByStep_instG` of the solved instance has a steady-state equilibrium for
every `lam > 1`, `ρ > 0`, `κ > 0` (not only at `lam = 2`, `ρ = κ = 1/10`). -/
theorem stepByStep_steadyStateExists_instG {lam ρ κ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ)
    (hκ : 0 < κ) : stepByStep_SteadyStateExists lam ρ κ stepByStep_instG :=
  stepByStep_steadyStateExists_quadratic hlam hρ hκ (by norm_num) (by norm_num)

end StepByStepExistence

end Acemoglu.Schumpeterian

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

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

/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/

/-!
# Existence of a steady state with full patent protection (Acemoglu, §14.4, `κ = 0`)

Acemoglu, *Introduction to Modern Economic Growth*, §14.4.3, MS p. 552. Existence of a steady-state
equilibrium at `κ = 0`, by letting `κ ↓ 0` in `stepByStep_steadyStateExists_holds`.

Assumptions: `lam > 1`, `ρ > 0`, `G` convex on `[0, ∞)`, differentiable, `G(0) = 0`,
`γ = G′(0) > 0`, and the *tail condition*: for some `δ > 0`, `xG′(x) − G(x) ≥ (γ + δ)x` for all
large `x`. It holds for quadratic and power costs, and makes `G` superlinear
(`stepByStepK0_superlinear`). It cannot be dropped: `stepByStepK0_cex` has a superlinear `G` with
`xG′(x) − G(x) < γx` for all `x > 0` and no steady state at `κ = 0`.

* `stepByStepK0_omega_lower`: the labour share in every steady state is bounded below by one
  constant for all `κ ∈ [0, 1]`. (At a small `ω` neck-and-neck firms innovate very fast; labour
  market clearing then forces `z₋₁ + κ` to be small, which forces `v₀ − v₋₁ ≤ ω(γ + δ/2)`, too
  small a gap for such a high neck-and-neck rate under the tail condition.)
* `stepByStepK0_uniform`: bounds on `ω`, `z`, `v` and on the support of `μ`, uniform in
  `κ ∈ (0, 1]`.
* `stepByStep_steadyStateExists_noExpiry`: existence at `κ = 0`;
  `stepByStep_steadyStateExists_nonneg`: for every `κ ≥ 0`.
* `stepByStep_positive_growth_exists_noExpiry`: if also `ρG′(0) < 1 − lam⁻¹`, a steady state with
  `g > 0`, `z₋₁ > 0`, `z₀ > 0` exists (and all steady states are of this kind).
* `stepByStep_noExpiry_quadratic`: the case `G(z) = az + bz²`.
-/

namespace Acemoglu.Schumpeterian

open Real Filter Topology Set Finset

section StepByStepNoExpiryExistence

/-! ### Preliminaries -/

/-- The tail condition makes `G` superlinear: `G(x)/x − (γ + δ) log x` is increasing. -/
theorem stepByStepK0_superlinear {G G' : ℝ → ℝ} {c Z : ℝ} (hc : 0 < c)
    (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (htail : ∀ x, Z ≤ x → c * x ≤ x * G' x - G x) (B : ℝ) : ∃ z, 0 < z ∧ B * z < G z := by
  set a := max Z 1 with ha
  have ha1 : 1 ≤ a := le_max_right _ _
  have hder : ∀ x, 0 < x → HasDerivAt (fun x => G x / x - c * log x)
      ((G' x * x - G x * 1) / x ^ 2 - c * x⁻¹) x := fun x hx =>
    ((hGd x hx).div (hasDerivAt_id x) hx.ne').sub ((hasDerivAt_log hx.ne').const_mul c)
  have hmono : MonotoneOn (fun x => G x / x - c * log x) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) (fun x hx => ?_) (fun x hx => ?_)
      fun x hx => ?_
    · exact (hder x (by have := mem_Ici.1 hx; linarith)).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hx
      exact (hder x (by have := mem_Ioi.1 hx; linarith)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      have hxa : a < x := hx
      have hx0 : 0 < x := by linarith
      rw [(hder x hx0).deriv]
      have h := htail x (le_trans (le_max_left _ _) hxa.le)
      have e : (G' x * x - G x * 1) / x ^ 2 - c * x⁻¹ = (x * G' x - G x - c * x) / x ^ 2 := by
        field_simp
      rw [e]
      exact div_nonneg (by linarith) (by positivity)
  set K := G a / a - c * log a with hK
  set w := max a (exp ((|B - K| + 1) / c)) with hw
  have hwa : a ≤ w := le_max_left _ _
  have hw0 : 0 < w := by linarith
  refine ⟨w, hw0, ?_⟩
  have h1 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hwa) hwa
  simp only at h1
  have h2 : (|B - K| + 1) / c ≤ log w := (le_log_iff_exp_le hw0).2 (le_max_right _ _)
  rw [div_le_iff₀ hc] at h2
  have h3 := le_abs_self (B - K)
  rw [← lt_div_iff₀ hw0]
  linarith

/-- Superlinearity and convexity: `G(x) ≥ Bx` for all large `x`. -/
theorem stepByStepK0_eventually_ge {G : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0)
    {B a x : ℝ} (ha : 0 < a) (haG : B * a < G a) (hx : a ≤ x) : B * x ≤ G x := by
  have h := stepByStepEx_ratio hconv hG0 ha hx
  have hx0 : 0 < x := lt_of_lt_of_le ha hx
  have h1 := mul_lt_mul_of_pos_right haG hx0
  have h2 : a * (B * x) ≤ a * G x := by nlinarith
  exact le_of_mul_le_mul_left h2 ha

/-- Followers do no more R&D than neck-and-neck firms: `z₋₁ ≤ z₀` (Proposition 14.13, here
without strict convexity of `G`). -/
theorem stepByStepK0_follower_le_neck {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω) (hγ : 0 < γ)
    (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) : zm1 ≤ z 0 := by
  rcases eq_or_lt_of_le hV.2.2.1.1 with h0 | h0
  · rw [(stepByStepK0_neck_zero hlam hρ hκ hω hγ hG0 hGγ hV h0.symm).2.2, ← h0]
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨hv0, -, -, -, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have he := hV.2.1
  rw [stepByStep_neckObj] at he
  have hG : 0 < ω * G (z 0) := mul_pos hω (lt_of_lt_of_le (mul_pos hγ h0) (hGγ _ h0.le))
  have hcmp : v 0 - vm1 < v 1 - v 0 := by
    have : z 0 * (v 0 - vm1) < z 0 * (v 1 - v 0) := by nlinarith [mul_nonneg hρ.le hv0]
    exact lt_of_mul_lt_mul_left this h0.le
  refine stepByStep_policy_mono (G := G) (ω := ω) (K := κ * (v 0 - vm1))
    (K' := z 0 * (vm1 - v 0)) (fun x => ?_) (fun x => ?_) hV.2.2.2.2 hV.2.2.1 hcmp
  · unfold stepByStep_followerObj; ring
  · unfold stepByStep_neckObj; ring

/-! ### A lower bound on the labour share, uniform in `κ` -/

/-- **The labour share is bounded away from zero uniformly in `κ ∈ [0, 1]`** under the tail
condition `xG′(x) − G(x) ≥ (γ + δ)x` for `x ≥ Z`. -/
theorem stepByStepK0_omega_lower {lam ρ γ δ Z : ℝ} {G G' : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hδ : 0 < δ) (htail : ∀ x, Z ≤ x → (γ + δ) * x ≤ x * G' x - G x) :
    ∃ lo, 0 < lo ∧ ∀ (κ : ℝ) (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
      0 ≤ κ → κ ≤ 1 → definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω g → lo ≤ ω := by
  have hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x := fun x hx => stepByStepK0_G_ge hconv hG0 hd hx
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  -- `G(t) ≤ (γ + δ/4)t` at some `t ∈ (0, 1]`
  obtain ⟨t, ht0, ht1, htG⟩ : ∃ t, 0 < t ∧ t ≤ 1 ∧ G t ≤ (γ + δ / 4) * t := by
    have h1 := (stepByStepK0_tendsto_ratio hG0 hd).eventually
      (gt_mem_nhds (by linarith : γ < γ + δ / 4))
    obtain ⟨t, ht, ht'⟩ := (h1.and (Ioc_mem_nhdsGT one_pos)).exists
    exact ⟨t, ht'.1, ht'.2, ((div_lt_iff₀ ht'.1).1 ht).le⟩
  -- `G(x) ≥ (4/t)x` for `x ≥ A`
  obtain ⟨A, hA0, hAG⟩ := stepByStepK0_superlinear (by linarith : 0 < γ + δ) hGd htail (4 / t)
  set M := max (max A Z) (4 * (ρ + 1) * (γ + δ) / δ) with hM
  have hMA : A ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMZ : Z ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMδ : 4 * (ρ + 1) * (γ + δ) ≤ M * δ := by
    rw [← div_le_iff₀ hδ]; exact le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le hA0 hMA
  have ha : 0 < 1 - lam⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hlam)
  have hGM : 0 < G (M + 1) := lt_of_lt_of_le (by positivity) (hGγ (M + 1) (by linarith))
  set lo := min (1 / 2) ((1 - lam⁻¹) / (2 * ((ρ + 1 + 2 * M) * G (M + 1)))) with hlo
  have hden : 0 < (ρ + 1 + 2 * M) * G (M + 1) := mul_pos (by linarith) hGM
  refine ⟨lo, lt_min (by norm_num) (by positivity), ?_⟩
  intro κ N μ v vm1 z zm1 ω g hκ hκ1 h
  obtain ⟨hμ, hV, -, ⟨hω, hL⟩, -⟩ := h
  by_contra hlt
  push Not at hlt
  have hω1 : ω < 1 / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hω2 : ω * (2 * ((ρ + 1 + 2 * M) * G (M + 1))) < 1 - lam⁻¹ := by
    rw [← lt_div_iff₀ (by positivity)]; exact lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨hv0, hvm1, hfv, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have hzle := stepByStepK0_follower_le_neck hlam hρ hκ hω hγ hG0 hGγ hV
  have hz0 := hV.2.2.1.1
  have hzm := hV.2.2.2.2.1
  have hE0 : 0 ≤ v 0 - vm1 := by linarith
  have e0 := hV.2.1
  have em := hV.2.2.2.1
  simp only [stepByStep_neckObj] at e0
  simp only [stepByStep_followerObj] at em
  have hcost0 := mul_nonneg hω.le (hGnn _ hz0)
  have hcostm := mul_nonneg hω.le (hGnn _ hzm)
  have hD0 : 0 < v 1 - v 0 := sub_pos.2 (hmono Nat.zero_lt_one)
  -- the neck-and-neck rate exceeds `M`
  have hzM : M < z 0 := by
    by_contra hc
    push Not at hc
    have e1 := (hV.1 1 le_rfl).2.2 0 le_rfl
    rw [← (hV.1 1 le_rfl).1] at e1
    simp only [stepByStep_leaderObj, stepByStep_profit, hG0, pow_one] at e1
    have h1 : 1 - lam⁻¹ ≤ (ρ + (zm1 + κ) + z 0) * (v 1 - v 0) := by
      nlinarith [mul_nonneg hz0 hE0]
    have h2 := hV.2.2.1.2 (z 0 + 1) (by linarith)
    simp only [stepByStep_neckObj] at h2
    have h3 : v 1 - v 0 ≤ ω * G (M + 1) := by
      have := mul_le_mul_of_nonneg_left (stepByStepEx_G_le hconv hG0 hGnn
        (⟨by linarith, by linarith⟩ : z 0 + 1 ∈ Icc 0 (M + 1))) hω.le
      linarith
    have h4 : (ρ + (zm1 + κ) + z 0) * (v 1 - v 0) ≤ (ρ + 1 + 2 * M) * (ω * G (M + 1)) :=
      mul_le_mul (by linarith) h3 hD0.le (by linarith)
    linarith
  -- labour market clearing makes `c = z₋₁ + κ` small
  have hterm : ∀ n, 0 ≤ μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) := by
    intro n
    refine mul_nonneg (hμ.1 n) (add_nonneg (inv_nonneg.2 (mul_nonneg hω.le
      (pow_nonneg (by linarith) n))) ?_)
    unfold stepByStep_rdLabour
    split_ifs with hn
    · exact mul_nonneg zero_le_two (hGnn _ hz0)
    · exact add_nonneg (hGnn _ (hV.1 n (by omega)).2.1) (hGnn _ hzm)
  have hL0 := Finset.single_le_sum (fun n _ => hterm n) (Finset.mem_range.2 (Nat.succ_pos N))
  rw [hL] at hL0
  simp only [stepByStep_rdLabour, ite_true, pow_zero, mul_one] at hL0
  have hμ0 := hμ.1 0
  have hμω : μ 0 ≤ 1 / 2 := by
    have h1 : μ 0 * ω⁻¹ ≤ 1 := by linarith [mul_nonneg hμ0 (hGnn _ hz0)]
    rw [← div_eq_mul_inv, div_le_one hω] at h1
    linarith
  have h102 := equation_14_102 hμ
  have hct : zm1 + κ ≤ t / 2 := by
    have h1 := stepByStepK0_eventually_ge hconv hG0 hA0 hAG (le_trans hMA hzM.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hμ0
    have h3 : 0 ≤ μ 0 * ω⁻¹ := mul_nonneg hμ0 (inv_nonneg.2 hω.le)
    have h4 : 4 / t * (2 * z 0 * μ 0) ≤ 1 := by linarith
    rw [h102, div_mul_eq_mul_div, div_le_one ht0] at h4
    linarith [mul_nonneg (sub_nonneg.2 hμω) (add_nonneg hzm hκ)]
  -- hence the follower's increment is at most `ω(γ + δ/2)`
  have hE : v 0 - vm1 ≤ ω * (γ + δ / 2) := by
    have h1 := hV.2.2.2.2.2 t ht0.le
    simp only [stepByStep_followerObj] at h1
    have h2 := mul_le_mul_of_nonneg_left htG hω.le
    have h3 := mul_le_mul_of_nonneg_left (hGγ zm1 hzm) hω.le
    have hs : 0 < t - zm1 := by linarith
    have h4 : (t - zm1) * (v 0 - vm1) ≤ (t - zm1) * (ω * (γ + δ / 2)) := by
      have h5 : 0 ≤ ω * δ * (t / 2 - zm1) :=
        mul_nonneg (mul_nonneg hω.le hδ.le) (by linarith)
      linarith
    exact le_of_mul_le_mul_left h4 hs
  -- contradiction with the tail condition at `z₀`
  have hz0p : 0 < z 0 := by linarith
  have hNo : ∀ x, stepByStep_neckObj ω G v vm1 (z 0) x =
      z 0 * (vm1 - v 0) + x * (v 1 - v 0) - ω * G x :=
    fun x => by unfold stepByStep_neckObj; ring
  have hfoc := equation_14_97 hNo hV.2.2.1 hz0p (hGd _ hz0p)
  rw [hfoc] at e0
  have h1 := mul_le_mul_of_nonneg_left (htail (z 0) (le_trans hMZ hzM.le)) hω.le
  have h2 : ω * ((γ + δ) * z 0) ≤ (ρ + (zm1 + κ) + z 0) * (v 0 - vm1) := by linarith
  have h3 : (ρ + (zm1 + κ) + z 0) * (v 0 - vm1) ≤ (ρ + 1 + z 0) * (ω * (γ + δ / 2)) :=
    mul_le_mul (by linarith) hE hE0 (by linarith)
  have h4 : ω * ((γ + δ) * z 0) ≤ ω * ((ρ + 1 + z 0) * (γ + δ / 2)) := by linarith
  have h5 := le_of_mul_le_mul_left h4 hω
  have h6 := mul_lt_mul_of_pos_right hzM hδ
  linarith [mul_pos (by linarith : 0 < ρ + 1) hδ, mul_pos (by linarith : 0 < ρ + 1) hγ]

/-! ### Uniform bounds and the limit `κ ↓ 0` -/

/-- Increments are at most `1/(ρn)`: they decrease from `n = 1` on and sum to at most `1/ρ`. -/
theorem stepByStepK0_increment_bound {lam ρ κ ω γ : ℝ} {G : ℝ → ℝ} {v : ℕ → ℝ} {vm1 : ℝ}
    {z : ℕ → ℝ} {zm1 : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hω : 0 < ω)
    (hγ : 0 < γ) (hG0 : G 0 = 0) (hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x)
    (hV : stepByStep_IsValueSystem lam ρ κ ω G v vm1 z zm1) (hbdd : BddAbove (range v)) (n : ℕ) :
    ((n : ℝ) + 1) * (v (n + 2) - v (n + 1)) ≤ 1 / ρ := by
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨hv0, -, -, hmono, -⟩ := proposition_14_11 hlam hρ hκ hω.le hG0 hGnn hV
  have hb := (proposition_14_11_bound hlam hρ hκ hω hγ hG0 hGγ hV hbdd).1
  have hdec := fun m (hm : 1 ≤ m) =>
    stepByStep_increments_decreasing hlam hρ hκ hω.le hG0 hGnn hV hbdd hm
  have key : ((n : ℝ) + 1) * (v (n + 2) - v (n + 1)) ≤ v (n + 2) - v 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hdec (n + 1) (by omega)
      have h2 : ((n : ℝ) + 1) * (v (n + 3) - v (n + 2)) ≤
          ((n : ℝ) + 1) * (v (n + 2) - v (n + 1)) :=
        mul_le_mul_of_nonneg_left h1.le (by positivity)
      push_cast
      change ((n : ℝ) + 1 + 1) * (v (n + 3) - v (n + 2)) ≤ v (n + 3) - v 1
      linarith
  have h1 : 0 ≤ v 1 := hv0.trans (hmono Nat.zero_lt_one).le
  linarith [hb (n + 2)]

/-- **Bounds uniform in `κ ∈ (0, 1]`**: there are `lo > 0`, `Zb`, `hi` and `n₀` such that every
steady state with `0 < κ ≤ 1` is a steady state with gap support `{0, …, n₀}`, `ω ∈ [lo, hi]`,
all R&D rates in `[0, Zb]` and all values in `[0, 1/ρ]`. -/
theorem stepByStepK0_uniform {lam ρ γ δ Z : ℝ} {G G' : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hδ : 0 < δ) (htail : ∀ x, Z ≤ x → (γ + δ) * x ≤ x * G' x - G x) :
    ∃ (lo hi Zb : ℝ) (n₀ : ℕ), 0 < lo ∧
      ∀ (κ : ℝ) (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
        0 < κ → κ ≤ 1 → definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω g →
        stepByStep_IsStationaryDist κ zm1 z n₀ μ ∧ stepByStep_LabourClears lam ω G z zm1 n₀ μ ∧
        (∀ n, μ n ∈ Icc (0 : ℝ) 1) ∧ (∀ n, v n ∈ Icc (0 : ℝ) (1 / ρ)) ∧ vm1 ∈ Icc (0 : ℝ) (1 / ρ) ∧
        (∀ n, z n ∈ Icc 0 Zb) ∧ zm1 ∈ Icc 0 Zb ∧ ω ∈ Icc lo hi := by
  have hGγ : ∀ x, 0 ≤ x → γ * x ≤ G x := fun x hx => stepByStepK0_G_ge hconv hG0 hd hx
  have hGnn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => le_trans (mul_nonneg hγ.le hx) (hGγ x hx)
  obtain ⟨lo, hlo, hlow⟩ := stepByStepK0_omega_lower hlam hρ hconv hG0 hγ hd hGd hδ htail
  obtain ⟨Zb, hZb, hZbG⟩ := stepByStepK0_superlinear (by linarith : 0 < γ + δ) hGd htail
    (1 / (ρ * lo))
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / (ρ * (lo * γ)))
  refine ⟨lo, 1 + 2 * (Zb / ρ), Zb, n₁ + 1, hlo, ?_⟩
  intro κ N μ v vm1 z zm1 ω g hκ hκ1 h
  have hωlo := hlow κ N μ v vm1 z zm1 ω g hκ.le hκ1 h
  obtain ⟨hμ, hV, hbdd, ⟨hω, hL⟩, -⟩ := h
  obtain ⟨hv0, hvm1, hfv, hmono, -⟩ := proposition_14_11 hlam hρ hκ.le hω.le hG0 hGnn hV
  have hb := (proposition_14_11_bound hlam hρ hκ.le hω hγ hG0 hGγ hV hbdd).1
  have hvn : ∀ n, 0 ≤ v n := fun n => hv0.trans (hmono.monotone (Nat.zero_le n))
  have hzm := hV.2.2.2.2.1
  have hz : ∀ n, 0 ≤ z n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hV.2.2.1.1
    · exact (hV.1 n hn).2.1
  have hopt : ∀ n w, 0 ≤ w →
      w * (v (n + 1) - v n) - ω * G w ≤ z n * (v (n + 1) - v n) - ω * G (z n) := by
    intro n w hw
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := hV.2.2.1.2 w hw
      simp only [stepByStep_neckObj, zero_add] at this ⊢
      linarith
    · have := (hV.1 n hn).2.2 w hw
      simp only [stepByStep_leaderObj] at this
      linarith
  have hoptm : ∀ w, 0 ≤ w → w * (v 0 - vm1) - ω * G w ≤ zm1 * (v 0 - vm1) - ω * G zm1 := by
    intro w hw
    have := hV.2.2.2.2.2 w hw
    simp only [stepByStep_followerObj] at this
    linarith
  -- bounds on R&D rates and costs, from `ωG(x) ≤ xΔ ≤ x/ρ`
  have hbound : ∀ x Δ, 0 ≤ x → Δ ≤ 1 / ρ → 0 ≤ x * Δ - ω * G x → x ≤ Zb ∧ ω * G x ≤ Zb / ρ := by
    intro x Δ hx hΔ hs
    have h1 : ω * G x ≤ x * (1 / ρ) := by linarith [mul_le_mul_of_nonneg_left hΔ hx]
    have hxZ : x ≤ Zb := by
      by_contra hc
      push Not at hc
      have hx0 : 0 < x := lt_trans hZb hc
      have h2 := stepByStepEx_ratio hconv hG0 hZb hc.le
      have h3 := mul_lt_mul_of_pos_right hZbG hx0
      have h4 : Zb * (1 / (ρ * lo) * x) < Zb * G x := by nlinarith
      have h5 := lt_of_mul_lt_mul_left h4 hZb.le
      have h6 := mul_lt_mul_of_pos_left h5 hlo
      have h7 : lo * (1 / (ρ * lo) * x) = x * (1 / ρ) := by field_simp
      have h8 := mul_le_mul_of_nonneg_right hωlo (hGnn x hx)
      linarith
    refine ⟨hxZ, h1.trans ?_⟩
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hxZ hρ.le
  have hZn : ∀ n, z n ≤ Zb ∧ ω * G (z n) ≤ Zb / ρ := fun n =>
    hbound (z n) (v (n + 1) - v n) (hz n) (by linarith [hb (n + 1), hvn n]) (by
      have := hopt n 0 le_rfl
      simp only [zero_mul, hG0, mul_zero, sub_zero] at this
      exact this)
  have hZm : zm1 ≤ Zb ∧ ω * G zm1 ≤ Zb / ρ :=
    hbound zm1 (v 0 - vm1) hzm (by linarith [hb 0]) (by
      have := hoptm 0 le_rfl
      simp only [zero_mul, hG0, mul_zero, sub_zero] at this
      exact this)
  -- no R&D from gap `n₁ + 1` on
  have hzz : ∀ n, n₁ + 1 ≤ n → z n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : (n₁ : ℝ) ≤ k := by exact_mod_cast (by omega : n₁ ≤ k)
    have h1 := stepByStepK0_increment_bound hlam hρ hκ.le hω hγ hG0 hGγ hV hbdd k
    have hlt : v (k + 1 + 1) - v (k + 1) < lo * γ := by
      by_contra hc
      push Not at hc
      have h2 : 1 < n₁ * (ρ * (lo * γ)) := (div_lt_iff₀ (by positivity)).1 hn₁
      have h3 : ((k : ℝ) + 1) * (lo * γ) ≤ 1 / ρ :=
        (mul_le_mul_of_nonneg_left hc (by positivity)).trans h1
      rw [le_div_iff₀ hρ] at h3
      have h4 : (n₁ : ℝ) * (lo * γ * ρ) ≤ (k + 1) * (lo * γ * ρ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    by_contra hne
    have hpos : 0 < z (k + 1) := lt_of_le_of_ne (hz _) (Ne.symm hne)
    have h0 := hopt (k + 1) 0 le_rfl
    simp only [zero_mul, hG0, mul_zero, sub_zero] at h0
    have h2 := mul_le_mul hωlo (hGγ _ hpos.le) (by positivity) hω.le
    have h3 := mul_lt_mul_of_pos_left hlt hpos
    linarith
  have hsupp : ∀ n, n₁ + 1 < n → μ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := hμ.2.2.2.1 k (by omega)
    rw [hzz k (by omega), zero_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_left (ne_of_gt ?_)
    linarith [hz (k + 1)]
  have hsum : ∀ f : ℕ → ℝ, (∀ n, μ n = 0 → f n = 0) →
      ∑ n ∈ range (N + 1), f n = ∑ n ∈ range (n₁ + 1 + 1), f n := by
    intro f hf
    have e : ∀ K L : ℕ, K ≤ L → (∀ n, K < n → μ n = 0) →
        ∑ n ∈ range (K + 1), f n = ∑ n ∈ range (L + 1), f n := by
      intro K L hKL hK
      refine Finset.sum_subset (fun n hn => ?_) fun n _ hn => hf n (hK n ?_)
      · have := Finset.mem_range.1 hn
        exact Finset.mem_range.2 (by omega)
      · have : ¬ n < K + 1 := fun h => hn (Finset.mem_range.2 h)
        omega
    rw [e N (max N (n₁ + 1)) (le_max_left _ _) hμ.2.1,
      ← e (n₁ + 1) (max N (n₁ + 1)) (le_max_right _ _) hsupp]
  have hsum1 : ∑ n ∈ range (n₁ + 1 + 1), μ n = 1 := by
    rw [← hsum μ fun _ h => h]; exact hμ.2.2.1
  have hL' : ∑ n ∈ range (n₁ + 1 + 1),
      μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) = 1 := by
    rw [← hsum _ fun n h => by rw [h, zero_mul]]; exact hL
  have hωhi : ω ≤ 1 + 2 * (Zb / ρ) := by
    have h1 : ω * ∑ n ∈ range (n₁ + 1 + 1),
        μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n) ≤
        ∑ n ∈ range (n₁ + 1 + 1), μ n * (1 + 2 * (Zb / ρ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have e : ω * (μ n * ((ω * lam ^ n)⁻¹ + stepByStep_rdLabour G z zm1 n)) =
          μ n * ((lam ^ n)⁻¹ + ω * stepByStep_rdLabour G z zm1 n) := by
        have : (0 : ℝ) < lam ^ n := pow_pos (by linarith) n
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left (add_le_add
        (inv_le_one_of_one_le₀ (one_le_pow₀ hlam.le)) ?_) (hμ.1 n)
      unfold stepByStep_rdLabour
      split_ifs
      · linarith [(hZn 0).2]
      · linarith [(hZn n).2, hZm.2]
    rw [hL', mul_one, ← Finset.sum_mul, hsum1, one_mul] at h1
    exact h1
  refine ⟨⟨hμ.1, hsupp, hsum1, hμ.2.2.2.1, hμ.2.2.2.2⟩, ⟨hω, hL'⟩, fun n => ⟨hμ.1 n, ?_⟩,
    fun n => ⟨hvn n, hb n⟩, ⟨hvm1, hfv.trans (hb 0)⟩, fun n => ⟨hz n, (hZn n).1⟩,
    ⟨hzm, hZm.1⟩, ⟨hωlo, hωhi⟩⟩
  by_cases hn : n < n₁ + 1 + 1
  · rw [← hsum1]
    exact Finset.single_le_sum (fun k _ => hμ.1 k) (Finset.mem_range.2 hn)
  · rw [hsupp n (by omega)]; exact zero_le_one

/-- `G` is continuous on `[0, ∞)` along sequences of nonnegative rates. -/
theorem stepByStepK0_tendsto_G {G : ℝ → ℝ} (hcont : ContinuousOn G (Ici 0)) {u : ℕ → ℝ} {x : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hx : 0 ≤ x) (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k => G (u k)) atTop (𝓝 (G x)) :=
  (hcont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hu⟩)

/-- **Closedness of the steady-state conditions.** Pointwise limits, as `κₖ → κ`, of steady states
with a common gap support and `ω` bounded away from zero are steady states. -/
theorem stepByStepK0_limit {lam ρ κ lo Vb : ℝ} {G : ℝ → ℝ} (hlam : 1 < lam)
    (hcont : ContinuousOn G (Ici 0)) (hlo : 0 < lo) {N : ℕ} {κs vm1s zm1s ωs : ℕ → ℝ}
    {μs vs zs : ℕ → ℕ → ℝ}
    (hμ : ∀ k, stepByStep_IsStationaryDist (κs k) (zm1s k) (zs k) N (μs k))
    (hV : ∀ k, stepByStep_IsValueSystem lam ρ (κs k) (ωs k) G (vs k) (vm1s k) (zs k) (zm1s k))
    (hL : ∀ k, stepByStep_LabourClears lam (ωs k) G (zs k) (zm1s k) N (μs k))
    (hω : ∀ k, lo ≤ ωs k) (hvb : ∀ k n, vs k n ≤ Vb) {μ v z : ℕ → ℝ} {vm1 zm1 ω : ℝ}
    (tκ : Tendsto κs atTop (𝓝 κ)) (tμ : ∀ n, Tendsto (fun k => μs k n) atTop (𝓝 (μ n)))
    (tv : ∀ n, Tendsto (fun k => vs k n) atTop (𝓝 (v n)))
    (tz : ∀ n, Tendsto (fun k => zs k n) atTop (𝓝 (z n)))
    (tvm : Tendsto vm1s atTop (𝓝 vm1)) (tzm : Tendsto zm1s atTop (𝓝 zm1))
    (tω : Tendsto ωs atTop (𝓝 ω)) :
    definition_14_1 lam ρ κ G N μ v vm1 z zm1 ω (stepByStep_growthRate lam z N μ) := by
  have hzs : ∀ n k, 0 ≤ zs k n := fun n k => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (hV k).2.2.1.1
    · exact ((hV k).1 n hn).2.1
  have hzms : ∀ k, 0 ≤ zm1s k := fun k => (hV k).2.2.2.2.1
  have hz : ∀ n, 0 ≤ z n := fun n => ge_of_tendsto' (tz n) (hzs n)
  have hzm : 0 ≤ zm1 := ge_of_tendsto' tzm hzms
  have hωl : lo ≤ ω := ge_of_tendsto' tω hω
  have hω0 : 0 < ω := lt_of_lt_of_le hlo hωl
  have tG : ∀ n, Tendsto (fun k => G (zs k n)) atTop (𝓝 (G (z n))) := fun n =>
    stepByStepK0_tendsto_G hcont (hzs n) (hz n) (tz n)
  have tGm : Tendsto (fun k => G (zm1s k)) atTop (𝓝 (G zm1)) :=
    stepByStepK0_tendsto_G hcont hzms hzm tzm
  -- limits of the three objectives, for rates `w k → w'` with converging costs
  have tL : ∀ n (w : ℕ → ℝ) (w' : ℝ), Tendsto w atTop (𝓝 w') →
      Tendsto (fun k => G (w k)) atTop (𝓝 (G w')) →
      Tendsto (fun k => stepByStep_leaderObj lam (ωs k) (zm1s k + κs k) G (vs k) n (w k)) atTop
        (𝓝 (stepByStep_leaderObj lam ω (zm1 + κ) G v n w')) := fun n w w' hw hGw =>
    ((tendsto_const_nhds.sub (tω.mul hGw)).add (hw.mul ((tv (n + 1)).sub (tv n)))).add
      ((tzm.add tκ).mul ((tv 0).sub (tv n)))
  have tN : ∀ (w : ℕ → ℝ) (w' : ℝ), Tendsto w atTop (𝓝 w') →
      Tendsto (fun k => G (w k)) atTop (𝓝 (G w')) →
      Tendsto (fun k => stepByStep_neckObj (ωs k) G (vs k) (vm1s k) (zs k 0) (w k)) atTop
        (𝓝 (stepByStep_neckObj ω G v vm1 (z 0) w')) := fun w w' hw hGw =>
    ((tω.mul hGw).neg.add (hw.mul ((tv 1).sub (tv 0)))).add ((tz 0).mul (tvm.sub (tv 0)))
  have tF : ∀ (w : ℕ → ℝ) (w' : ℝ), Tendsto w atTop (𝓝 w') →
      Tendsto (fun k => G (w k)) atTop (𝓝 (G w')) →
      Tendsto (fun k => stepByStep_followerObj (ωs k) (κs k) G (vs k) (vm1s k) (w k)) atTop
        (𝓝 (stepByStep_followerObj ω κ G v vm1 w')) := fun w w' hw hGw =>
    (tω.mul hGw).neg.add ((hw.add tκ).mul ((tv 0).sub tvm))
  refine ⟨⟨fun n => ge_of_tendsto' (tμ n) fun k => (hμ k).1 n, fun n hn => ?_, ?_, fun n hn => ?_,
    ?_⟩, ⟨fun n hn => ⟨?_, hz n, fun w hw => ?_⟩, ?_, ⟨hz 0, fun w hw => ?_⟩, ?_,
      ⟨hzm, fun w hw => ?_⟩⟩, ⟨Vb, ?_⟩, ⟨hω0, ?_⟩, rfl⟩
  · exact tendsto_nhds_unique (tμ n) (tendsto_const_nhds.congr fun k => ((hμ k).2.1 n hn).symm)
  · exact tendsto_nhds_unique (tendsto_finsetSum _ fun n _ => tμ n)
      (tendsto_const_nhds.congr fun k => (hμ k).2.2.1.symm)
  · exact tendsto_nhds_unique ((((tz (n + 1)).add tzm).add tκ).mul (tμ (n + 1)))
      (((tz n).mul (tμ n)).congr fun k => ((hμ k).2.2.2.1 n hn).symm)
  · exact tendsto_nhds_unique ((((tz 1).add tzm).add tκ).mul (tμ 1))
      (((tendsto_const_nhds.mul (tz 0)).mul (tμ 0)).congr fun k => ((hμ k).2.2.2.2).symm)
  · exact tendsto_nhds_unique (tendsto_const_nhds.mul (tv n))
      ((tL n _ _ (tz n) (tG n)).congr fun k => ((hV k).1 n hn).1.symm)
  · exact le_of_tendsto_of_tendsto' (tL n _ _ tendsto_const_nhds tendsto_const_nhds)
      (tL n _ _ (tz n) (tG n)) fun k => ((hV k).1 n hn).2.2 w hw
  · exact tendsto_nhds_unique (tendsto_const_nhds.mul (tv 0))
      ((tN _ _ (tz 0) (tG 0)).congr fun k => (hV k).2.1.symm)
  · exact le_of_tendsto_of_tendsto' (tN _ _ tendsto_const_nhds tendsto_const_nhds)
      (tN _ _ (tz 0) (tG 0)) fun k => (hV k).2.2.1.2 w hw
  · exact tendsto_nhds_unique (tendsto_const_nhds.mul tvm)
      ((tF _ _ tzm tGm).congr fun k => (hV k).2.2.2.1.symm)
  · exact le_of_tendsto_of_tendsto' (tF _ _ tendsto_const_nhds tendsto_const_nhds)
      (tF _ _ tzm tGm) fun k => (hV k).2.2.2.2.2 w hw
  · rintro _ ⟨n, rfl⟩
    exact le_of_tendsto' (tv n) fun k => hvb k n
  · refine tendsto_nhds_unique (tendsto_finsetSum _ fun n _ => (tμ n).mul
      (((tω.mul tendsto_const_nhds).inv₀ ?_).add ?_))
      (tendsto_const_nhds.congr fun k => (hL k).2.symm)
    · exact (mul_pos hω0 (pow_pos (by linarith) n)).ne'
    · unfold stepByStep_rdLabour
      split_ifs
      · exact tendsto_const_nhds.mul (tG 0)
      · exact (tG n).add tGm

/-! ### Existence -/

/-- **Existence of a steady-state equilibrium with full patent protection** (`κ = 0`; Acemoglu,
§14.4.3, MS p. 552): for `lam > 1`, `ρ > 0` and `G` convex and differentiable on `[0, ∞)`,
`G(0) = 0`, `γ = G′(0) > 0`, with `xG′(x) − G(x) ≥ (γ + δ)x` for all large `x` and some `δ > 0`.
Limit of the equilibria at `κ = 1/(k + 1)`. The equilibrium found can be the no-R&D one when
`1 − lam⁻¹ ≤ ργ`; otherwise see `stepByStep_positive_growth_exists_noExpiry`. -/
theorem stepByStep_steadyStateExists_noExpiry {lam ρ γ δ Z : ℝ} {G G' : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hδ : 0 < δ) (htail : ∀ x, Z ≤ x → (γ + δ) * x ≤ x * G' x - G x) :
    stepByStep_SteadyStateExists lam ρ 0 G := by
  have hcont : ContinuousOn G (Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.1 hx) with h | h
    · rw [← h]; exact hd.continuousWithinAt
    · exact (hGd x h).continuousAt.continuousWithinAt
  obtain ⟨lo, hi, Zb, n₀, hlo, H⟩ := stepByStepK0_uniform hlam hρ hconv hG0 hγ hd hGd hδ htail
  have hκpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hκle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  choose Ns μs vs vm1s zs zm1s ωs gs hs using fun k : ℕ =>
    stepByStep_steadyStateExists_holds hlam hρ (hκpos k) hconv hcont hG0 hγ
      (fun x hx => stepByStepK0_G_ge hconv hG0 hd hx)
      (stepByStepK0_superlinear (by linarith : 0 < γ + δ) hGd htail)
  have B := fun k => H _ _ _ _ _ _ _ _ _ (hκpos k) (hκle k) (hs k)
  -- a compact set containing all these equilibria
  set K : Set ((ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ × ℝ × ℝ) :=
    (univ.pi fun _ => Icc 0 1) ×ˢ (univ.pi fun _ => Icc 0 (1 / ρ)) ×ˢ (univ.pi fun _ => Icc 0 Zb) ×ˢ
      Icc 0 (1 / ρ) ×ˢ Icc 0 Zb ×ˢ Icc lo hi with hK
  have hKc : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod ((isCompact_univ_pi fun _ =>
      isCompact_Icc).prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  have hmem : ∀ k, (μs k, vs k, zs k, vm1s k, zm1s k, ωs k) ∈ K := by
    intro k
    obtain ⟨-, -, b1, b2, b3, b4, b5, b6⟩ := B k
    exact ⟨fun n _ => b1 n, fun n _ => b2 n, fun n _ => b4 n, b3, b5, b6⟩
  obtain ⟨⟨μ, v, z, vm1, zm1, ω⟩, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  have l1 := (Prod.tendsto_iff _ _).1 hlim
  have l2 := (Prod.tendsto_iff _ _).1 l1.2
  have l3 := (Prod.tendsto_iff _ _).1 l2.2
  have l4 := (Prod.tendsto_iff _ _).1 l3.2
  have l5 := (Prod.tendsto_iff _ _).1 l4.2
  have tκ : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  exact ⟨_, _, _, _, _, _, _, _, stepByStepK0_limit (ρ := ρ) (Vb := 1 / ρ) hlam hcont hlo
    (fun k => (B (φ k)).1) (fun k => (hs (φ k)).2.1) (fun k => (B (φ k)).2.1)
    (fun k => (B (φ k)).2.2.2.2.2.2.2.1) (fun k n => ((B (φ k)).2.2.2.1 n).2) tκ
    (tendsto_pi_nhds.1 l1.1) (tendsto_pi_nhds.1 l2.1) (tendsto_pi_nhds.1 l3.1) l4.1 l5.1 l5.2⟩

/-- **Existence for every `κ ≥ 0`** under the same conditions. -/
theorem stepByStep_steadyStateExists_nonneg {lam ρ κ γ δ Z : ℝ} {G G' : ℝ → ℝ} (hlam : 1 < lam)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hδ : 0 < δ) (htail : ∀ x, Z ≤ x → (γ + δ) * x ≤ x * G' x - G x) :
    stepByStep_SteadyStateExists lam ρ κ G := by
  rcases eq_or_lt_of_le hκ with h | h
  · rw [← h]
    exact stepByStep_steadyStateExists_noExpiry hlam hρ hconv hG0 hγ hd hGd hδ htail
  · refine stepByStep_steadyStateExists_holds hlam hρ h hconv (fun x hx => ?_) hG0 hγ
      (fun x hx => stepByStepK0_G_ge hconv hG0 hd hx)
      (stepByStepK0_superlinear (by linarith : 0 < γ + δ) hGd htail)
    rcases eq_or_lt_of_le (mem_Ici.1 hx) with h0 | h0
    · rw [← h0]; exact hd.continuousWithinAt
    · exact (hGd x h0).continuousAt.continuousWithinAt

/-- **Existence of a growing steady state with full patent protection** (`κ = 0`): if moreover
`ρG′(0) < 1 − lam⁻¹`, there is a steady-state equilibrium with `g > 0`, in which followers and
neck-and-neck firms do R&D and a positive share of industries is neck and neck. (By
`stepByStepK0_positive_growth` every steady state is then of this kind.) -/
theorem stepByStep_positive_growth_exists_noExpiry {lam ρ γ δ Z : ℝ} {G G' : ℝ → ℝ}
    (hlam : 1 < lam) (hρ : 0 < ρ) (hconv : ConvexOn ℝ (Ici 0) G) (hG0 : G 0 = 0) (hγ : 0 < γ)
    (hd : HasDerivWithinAt G γ (Ici 0) 0) (hGd : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    (hδ : 0 < δ) (htail : ∀ x, Z ≤ x → (γ + δ) * x ≤ x * G' x - G x)
    (hcond : ρ * γ < 1 - lam⁻¹) :
    ∃ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
      definition_14_1 lam ρ 0 G N μ v vm1 z zm1 ω g ∧ 0 < g ∧ 0 < zm1 ∧ 0 < z 0 ∧ 0 < μ 0 := by
  obtain ⟨N, μ, v, vm1, z, zm1, ω, g, h⟩ :=
    stepByStep_steadyStateExists_noExpiry hlam hρ hconv hG0 hγ hd hGd hδ htail
  obtain ⟨h1, h2, h3, h4⟩ := stepByStepK0_positive_growth hlam hρ le_rfl hconv hG0 hγ hd
    (by rwa [add_zero]) h
  exact ⟨N, μ, v, vm1, z, zm1, ω, g, h, h1, h4 rfl, h2, h3⟩

/-- **Quadratic R&D costs** `G(z) = az + bz²` (`a, b > 0`) with `κ = 0`: a steady state always
exists; one with zero growth exists iff `1 − lam⁻¹ ≤ ρa`; if `ρa < 1 − lam⁻¹`, every steady state
has positive growth. -/
theorem stepByStep_noExpiry_quadratic {lam ρ a b : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ) (ha : 0 < a)
    (hb : 0 < b) :
    stepByStep_SteadyStateExists lam ρ 0 (fun z => a * z + b * z ^ 2) ∧
    ((∃ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω : ℝ),
      definition_14_1 lam ρ 0 (fun z => a * z + b * z ^ 2) N μ v vm1 z zm1 ω 0) ↔
        1 - lam⁻¹ ≤ ρ * a) ∧
    (ρ * a < 1 - lam⁻¹ → ∀ (N : ℕ) (μ v : ℕ → ℝ) (vm1 : ℝ) (z : ℕ → ℝ) (zm1 ω g : ℝ),
      definition_14_1 lam ρ 0 (fun z => a * z + b * z ^ 2) N μ v vm1 z zm1 ω g → 0 < g) := by
  have hder : ∀ x : ℝ, HasDerivAt (fun z : ℝ => a * z + b * z ^ 2) (a + 2 * b * x) x := fun x =>
    (((hasDerivAt_id x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul b)).congr_deriv (by
      push_cast; ring)
  have hd : HasDerivWithinAt (fun z : ℝ => a * z + b * z ^ 2) a (Ici 0) 0 := by
    simpa using (hder 0).hasDerivWithinAt (s := Ici 0)
  have hconv : ConvexOn ℝ (Ici 0) fun z : ℝ => a * z + b * z ^ 2 := by
    have h1 : ConvexOn ℝ (Ici 0) fun z : ℝ => a * z := (convexOn_id (convex_Ici 0)).smul ha.le
    have h2 : ConvexOn ℝ (Ici 0) fun z : ℝ => b * z ^ 2 := (convexOn_pow 2).smul hb.le
    exact h1.add h2
  have hG0 : a * (0 : ℝ) + b * 0 ^ 2 = 0 := by ring
  refine ⟨stepByStep_steadyStateExists_noExpiry (δ := 1) (Z := (a + 1) / b) hlam hρ hconv hG0 ha
    hd (fun x _ => hder x) one_pos fun x hx => ?_, ?_, fun hc N μ v vm1 z zm1 ω g h => ?_⟩
  · have hx0 : 0 ≤ x := le_trans (by positivity) hx
    rw [div_le_iff₀ hb] at hx
    have := mul_le_mul_of_nonneg_right hx hx0
    linarith
  · have h := stepByStepK0_zero_growth_iff (κ := 0) hlam hρ le_rfl hconv hG0 ha hd
    rwa [add_zero] at h
  · exact (stepByStepK0_positive_growth hlam hρ le_rfl hconv hG0 ha hd
      (by rwa [add_zero]) h).1

/-- The economy of the counterexample `stepByStepK0_cex` has a steady state for every `κ > 0`, but
none at `κ = 0`: existence is lost in the limit of full patent protection. -/
theorem stepByStepK0_cex_discontinuity :
    (∀ κ : ℝ, 0 < κ → stepByStep_SteadyStateExists 2 (1 / 4) κ stepByStepK0_cexG) ∧
      ¬ stepByStep_SteadyStateExists 2 (1 / 4) 0 stepByStepK0_cexG :=
  ⟨fun _ hκ => stepByStep_steadyStateExists_holds (by norm_num) (by norm_num) hκ
    stepByStepK0_cexG_props.1.convexOn stepByStepK0_cexG_props.2.1 stepByStepK0_cexG_props.2.2.1
    one_pos stepByStepK0_cexG_props.2.2.2.1 stepByStepK0_cexG_props.2.2.2.2, stepByStepK0_cex⟩

end StepByStepNoExpiryExistence

end Acemoglu.Schumpeterian

set_option linter.style.longLine false
#print axioms Acemoglu.Schumpeterian.equation_14_2
#print axioms Acemoglu.Schumpeterian.equation_14_3
#print axioms Acemoglu.Schumpeterian.qualityLadder_final_good_deriv
#print axioms Acemoglu.Schumpeterian.equation_14_4
#print axioms Acemoglu.Schumpeterian.qualityLadder_xmon
#print axioms Acemoglu.Schumpeterian.qualityLadder_pibar
#print axioms Acemoglu.Schumpeterian.equation_14_6_7
#print axioms Acemoglu.Schumpeterian.equation_14_8
#print axioms Acemoglu.Schumpeterian.equation_14_10
#print axioms Acemoglu.Schumpeterian.equation_14_11
#print axioms Acemoglu.Schumpeterian.qualityLadder_kappa
#print axioms Acemoglu.Schumpeterian.qualityLadder_resource_iff
#print axioms Acemoglu.Schumpeterian.qualityLadder_profit_lt_kappa
#print axioms Acemoglu.Schumpeterian.exercise_14_7
#print axioms Acemoglu.Schumpeterian.qualityLadder_free_entry_foc
#print axioms Acemoglu.Schumpeterian.exercise_14_1_1
#print axioms Acemoglu.Schumpeterian.exercise_14_1_2
#print axioms Acemoglu.Schumpeterian.exercise_14_1_2_printed_false
#print axioms Acemoglu.Schumpeterian.exercise_14_2
#print axioms Acemoglu.Schumpeterian.qualityLadder_pv
#print axioms Acemoglu.Schumpeterian.qualityLadder_cum_hasDerivAt
#print axioms Acemoglu.Schumpeterian.qualityLadder_integral_split
#print axioms Acemoglu.Schumpeterian.qualityLadder_disc_continuous
#print axioms Acemoglu.Schumpeterian.qualityLadder_pv_eq
#print axioms Acemoglu.Schumpeterian.qualityLadder_value_formula
#print axioms Acemoglu.Schumpeterian.equation_14_12
#print axioms Acemoglu.Schumpeterian.equation_14_12_book
#print axioms Acemoglu.Schumpeterian.qualityLadder_value_nonneg
#print axioms Acemoglu.Schumpeterian.qualityLadder_pv_of_hjb
#print axioms Acemoglu.Schumpeterian.qualityLadder_survival
#print axioms Acemoglu.Schumpeterian.qualityLadder_hazard_discount
#print axioms Acemoglu.Schumpeterian.equation_14_16
#print axioms Acemoglu.Schumpeterian.qualityLadder_common_rate
#print axioms Acemoglu.Schumpeterian.equation_14_17
#print axioms Acemoglu.Schumpeterian.equation_14_18
#print axioms Acemoglu.Schumpeterian.equation_14_19
#print axioms Acemoglu.Schumpeterian.qualityLadder_expected_quality
#print axioms Acemoglu.Schumpeterian.equation_14_20
#print axioms Acemoglu.Schumpeterian.qualityLadder_ExactLLN
#print axioms Acemoglu.Schumpeterian.qualityLadder_exactLLN_deterministic
#print axioms Acemoglu.Schumpeterian.qualityLadder_lines_strong_law
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.mk
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.init
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.r_cont
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.z_cont
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.qdot
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.z_nonneg
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.resource
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.c_pos
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.euler
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.value
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.free_entry
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.slack
#print axioms Acemoglu.Schumpeterian.QualityLadderEquilibrium.tvc
#print axioms Acemoglu.Schumpeterian.qualityLadder_g
#print axioms Acemoglu.Schumpeterian.qualityLadder_z
#print axioms Acemoglu.Schumpeterian.qualityLadder_r
#print axioms Acemoglu.Schumpeterian.qualityLadder_c
#print axioms Acemoglu.Schumpeterian.qualityLadder_bgp_identities
#print axioms Acemoglu.Schumpeterian.equation_14_21
#print axioms Acemoglu.Schumpeterian.qualityLadder_tvc_iff
#print axioms Acemoglu.Schumpeterian.equation_14_22_sufficient
#print axioms Acemoglu.Schumpeterian.qualityLadder_c_pos
#print axioms Acemoglu.Schumpeterian.qualityLadder_hjb
#print axioms Acemoglu.Schumpeterian.qualityLadder_Q_formula
#print axioms Acemoglu.Schumpeterian.qualityLadder_rate_no_entry
#print axioms Acemoglu.Schumpeterian.qualityLadder_free_entry_binds
#print axioms Acemoglu.Schumpeterian.qualityLadder_rate_of_entry
#print axioms Acemoglu.Schumpeterian.qualityLadder_path_of_entry
#print axioms Acemoglu.Schumpeterian.qualityLadder_g_pos
#print axioms Acemoglu.Schumpeterian.qualityLadder_bgp_equilibrium
#print axioms Acemoglu.Schumpeterian.proposition_14_2
#print axioms Acemoglu.Schumpeterian.exercise_14_4
#print axioms Acemoglu.Schumpeterian.proposition_14_1
#print axioms Acemoglu.Schumpeterian.equation_14_22_not_necessary
#print axioms Acemoglu.Schumpeterian.exercise_14_3
#print axioms Acemoglu.Schumpeterian.qualityLadder_a
#print axioms Acemoglu.Schumpeterian.qualityLadder_gS
#print axioms Acemoglu.Schumpeterian.qualityLadder_a_eq
#print axioms Acemoglu.Schumpeterian.qualityLadder_a_mul
#print axioms Acemoglu.Schumpeterian.qualityLadder_a_gt_one
#print axioms Acemoglu.Schumpeterian.equation_14_23_static
#print axioms Acemoglu.Schumpeterian.equation_14_23
#print axioms Acemoglu.Schumpeterian.exercise_14_6
#print axioms Acemoglu.Schumpeterian.equation_14_24
#print axioms Acemoglu.Schumpeterian.qualityLadder_lambda_min_gt
#print axioms Acemoglu.Schumpeterian.qualityLadder_drastic_gap
#print axioms Acemoglu.Schumpeterian.proposition_14_3
#print axioms Acemoglu.Schumpeterian.proposition_14_3_suboptimal
#print axioms Acemoglu.Schumpeterian.proposition_14_3_printed_false
#print axioms Acemoglu.Schumpeterian.proposition_14_3_example_printed_false
#print axioms Acemoglu.Schumpeterian.qualityLadder_ratio_tendsto
#print axioms Acemoglu.Schumpeterian.qualityLadder_g_tax
#print axioms Acemoglu.Schumpeterian.qualityLadder_tax_free_entry
#print axioms Acemoglu.Schumpeterian.qualityLadder_tax_value_mono
#print axioms Acemoglu.Schumpeterian.qualityLadder_tax_discount
#print axioms Acemoglu.Schumpeterian.qualityLadder_tax_growth
#print axioms Acemoglu.Schumpeterian.qualityLadder_tax_growth_anti
#print axioms Acemoglu.Schumpeterian.qualityLadder_g_tax_zero
#print axioms Acemoglu.Schumpeterian.qualityLadder_growth_comparison
#print axioms Acemoglu.Schumpeterian.exercise_14_5_static
#print axioms Acemoglu.Schumpeterian.exercise_14_5_ratio
#print axioms Acemoglu.Schumpeterian.exercise_14_5
#print axioms Acemoglu.Schumpeterian.exercise_14_5_baseline
#print axioms Acemoglu.Schumpeterian.qualityLadder_limitProfit
#print axioms Acemoglu.Schumpeterian.exercise_14_8_1
#print axioms Acemoglu.Schumpeterian.exercise_14_8_2
#print axioms Acemoglu.Schumpeterian.qualityLadder_limitProfit_closed
#print axioms Acemoglu.Schumpeterian.exercise_14_8_3
#print axioms Acemoglu.Schumpeterian.exercise_14_8_4
#print axioms Acemoglu.Schumpeterian.exercise_14_8_5
#print axioms Acemoglu.Schumpeterian.exercise_14_9_1
#print axioms Acemoglu.Schumpeterian.exercise_14_10_rate
#print axioms Acemoglu.Schumpeterian.exercise_14_10
#print axioms Acemoglu.Schumpeterian.exercise_14_12_static
#print axioms Acemoglu.Schumpeterian.exercise_14_12_step
#print axioms Acemoglu.Schumpeterian.exercise_14_12_drastic
#print axioms Acemoglu.Schumpeterian.exercise_14_12_bgp
#print axioms Acemoglu.Schumpeterian.exercise_14_12_4
#print axioms Acemoglu.Schumpeterian.exercise_14_14_mean
#print axioms Acemoglu.Schumpeterian.exercise_14_14_bgp
#print axioms Acemoglu.Schumpeterian.exercise_14_14_5
#print axioms Acemoglu.Schumpeterian.exercise_14_14_4
#print axioms Acemoglu.Schumpeterian.aghionHowitt_demand
#print axioms Acemoglu.Schumpeterian.aghionHowitt_monopoly
#print axioms Acemoglu.Schumpeterian.aghionHowitt_output_wage
#print axioms Acemoglu.Schumpeterian.aghionHowitt_LRstar
#print axioms Acemoglu.Schumpeterian.aghionHowitt_value
#print axioms Acemoglu.Schumpeterian.equation_14_26
#print axioms Acemoglu.Schumpeterian.aghionHowitt_LRstar_pos_iff
#print axioms Acemoglu.Schumpeterian.aghionHowitt_LRstar_lt
#print axioms Acemoglu.Schumpeterian.aghionHowitt_poisson_pow_hasSum
#print axioms Acemoglu.Schumpeterian.aghionHowitt_poisson_pow
#print axioms Acemoglu.Schumpeterian.aghionHowitt_poisson_mean_hasSum
#print axioms Acemoglu.Schumpeterian.aghionHowitt_poisson_mean
#print axioms Acemoglu.Schumpeterian.aghionHowitt_expected_log_output
#print axioms Acemoglu.Schumpeterian.aghionHowitt_expected_output
#print axioms Acemoglu.Schumpeterian.exercise_14_16
#print axioms Acemoglu.Schumpeterian.aghionHowitt_tvc_iff
#print axioms Acemoglu.Schumpeterian.proposition_14_4
#print axioms Acemoglu.Schumpeterian.equation_14_27_of_tvc
#print axioms Acemoglu.Schumpeterian.proposition_14_4_printed_false
#print axioms Acemoglu.Schumpeterian.exercise_14_15
#print axioms Acemoglu.Schumpeterian.exercise_14_13_profit
#print axioms Acemoglu.Schumpeterian.exercise_14_13_1
#print axioms Acemoglu.Schumpeterian.equation_14_28
#print axioms Acemoglu.Schumpeterian.equation_14_28_printed_false
#print axioms Acemoglu.Schumpeterian.equation_14_30
#print axioms Acemoglu.Schumpeterian.exercise_14_19
#print axioms Acemoglu.Schumpeterian.equation_14_30_printed_false
#print axioms Acemoglu.Schumpeterian.aghionHowitt_etaCycle
#print axioms Acemoglu.Schumpeterian.exercise_14_20_1
#print axioms Acemoglu.Schumpeterian.exercise_14_20_2
#print axioms Acemoglu.Schumpeterian.exercise_14_20_2_instance
#print axioms Acemoglu.Schumpeterian.exercise_14_21_foc
#print axioms Acemoglu.Schumpeterian.exercise_14_21_sqrt_optimal
#print axioms Acemoglu.Schumpeterian.exercise_14_21
#print axioms Acemoglu.Schumpeterian.exercise_14_17_foc
#print axioms Acemoglu.Schumpeterian.exercise_14_17_tvc
#print axioms Acemoglu.Schumpeterian.exercise_14_17_3
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_Inada
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_Inada_rpow
#print axioms Acemoglu.Schumpeterian.equation_14_49_exists_unique
#print axioms Acemoglu.Schumpeterian.equation_14_59
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_monopoly
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_line_output
#print axioms Acemoglu.Schumpeterian.equation_14_41_42
#print axioms Acemoglu.Schumpeterian.equation_14_47
#print axioms Acemoglu.Schumpeterian.equation_14_48
#print axioms Acemoglu.Schumpeterian.equation_14_49
#print axioms Acemoglu.Schumpeterian.equation_14_50_51
#print axioms Acemoglu.Schumpeterian.equation_14_50
#print axioms Acemoglu.Schumpeterian.equation_14_51
#print axioms Acemoglu.Schumpeterian.proposition_14_5
#print axioms Acemoglu.Schumpeterian.equation_14_55_57
#print axioms Acemoglu.Schumpeterian.equation_14_56
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_household_bgp
#print axioms Acemoglu.Schumpeterian.proposition_14_6
#print axioms Acemoglu.Schumpeterian.proposition_14_6_case1
#print axioms Acemoglu.Schumpeterian.proposition_14_6_linearity_printed_false
#print axioms Acemoglu.Schumpeterian.equation_14_60
#print axioms Acemoglu.Schumpeterian.proposition_14_6_case2_value_growth
#print axioms Acemoglu.Schumpeterian.proposition_14_6_case2_corrected
#print axioms Acemoglu.Schumpeterian.proposition_14_6_case2_printed_false
#print axioms Acemoglu.Schumpeterian.equation_14_58
#print axioms Acemoglu.Schumpeterian.exercise_14_22
#print axioms Acemoglu.Schumpeterian.exercise_14_1_2_incumbentEntrant
#print axioms Acemoglu.Schumpeterian.exercise_14_1_2_incumbentEntrant_printed_false
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_expected_quality
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_compound
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_crossSection
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_crossSection_mean
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_crossSection_instance
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_continuumLLN
#print axioms Acemoglu.Schumpeterian.incumbentEntrant_continuumLLN_instance
#print axioms Acemoglu.Schumpeterian.equation_14_52
#print axioms Acemoglu.Schumpeterian.equation_14_54
#print axioms Acemoglu.Schumpeterian.equation_14_54_printed_false
#print axioms Acemoglu.Schumpeterian.equation_14_55_lln
#print axioms Acemoglu.Schumpeterian.section_14_3_3_numbers
#print axioms Acemoglu.Schumpeterian.section_14_3_3_eta
#print axioms Acemoglu.Schumpeterian.section_14_3_3_printed_false
#print axioms Acemoglu.Schumpeterian.equation_14_62
#print axioms Acemoglu.Schumpeterian.equation_14_63
#print axioms Acemoglu.Schumpeterian.equation_14_64
#print axioms Acemoglu.Schumpeterian.equation_14_65
#print axioms Acemoglu.Schumpeterian.equation_14_66
#print axioms Acemoglu.Schumpeterian.proposition_14_7
#print axioms Acemoglu.Schumpeterian.exercise_14_23_static
#print axioms Acemoglu.Schumpeterian.exercise_14_23_reduction
#print axioms Acemoglu.Schumpeterian.exercise_14_23_2
#print axioms Acemoglu.Schumpeterian.exercise_14_23_3
#print axioms Acemoglu.Schumpeterian.exercise_14_23_4_interior
#print axioms Acemoglu.Schumpeterian.exercise_14_24_1
#print axioms Acemoglu.Schumpeterian.exercise_14_24_1_printed_false
#print axioms Acemoglu.Schumpeterian.exercise_14_25_1
#print axioms Acemoglu.Schumpeterian.exercise_14_25_2_indifference
#print axioms Acemoglu.Schumpeterian.exercise_14_25_2
#print axioms Acemoglu.Schumpeterian.exercise_14_26
#print axioms Acemoglu.Schumpeterian.firmSize_nextSize
#print axioms Acemoglu.Schumpeterian.firmSize_lawOfMotion_probs
#print axioms Acemoglu.Schumpeterian.firmSize_chiFn
#print axioms Acemoglu.Schumpeterian.firmSize_chiFn_zero
#print axioms Acemoglu.Schumpeterian.firmSize_chiFn_one
#print axioms Acemoglu.Schumpeterian.firmSize_exp_strict
#print axioms Acemoglu.Schumpeterian.firmSize_exp_weak
#print axioms Acemoglu.Schumpeterian.firmSize_chiFn_strict
#print axioms Acemoglu.Schumpeterian.firmSize_chiFn_roots
#print axioms Acemoglu.Schumpeterian.firmSize_chiFn_hasDerivAt_zero
#print axioms Acemoglu.Schumpeterian.firmSize_chiFn_deriv_zero_neg
#print axioms Acemoglu.Schumpeterian.equation_14_70
#print axioms Acemoglu.Schumpeterian.firmSize_IsStationary
#print axioms Acemoglu.Schumpeterian.firmSize_power_residual
#print axioms Acemoglu.Schumpeterian.firmSize_power_hasDerivAt
#print axioms Acemoglu.Schumpeterian.proposition_14_8_power
#print axioms Acemoglu.Schumpeterian.firmSize_affine_pareto_balance
#print axioms Acemoglu.Schumpeterian.proposition_14_8_uniqueness_printed_false
#print axioms Acemoglu.Schumpeterian.firmSize_uIcc_subset
#print axioms Acemoglu.Schumpeterian.firmSize_jump_integral_le
#print axioms Acemoglu.Schumpeterian.corollary_14_1
#print axioms Acemoglu.Schumpeterian.proposition_14_8
#print axioms Acemoglu.Schumpeterian.firmSize_IsBarrierStationary
#print axioms Acemoglu.Schumpeterian.firmSize_paretoCCDF
#print axioms Acemoglu.Schumpeterian.firmSize_paretoCCDF_of_ge
#print axioms Acemoglu.Schumpeterian.firmSize_paretoCCDF_hasDerivAt
#print axioms Acemoglu.Schumpeterian.firmSize_pareto_tail_balance
#print axioms Acemoglu.Schumpeterian.firmSize_pareto_gap_imbalance
#print axioms Acemoglu.Schumpeterian.proposition_14_9_printed_false
#print axioms Acemoglu.Schumpeterian.proposition_14_9
#print axioms Acemoglu.Schumpeterian.firmSize_BarrierStationaryExists
#print axioms Acemoglu.Schumpeterian.firmSize_barrierStationary_instance
#print axioms Acemoglu.Schumpeterian.equation_14_77
#print axioms Acemoglu.Schumpeterian.stepByStep_demand
#print axioms Acemoglu.Schumpeterian.stepByStep_leader_best
#print axioms Acemoglu.Schumpeterian.exercise_14_27
#print axioms Acemoglu.Schumpeterian.equation_14_79
#print axioms Acemoglu.Schumpeterian.equation_14_85
#print axioms Acemoglu.Schumpeterian.equation_14_86
#print axioms Acemoglu.Schumpeterian.exercise_14_28
#print axioms Acemoglu.Schumpeterian.equation_14_94
#print axioms Acemoglu.Schumpeterian.equation_14_80_printed_false
#print axioms Acemoglu.Schumpeterian.equation_14_80_concavity_printed_false
#print axioms Acemoglu.Schumpeterian.equation_14_81
#print axioms Acemoglu.Schumpeterian.equation_14_97_concave_printed_false
#print axioms Acemoglu.Schumpeterian.stepByStep_profit
#print axioms Acemoglu.Schumpeterian.stepByStep_profit_nonneg
#print axioms Acemoglu.Schumpeterian.stepByStep_profit_le_one
#print axioms Acemoglu.Schumpeterian.stepByStep_profit_zero
#print axioms Acemoglu.Schumpeterian.stepByStep_profit_succ
#print axioms Acemoglu.Schumpeterian.stepByStep_profit_second
#print axioms Acemoglu.Schumpeterian.stepByStep_profit_lt
#print axioms Acemoglu.Schumpeterian.stepByStep_leaderObj
#print axioms Acemoglu.Schumpeterian.stepByStep_neckObj
#print axioms Acemoglu.Schumpeterian.stepByStep_followerObj
#print axioms Acemoglu.Schumpeterian.stepByStep_IsMax
#print axioms Acemoglu.Schumpeterian.stepByStep_IsValueSystem
#print axioms Acemoglu.Schumpeterian.equation_14_97
#print axioms Acemoglu.Schumpeterian.stepByStep_policy_mono
#print axioms Acemoglu.Schumpeterian.stepByStep_policy_unique
#print axioms Acemoglu.Schumpeterian.stepByStep_values_nonneg
#print axioms Acemoglu.Schumpeterian.proposition_14_11
#print axioms Acemoglu.Schumpeterian.stepByStep_increments_tendsto
#print axioms Acemoglu.Schumpeterian.proposition_14_12
#print axioms Acemoglu.Schumpeterian.exercise_14_29
#print axioms Acemoglu.Schumpeterian.proposition_14_11_bound
#print axioms Acemoglu.Schumpeterian.stepByStep_second_diff
#print axioms Acemoglu.Schumpeterian.stepByStep_increments_decreasing
#print axioms Acemoglu.Schumpeterian.proposition_14_13
#print axioms Acemoglu.Schumpeterian.proposition_14_13_neck_strict
#print axioms Acemoglu.Schumpeterian.exercise_14_30
#print axioms Acemoglu.Schumpeterian.stepByStep_IsStationaryDist
#print axioms Acemoglu.Schumpeterian.equation_14_102
#print axioms Acemoglu.Schumpeterian.equation_14_102_printed_false
#print axioms Acemoglu.Schumpeterian.stepByStep_unnormDist
#print axioms Acemoglu.Schumpeterian.stepByStep_unnormDist_nonneg
#print axioms Acemoglu.Schumpeterian.stepByStep_stationaryDist_existsUnique
#print axioms Acemoglu.Schumpeterian.stepByStep_rdLabour
#print axioms Acemoglu.Schumpeterian.stepByStep_LabourClears
#print axioms Acemoglu.Schumpeterian.stepByStep_growthRate
#print axioms Acemoglu.Schumpeterian.proposition_14_10
#print axioms Acemoglu.Schumpeterian.stepByStep_growthRate_nonneg
#print axioms Acemoglu.Schumpeterian.definition_14_1
#print axioms Acemoglu.Schumpeterian.stepByStep_SteadyStateExists
#print axioms Acemoglu.Schumpeterian.stepByStep_instG
#print axioms Acemoglu.Schumpeterian.stepByStep_instZ
#print axioms Acemoglu.Schumpeterian.stepByStep_instMu
#print axioms Acemoglu.Schumpeterian.stepByStep_instV
#print axioms Acemoglu.Schumpeterian.stepByStep_instZ_pos
#print axioms Acemoglu.Schumpeterian.stepByStep_instV_pos
#print axioms Acemoglu.Schumpeterian.stepByStep_instMu_ge
#print axioms Acemoglu.Schumpeterian.stepByStep_instance_positive
#print axioms Acemoglu.Schumpeterian.stepByStep_instZeroMu
#print axioms Acemoglu.Schumpeterian.stepByStep_instance_zero
#print axioms Acemoglu.Schumpeterian.stepByStep_existence_instance
#print axioms Acemoglu.Schumpeterian.stepByStep_instance_positive_growth
#print axioms Acemoglu.Schumpeterian.exercise_14_30_printed_false
#print axioms Acemoglu.Schumpeterian.exercise_14_31_printed_false
#print axioms Acemoglu.Schumpeterian.exercise_14_31_1
#print axioms Acemoglu.Schumpeterian.exercise_14_31_1_instance
#print axioms Acemoglu.Schumpeterian.exercise_14_31_2
#print axioms Acemoglu.Schumpeterian.exercise_14_33_2a_limit
#print axioms Acemoglu.Schumpeterian.exercise_14_33_2a_expected
#print axioms Acemoglu.Schumpeterian.stepByStepEx_E
#print axioms Acemoglu.Schumpeterian.stepByStepEx_c
#print axioms Acemoglu.Schumpeterian.stepByStepEx_Gc
#print axioms Acemoglu.Schumpeterian.stepByStepEx_v
#print axioms Acemoglu.Schumpeterian.stepByStepEx_z
#print axioms Acemoglu.Schumpeterian.stepByStepEx_Tv
#print axioms Acemoglu.Schumpeterian.stepByStepEx_Tvm1
#print axioms Acemoglu.Schumpeterian.stepByStepEx_obj
#print axioms Acemoglu.Schumpeterian.stepByStepEx_d
#print axioms Acemoglu.Schumpeterian.stepByStepEx_m
#print axioms Acemoglu.Schumpeterian.stepByStepEx_mu
#print axioms Acemoglu.Schumpeterian.stepByStepEx_ld
#print axioms Acemoglu.Schumpeterian.stepByStepEx_K
#print axioms Acemoglu.Schumpeterian.stepByStepEx_F
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_Gc
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_c
#print axioms Acemoglu.Schumpeterian.stepByStepEx_c_pos
#print axioms Acemoglu.Schumpeterian.stepByStepEx_z_nonneg
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_v
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_z
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_m
#print axioms Acemoglu.Schumpeterian.stepByStepEx_m_nonneg
#print axioms Acemoglu.Schumpeterian.stepByStepEx_m_sum_pos
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_mu
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_ld
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_Tv
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_Tvm1
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_d
#print axioms Acemoglu.Schumpeterian.stepByStepEx_ratio
#print axioms Acemoglu.Schumpeterian.stepByStepEx_G_le
#print axioms Acemoglu.Schumpeterian.stepByStepEx_Gc_eq
#print axioms Acemoglu.Schumpeterian.stepByStepEx_mem_K
#print axioms Acemoglu.Schumpeterian.stepByStepEx_isCompact_K
#print axioms Acemoglu.Schumpeterian.stepByStepEx_convex_K
#print axioms Acemoglu.Schumpeterian.stepByStepEx_isClosed_K
#print axioms Acemoglu.Schumpeterian.stepByStepEx_z_eq
#print axioms Acemoglu.Schumpeterian.stepByStepEx_z_le
#print axioms Acemoglu.Schumpeterian.stepByStepEx_c_eq
#print axioms Acemoglu.Schumpeterian.stepByStepEx_div_mem
#print axioms Acemoglu.Schumpeterian.stepByStepEx_v_mem
#print axioms Acemoglu.Schumpeterian.stepByStepEx_obj_concave
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_obj
#print axioms Acemoglu.Schumpeterian.stepByStepEx_exists_max
#print axioms Acemoglu.Schumpeterian.stepByStepEx_F_nonempty
#print axioms Acemoglu.Schumpeterian.stepByStepEx_F_convex
#print axioms Acemoglu.Schumpeterian.stepByStepEx_continuous_obj_pair
#print axioms Acemoglu.Schumpeterian.stepByStepEx_F_subset
#print axioms Acemoglu.Schumpeterian.stepByStepEx_isClosed_graph
#print axioms Acemoglu.Schumpeterian.stepByStepEx_isMax_extend
#print axioms Acemoglu.Schumpeterian.stepByStepEx_stationary
#print axioms Acemoglu.Schumpeterian.stepByStepEx_v_fin
#print axioms Acemoglu.Schumpeterian.stepByStepEx_fix_eqs
#print axioms Acemoglu.Schumpeterian.stepByStepEx_fix_opt
#print axioms Acemoglu.Schumpeterian.stepByStepEx_values_bounds
#print axioms Acemoglu.Schumpeterian.stepByStepEx_mu0_bound
#print axioms Acemoglu.Schumpeterian.stepByStepEx_fix_eqm
#print axioms Acemoglu.Schumpeterian.stepByStep_steadyStateExists_holds
#print axioms Acemoglu.Schumpeterian.stepByStep_steadyStateExists_quadratic
#print axioms Acemoglu.Schumpeterian.stepByStep_steadyStateExists_instG
#print axioms Acemoglu.Schumpeterian.stepByStepK0_tendsto_ratio
#print axioms Acemoglu.Schumpeterian.stepByStepK0_G_ge
#print axioms Acemoglu.Schumpeterian.stepByStepK0_increment_le
#print axioms Acemoglu.Schumpeterian.stepByStepK0_growth_zero
#print axioms Acemoglu.Schumpeterian.stepByStepK0_neck_zero
#print axioms Acemoglu.Schumpeterian.stepByStepK0_zero_growth_cond
#print axioms Acemoglu.Schumpeterian.stepByStepK0_zero_growth_eqm
#print axioms Acemoglu.Schumpeterian.stepByStepK0_zero_growth_iff
#print axioms Acemoglu.Schumpeterian.stepByStepK0_positive_growth
#print axioms Acemoglu.Schumpeterian.stepByStepK0_growth_pos_iff
#print axioms Acemoglu.Schumpeterian.stepByStepK0_follower_active
#print axioms Acemoglu.Schumpeterian.stepByStepK0_not_exists
#print axioms Acemoglu.Schumpeterian.stepByStepK0_cexG
#print axioms Acemoglu.Schumpeterian.stepByStepK0_cexG'
#print axioms Acemoglu.Schumpeterian.stepByStepK0_cexG_deriv
#print axioms Acemoglu.Schumpeterian.stepByStepK0_cexG_props
#print axioms Acemoglu.Schumpeterian.stepByStepK0_cex
#print axioms Acemoglu.Schumpeterian.stepByStep_steadyStateExists_printed_false
#print axioms Acemoglu.Schumpeterian.exercise_14_31_1_intended_false
#print axioms Acemoglu.Schumpeterian.exercise_14_31_1_corrected
#print axioms Acemoglu.Schumpeterian.stepByStepK0_mu
#print axioms Acemoglu.Schumpeterian.stepByStepK0_v
#print axioms Acemoglu.Schumpeterian.stepByStepK0_quadratic_eqm
#print axioms Acemoglu.Schumpeterian.stepByStepK0_instance_positive
#print axioms Acemoglu.Schumpeterian.stepByStepK0_multiplicity
#print axioms Acemoglu.Schumpeterian.stepByStepK0_superlinear
#print axioms Acemoglu.Schumpeterian.stepByStepK0_eventually_ge
#print axioms Acemoglu.Schumpeterian.stepByStepK0_follower_le_neck
#print axioms Acemoglu.Schumpeterian.stepByStepK0_omega_lower
#print axioms Acemoglu.Schumpeterian.stepByStepK0_increment_bound
#print axioms Acemoglu.Schumpeterian.stepByStepK0_uniform
#print axioms Acemoglu.Schumpeterian.stepByStepK0_tendsto_G
#print axioms Acemoglu.Schumpeterian.stepByStepK0_limit
#print axioms Acemoglu.Schumpeterian.stepByStep_steadyStateExists_noExpiry
#print axioms Acemoglu.Schumpeterian.stepByStep_steadyStateExists_nonneg
#print axioms Acemoglu.Schumpeterian.stepByStep_positive_growth_exists_noExpiry
#print axioms Acemoglu.Schumpeterian.stepByStep_noExpiry_quadratic
#print axioms Acemoglu.Schumpeterian.stepByStepK0_cex_discontinuity
