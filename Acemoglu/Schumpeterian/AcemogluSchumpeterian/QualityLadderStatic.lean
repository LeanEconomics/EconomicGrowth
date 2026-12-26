/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AKMMGrowth.QualityPlanner
import MWGMarketPower.Bertrand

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
