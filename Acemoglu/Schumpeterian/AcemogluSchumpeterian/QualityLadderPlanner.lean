/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluSchumpeterian.QualityLadderEquilibrium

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
