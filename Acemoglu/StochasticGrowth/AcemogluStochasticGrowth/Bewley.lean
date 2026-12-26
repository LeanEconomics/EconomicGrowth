/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import IncompleteMarkets.BWRate
import IncompleteMarkets.SIPolicies
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Bewley economy (Acemoglu §17.4)

Acemoglu, *Introduction to Modern Economic Growth*, §17.4, MS pp. 663–667. A continuum of
households with iid labour endowments `z ∈ [z_min, z_max]` (distribution `G`), wage `w`, gross
interest rate `R`, flow budget `a(t+1) = Ra(t) + wz(t) − c(t)` and a borrowing limit `a ≥ −b`.
The household's problem is Miao's income-fluctuation problem with income `y = wz` in cash on
hand `x = Ra + wz + b` (`Miao.IncompleteMarkets.SIModel`, `SIModel.Solution`), so the value and
policy of (17.24) are `Vʰ(a, z) = V(Ra + wz + b)` (`bewley_V`) and
`π(a, z) = â(Ra + wz + b) − b` (`bewley_pi`).

* **The borrowing limit** (MS p. 664). For `R > 1` the natural limit is
  `b = wz_min/(R − 1)` (`bewley_b`): every `a ≥ −b` can be sustained with nonnegative
  consumption (`bewley_natural_limit_sustainable`), while below it the present value of debt
  never vanishes along the worst income path (`bewley_natural_limit_necessary`). The printed
  limit `−z_min/(R − 1)` omits the wage (`bewley_borrowing_limit_printed_false`), and for
  `R ≤ 1`, allowed by Proposition 17.7, there is no endogenous limit
  (`bewley_no_natural_limit`, `bewley_borrowing_limit_R_lt_one`).
* **Proposition 17.5** (Exercise 17.20; `proposition_17_5`, `exercise_17_20`): given a solution
  of the Bellman equation in cash on hand (existence and uniqueness on the unbounded state space
  are not formalised: Miao takes the solution as given), `Vʰ` satisfies (17.24), is strictly
  concave and strictly increasing in `a`, strictly increasing in `z`, differentiable in `a` with
  `∂Vʰ/∂a = Ru′(c)`, and the policy is continuous in `a`.
* **Proposition 17.6** (Exercise 17.21), corrected (`proposition_17_6`, `exercise_17_21`): `π` is
  nondecreasing in `a` and `z`, strictly increasing where the borrowing constraint is slack.
  The printed strict claim fails whenever `βR < 1` (Miao's Lemma 8.3.2: the constraint binds
  on a nondegenerate interval of cash on hand), so in every stationary equilibrium
  (`proposition_17_6_strict_fails`, `proposition_17_6_strict_fails_z`,
  `proposition_17_6_printed_fails_in_eqm`).
* **Proposition 17.7** (`proposition_17_7`, `equation_17_26`, `equation_17_27`): in any
  stationary equilibrium with nondegenerate labour endowments, `f′(k*) < β⁻¹ − (1 − δ)` and
  `k* > k**`. The proof is Miao's stationary-martingale argument
  (`proposition_17_2_3_lt`), replacing the book's sketch through Exercise 16.10 (whose
  corrected direction, `β(1 + r) ≥ 1`, is the one the sketch uses). The stationary equilibrium
  is `bewley_IsStationaryEqm` (with the capital-market condition on next period's assets, the
  book's `aʰ(t)` read as `aʰ(t+1)`).
* **Proposition 17.7 as printed is false without income risk** (`proposition_17_7_printed_false`):
  an explicit stationary equilibrium with `G = δ₁`, the natural limit and `βR = 1`, `k* = k**`
  (household solution `bewley_exSolution` of `bewley_exModel`); it is also an instance of the
  hypotheses of Propositions 17.5–17.6.
-/

namespace Acemoglu.StochasticGrowth

open MeasureTheory Filter Topology Set
open Miao.IncompleteMarkets

section BewleyLimit

/-- The natural borrowing limit of the Bewley household, `b = wz_min/(R − 1)` (Acemoglu,
MS p. 664, corrected: the book omits `w`). -/
noncomputable def bewley_b (w zmin R : ℝ) : ℝ := w * zmin / (R - 1)

/-- **The natural limit is sustainable** (MS p. 664): with `R > 1`, from any `a ≥ −b`,
`b = wz_min/(R − 1)`, and any endowment `z ≥ z_min`, consuming `c = Ra + wz + b ≥ 0` leaves
`a′ = −b`; so the limit can be respected forever with nonnegative consumption. -/
theorem bewley_natural_limit_sustainable {w zmin R a z : ℝ} (hR : 1 < R) (hw : 0 ≤ w)
    (ha : -bewley_b w zmin R ≤ a) (hz : zmin ≤ z) :
    0 ≤ R * a + w * z + bewley_b w zmin R ∧
      R * a + w * z - (R * a + w * z + bewley_b w zmin R) = -bewley_b w zmin R := by
  refine ⟨?_, by ring⟩
  have hR1 : 0 < R - 1 := by linarith
  have hb : bewley_b w zmin R * (R - 1) = w * zmin := by
    rw [bewley_b]; field_simp
  have h1 : -(R * bewley_b w zmin R) ≤ R * a := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hz hw]

/-- **Below the natural limit debt cannot be repaid** (MS p. 664). With `R > 1`, along the
worst endowment path `z(t) = z_min`, every plan with `c ≥ 0` and `a(0) < −b` has
`R⁻ᵗa(t) ≤ a(0) + b < 0` at every date: the no-Ponzi condition `lim R⁻ᵗa(t) ≥ 0`
(the lifetime budget) fails. -/
theorem bewley_natural_limit_necessary {w zmin R : ℝ} (hR : 1 < R) (hb : 0 ≤ bewley_b w zmin R)
    {a c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (hflow : ∀ t, a (t + 1) = R * a t + w * zmin - c t)
    (t : ℕ) : (R ^ t)⁻¹ * a t ≤ a 0 + bewley_b w zmin R := by
  have hR0 : 0 < R := by linarith
  have hb' : bewley_b w zmin R * (R - 1) = w * zmin := by
    rw [bewley_b]; field_simp [show R - 1 ≠ 0 by linarith]
  have key : ∀ t, a t + bewley_b w zmin R ≤ R ^ t * (a 0 + bewley_b w zmin R) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hflow t, pow_succ]
      nlinarith [hc t]
  have hpos : 0 < R ^ t := pow_pos hR0 t
  have := key t
  have h2 : (R ^ t)⁻¹ * a t ≤ (R ^ t)⁻¹ * (R ^ t * (a 0 + bewley_b w zmin R)) -
      (R ^ t)⁻¹ * bewley_b w zmin R := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hpos).le
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h2
  nlinarith [mul_nonneg (inv_pos.2 hpos).le hb]

/-- **Acemoglu, MS p. 664, printed borrowing limit false.** The printed limit is
`a ≥ −z_min/(R − 1)`; with `R = 2`, `w = 1/2`, `z_min = 1` it allows `a(0) = −3/4 ≥ −1`, but
along the worst endowment path every plan with nonnegative consumption has
`R⁻ᵗa(t) ≤ −1/4` for all `t`: the debt is never repaid. The natural limit is
`wz_min/(R − 1) = 1/2`. -/
theorem bewley_borrowing_limit_printed_false :
    -(1 : ℝ) / (2 - 1) ≤ -3 / 4 ∧ ∀ a c : ℕ → ℝ, a 0 = -3 / 4 → (∀ t, 0 ≤ c t) →
      (∀ t, a (t + 1) = 2 * a t + 1 / 2 * 1 - c t) → ∀ t, ((2 : ℝ) ^ t)⁻¹ * a t ≤ -1 / 4 := by
  refine ⟨by norm_num, fun a c ha0 hc hflow t => ?_⟩
  have hb : bewley_b (1 / 2) 1 2 = 1 / 2 := by norm_num [bewley_b]
  have := bewley_natural_limit_necessary (w := 1 / 2) (zmin := 1) (R := 2) (by norm_num)
    (by rw [hb]; norm_num) hc hflow t
  rw [hb, ha0] at this
  linarith

/-- **No endogenous limit for `R ≤ 1`** (Proposition 17.7 allows `R ≤ 1`, MS p. 666): for
`0 ≤ R ≤ 1`, any initial debt `a(0) ≤ 0` is sustainable with consumption equal to labour income
`wz(t) ≥ wz_min`: assets `a(t) = Rᵗa(0) ≥ a(0)` stay bounded below. So a borrowing limit must be
imposed ad hoc when `R ≤ 1`. -/
theorem bewley_no_natural_limit {w R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) {a z : ℕ → ℝ}
    (ha0 : a 0 ≤ 0) (hflow : ∀ t, a (t + 1) = R * a t + w * z t - w * z t) (t : ℕ) :
    a t = R ^ t * a 0 ∧ a 0 ≤ a t := by
  have he : ∀ t, a t = R ^ t * a 0 := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hflow t, ih, pow_succ]; ring
  refine ⟨he t, ?_⟩
  rw [he t]
  have h1 : R ^ t ≤ 1 := pow_le_one₀ hR0 hR1
  nlinarith [pow_nonneg hR0 t]

/-- **Acemoglu, MS p. 664: the printed limit is meaningless for `R < 1`.** For `0 < R < 1`
the printed bound `−wz_min/(R − 1)` (with or without `w`) is positive, so it would rule out
holding zero assets, although `a = 0` with `c = wz` is sustainable (`bewley_no_natural_limit`). -/
theorem bewley_borrowing_limit_R_lt_one {w zmin R : ℝ} (hw : 0 < w) (hz : 0 < zmin)
    (hR1 : R < 1) : 0 < -(w * zmin / (R - 1)) := by
  have : w * zmin / (R - 1) < 0 := div_neg_of_pos_of_neg (mul_pos hw hz) (by linarith)
  linarith

end BewleyLimit

section BewleyHousehold

variable {M : SIModel} (S : M.Solution)

/-- The Bewley household's value (17.24) in terms of assets and endowment, from the
cash-on-hand solution: `Vʰ(a, z) = V(Ra + wz + b)`. -/
noncomputable def bewley_V (w a z : ℝ) : ℝ := S.V (M.R * a + w * z + M.b)

/-- The Bewley household's asset policy: `π(a, z) = â(Ra + wz + b) − b`. -/
noncomputable def bewley_pi (w a z : ℝ) : ℝ := S.sav (M.R * a + w * z + M.b) - M.b

theorem bewley_coh_ge {w a z : ℝ} (ha : -M.b ≤ a) (hz : M.ymin ≤ w * z) :
    M.xmin ≤ M.R * a + w * z + M.b := by
  have h1 : -(M.R * M.b) ≤ M.R * a := by nlinarith [M.R_pos]
  simp only [SIModel.xmin, SIModel.r]
  nlinarith

/-- **Acemoglu, Proposition 17.5 (MS p. 665), from a solution in cash on hand.** With labour
income `y = wz′` distributed as `M.law`, for `a ≥ −b` and `wz ≥ y_min`:
(1) the Bellman equation (17.24) `Vʰ(a, z) = u(Ra + wz − π) + βE Vʰ(π, z′)` holds and `π`
attains it over `a′ ∈ [−b, Ra + wz]`; (2) `Vʰ(·, z)` is strictly concave and strictly increasing
on `[−b, ∞)` (when `wz ≥ y_min`); (3) `Vʰ(a, ·)` is strictly increasing when `w > 0`; (4)
`Vʰ(·, z)` is differentiable with `∂Vʰ/∂a = Ru′(c)`; (5) `π(·, z)` is continuous on `[−b, ∞)`.
Uniqueness of `Vʰ` is not formalised. -/
theorem proposition_17_5 {w z : ℝ} (hz : M.ymin ≤ w * z) :
    (∀ a, -M.b ≤ a →
      bewley_V S w a z = M.u (M.R * a + w * z - bewley_pi S w a z) +
        M.β * ∫ y, S.V (M.R * bewley_pi S w a z + y + M.b) ∂M.law ∧
      ∀ a' ∈ Icc (-M.b) (M.R * a + w * z),
        M.u (M.R * a + w * z - a') + M.β * ∫ y, S.V (M.R * a' + y + M.b) ∂M.law ≤
          bewley_V S w a z) ∧
    StrictConcaveOn ℝ (Ici (-M.b)) (fun a => bewley_V S w a z) ∧
    StrictMonoOn (fun a => bewley_V S w a z) (Ici (-M.b)) ∧
    (0 < w → ∀ a, -M.b ≤ a → ∀ z', z ≤ z' → z < z' → bewley_V S w a z < bewley_V S w a z') ∧
    (∀ a, -M.b ≤ a → HasDerivAt (fun a => bewley_V S w a z)
      (M.R * M.du (M.R * a + w * z - bewley_pi S w a z)) a) ∧
    ContinuousOn (fun a => bewley_pi S w a z) (Ici (-M.b)) := by
  have hR := M.R_pos
  have hnext : ∀ a' y, M.next (a' + M.b) y = M.R * a' + y + M.b := fun a' y => by
    simp only [SIModel.next, SIModel.r]; ring
  refine ⟨fun a ha => ⟨?_, fun a' ha' => ?_⟩, ?_, ?_, ?_, fun a ha => ?_, ?_⟩
  · have hx := bewley_coh_ge ha hz
    have e := S.bellman _ hx
    simp only [bewley_V, bewley_pi]
    rw [e]
    congr 2
    · ring
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [SIModel.next, SIModel.r]; ring_nf
  · have hx := bewley_coh_ge ha hz
    have hs : a' + M.b ∈ Icc 0 (M.R * a + w * z + M.b) :=
      ⟨by linarith [ha'.1], by linarith [ha'.2]⟩
    have e := S.bellman_le _ hx _ hs
    simp only [bewley_V]
    simp only [hnext] at e
    convert e using 2
    ring_nf
  · refine ⟨convex_Ici _, fun a1 ha1 a2 ha2 hne θ η hθ hη hθη => ?_⟩
    have hx1 := bewley_coh_ge ha1 hz
    have hx2 := bewley_coh_ge ha2 hz
    have hne' : M.R * a1 + w * z + M.b ≠ M.R * a2 + w * z + M.b := fun h =>
      hne (by have := mul_left_cancel₀ hR.ne' (by linarith : M.R * a1 = M.R * a2); exact this)
    have := S.V_concave.2 hx1 hx2 hne' hθ hη hθη
    simp only [smul_eq_mul, bewley_V] at this ⊢
    convert this using 2
    have : θ = 1 - η := by linarith
    subst this
    ring
  · intro a1 ha1 a2 ha2 h12
    exact S.V_mono (bewley_coh_ge ha1 hz) (bewley_coh_ge ha2 hz)
      (by nlinarith : M.R * a1 + w * z + M.b < M.R * a2 + w * z + M.b)
  · intro hw a ha z' _ hzz
    have hz' : M.ymin ≤ w * z' := le_trans hz (by nlinarith)
    exact S.V_mono (bewley_coh_ge ha hz) (bewley_coh_ge ha hz')
      (by nlinarith : M.R * a + w * z + M.b < M.R * a + w * z' + M.b)
  · have hx := bewley_coh_ge ha hz
    have hd := S.hasDerivAt_V _ hx
    have hlin : HasDerivAt (fun a => M.R * a + w * z + M.b) M.R a := by
      simpa using (((hasDerivAt_id a).const_mul M.R).add_const (w * z)).add_const M.b
    have := hd.comp a hlin
    rw [S.envelope _ hx] at this
    have e : M.R * a + w * z - (S.sav (M.R * a + w * z + M.b) - M.b) =
        M.R * a + w * z + M.b - S.sav (M.R * a + w * z + M.b) := by ring
    simp only [bewley_V, bewley_pi]
    rw [e, mul_comm M.R (M.du _)]
    exact this
  · have hc := S.continuousOn_sav
    have hmaps : MapsTo (fun a => M.R * a + w * z + M.b) (Ici (-M.b)) (Ici M.xmin) :=
      fun a ha => bewley_coh_ge ha hz
    exact (hc.comp (by fun_prop) hmaps).sub continuousOn_const

/-- **Acemoglu, Exercise 17.20** (MS p. 694): prove Proposition 17.5 (`proposition_17_5`). -/
theorem exercise_17_20 {w z : ℝ} (hz : M.ymin ≤ w * z) :
    StrictConcaveOn ℝ (Ici (-M.b)) (fun a => bewley_V S w a z) ∧
    StrictMonoOn (fun a => bewley_V S w a z) (Ici (-M.b)) ∧
    ContinuousOn (fun a => bewley_pi S w a z) (Ici (-M.b)) :=
  ⟨(proposition_17_5 S hz).2.1, (proposition_17_5 S hz).2.2.1,
    (proposition_17_5 S hz).2.2.2.2.2⟩

/-- **Acemoglu, Proposition 17.6 (MS p. 665), corrected.** For `a ≥ −b` and `wz ≥ y_min`:
`π` is nondecreasing in `a` and (for `w ≥ 0`) in `z`; where the borrowing constraint is slack
(`π(a, z) > −b`) it is strictly increasing in `a`, and in `z` when `w > 0`. -/
theorem proposition_17_6 {w : ℝ} :
    (∀ z, M.ymin ≤ w * z → MonotoneOn (fun a => bewley_pi S w a z) (Ici (-M.b))) ∧
    (0 ≤ w → ∀ a, -M.b ≤ a → ∀ z z', M.ymin ≤ w * z → z ≤ z' →
      bewley_pi S w a z ≤ bewley_pi S w a z') ∧
    (∀ z a a', M.ymin ≤ w * z → -M.b ≤ a → a < a' → -M.b < bewley_pi S w a z →
      bewley_pi S w a z < bewley_pi S w a' z) ∧
    (0 < w → ∀ a z z', -M.b ≤ a → M.ymin ≤ w * z → z < z' → -M.b < bewley_pi S w a z →
      bewley_pi S w a z < bewley_pi S w a z') := by
  have hR := M.R_pos
  refine ⟨fun z hz a1 ha1 a2 ha2 h12 => ?_, fun hw a ha z z' hz hzz => ?_,
    fun z a a' hz ha haa hpos => ?_, fun hw a z z' ha hz hzz hpos => ?_⟩
  · have := S.sav_mono (bewley_coh_ge ha1 hz) (bewley_coh_ge ha2 hz)
      (by nlinarith : M.R * a1 + w * z + M.b ≤ M.R * a2 + w * z + M.b)
    simp only [bewley_pi]
    linarith
  · have hz' : M.ymin ≤ w * z' := le_trans hz (by nlinarith)
    have := S.sav_mono (bewley_coh_ge ha hz) (bewley_coh_ge ha hz')
      (by nlinarith : M.R * a + w * z + M.b ≤ M.R * a + w * z' + M.b)
    simp only [bewley_pi]
    linarith
  · simp only [bewley_pi] at hpos ⊢
    have := (S.sav_strictMono_of_pos (bewley_coh_ge ha hz)
      (by nlinarith : M.R * a + w * z + M.b < M.R * a' + w * z + M.b) (by linarith)).1
    linarith
  · simp only [bewley_pi] at hpos ⊢
    have := (S.sav_strictMono_of_pos (bewley_coh_ge ha hz)
      (by nlinarith : M.R * a + w * z + M.b < M.R * a + w * z' + M.b) (by linarith)).1
    linarith

/-- **Acemoglu, Exercise 17.21** (MS p. 694): prove Proposition 17.6, corrected
(`proposition_17_6`). -/
theorem exercise_17_21 {w : ℝ} (z : ℝ) (hz : M.ymin ≤ w * z) :
    MonotoneOn (fun a => bewley_pi S w a z) (Ici (-M.b)) :=
  (proposition_17_6 S).1 z hz

/-- **Proposition 17.6 as printed fails when `βR < 1`** (in `a`). By Miao's Lemma 8.3.2 the
constraint binds for cash on hand in `[x_min, x̂]` with `x̂ > x_min`; at the lowest income
`wz = y_min`, `π(−b, z) = π(−b + (x̂ − x_min)/R, z) = −b`. -/
theorem proposition_17_6_strict_fails (hβR : M.β * M.R < 1) {w z : ℝ} (hz : w * z = M.ymin) :
    ∃ a₁ a₂, -M.b = a₁ ∧ a₁ < a₂ ∧ bewley_pi S w a₁ z = -M.b ∧ bewley_pi S w a₂ z = -M.b := by
  obtain ⟨xhat, hxm, -, -, hzero⟩ := S.lemma_8_3_2 hβR
  have hR := M.R_pos
  have hx : ∀ a, M.R * a + w * z + M.b = M.xmin + M.R * (a + M.b) := fun a => by
    simp only [SIModel.xmin, SIModel.r, hz]; ring
  refine ⟨-M.b, -M.b + (xhat - M.xmin) / M.R, rfl, ?_, ?_, ?_⟩
  · have : 0 < (xhat - M.xmin) / M.R := div_pos (by linarith) hR
    linarith
  · have e0 : M.xmin + M.R * (-M.b + M.b) = M.xmin := by ring
    simp only [bewley_pi, hx, e0]
    rw [(hzero _ le_rfl).1 hxm.le]; ring
  · simp only [bewley_pi, hx]
    have e : M.xmin + M.R * (-M.b + (xhat - M.xmin) / M.R + M.b) = xhat := by
      field_simp; ring
    rw [e, (hzero _ hxm.le).1 le_rfl]; ring

/-- **Proposition 17.6 as printed fails when `βR < 1`** (in `z`): at `a = −b`, two endowments
with `y_min ≤ wz₁ < wz₂ ≤ y_min + (x̂ − x_min)` give the same policy `−b`. -/
theorem proposition_17_6_strict_fails_z (hβR : M.β * M.R < 1) {w : ℝ} (hw : 0 < w) :
    ∃ z₁ z₂, w * z₁ = M.ymin ∧ z₁ < z₂ ∧ bewley_pi S w (-M.b) z₁ = -M.b ∧
      bewley_pi S w (-M.b) z₂ = -M.b := by
  obtain ⟨xhat, hxm, -, -, hzero⟩ := S.lemma_8_3_2 hβR
  refine ⟨M.ymin / w, M.ymin / w + (xhat - M.xmin) / w, by field_simp, ?_, ?_, ?_⟩
  · have : 0 < (xhat - M.xmin) / w := div_pos (by linarith) hw
    linarith
  · have e : M.R * -M.b + w * (M.ymin / w) + M.b = M.xmin := by
      simp only [SIModel.xmin, SIModel.r]; field_simp; ring
    simp only [bewley_pi, e]
    rw [(hzero _ le_rfl).1 hxm.le]; ring
  · have e : M.R * -M.b + w * (M.ymin / w + (xhat - M.xmin) / w) + M.b = xhat := by
      simp only [SIModel.xmin, SIModel.r]; field_simp; ring
    simp only [bewley_pi, e]
    rw [(hzero _ hxm.le).1 le_rfl]; ring

end BewleyHousehold

section BewleyEquilibrium

variable {M : SIModel}

/-- **Acemoglu, stationary equilibrium of the Bewley economy (MS pp. 665–666).** The household
problem `M` (income `y = wz` with `z ∼ G`, so `M.law` is the image of `G` under `z ↦ wz`) has
the solution `S`; cash on hand has a stationary distribution `λ` (on `[x_min, ∞)`); factor
prices are `R = f′(k*) + 1 − δ` and `w = f(k*) − k*f′(k*)`; and mean next-period assets equal
`k*` (the book's `k(t+1) = ∫aʰ(t)dh` read with `aʰ(t+1)`). -/
def bewley_IsStationaryEqm (S : M.Solution) (lam : Measure ℝ) (G : Measure ℝ) (f df : ℝ → ℝ)
    (δ kstar w : ℝ) : Prop :=
  IsProbabilityMeasure lam ∧ lam (Iio M.xmin) = 0 ∧ bw_cohStationary S lam ∧
    M.law = G.map (fun z => w * z) ∧ M.R = df kstar + (1 - δ) ∧
    w = f kstar - kstar * df kstar ∧ ∫ x, (S.sav x - M.b) ∂lam = kstar

/-- Nondegenerate endowments give nondegenerate labour income when `w ≠ 0`. -/
theorem bewley_law_nondegenerate {G : Measure ℝ} {w : ℝ} (hw : w ≠ 0)
    (hG : ∀ c, ¬ ∀ᵐ z ∂G, z = c) : ∀ c, ¬ ∀ᵐ y ∂(G.map fun z => w * z), y = c := by
  intro c hc
  have hmeas : Measurable fun z : ℝ => w * z := measurable_const.mul measurable_id
  have hc := (ae_map_iff (p := fun y => y = c) hmeas.aemeasurable
    (measurableSet_singleton c)).1 hc
  refine hG (c / w) ?_
  filter_upwards [hc] with z hz
  field_simp
  linarith

/-- **Acemoglu, Proposition 17.7, (17.26) (MS p. 666).** In any stationary equilibrium of the
Bewley economy with nondegenerate endowments and `w ≠ 0`, `f′(k*) < β⁻¹ − (1 − δ)`. -/
theorem equation_17_26 {S : M.Solution} {lam G : Measure ℝ} {f df : ℝ → ℝ} {δ kstar w : ℝ}
    (heq : bewley_IsStationaryEqm S lam G f df δ kstar w) (hw : w ≠ 0)
    (hG : ∀ c, ¬ ∀ᵐ z ∂G, z = c) : df kstar < 1 / M.β - (1 - δ) := by
  obtain ⟨hprob, hsupp, hst, hlaw, hR, -, -⟩ := heq
  have hnd : ∀ c, ¬ ∀ᵐ y ∂M.law, y = c := by
    rw [hlaw]; exact bewley_law_nondegenerate hw hG
  have h := proposition_17_2_3_lt S hsupp hst hnd
  have hβ := M.β_pos
  rw [hR] at h
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hβ]
  linarith

/-- **Acemoglu, (17.27) (MS p. 666)**: with `f′` strictly decreasing (Assumption 1) and `k**` the
complete-markets steady state, `f′(k**) = β⁻¹ − (1 − δ)` (17.25), (17.26) gives `k* > k**`. -/
theorem equation_17_27 {df : ℝ → ℝ} {β δ kstar kss : ℝ} (hdf : StrictAntiOn df (Ioi 0))
    (hk : 0 < kstar) (hkss : 0 < kss) (h25 : df kss = 1 / β - (1 - δ))
    (h26 : df kstar < 1 / β - (1 - δ)) : kss < kstar := by
  by_contra hle
  have hle := not_lt.1 hle
  rcases hle.lt_or_eq with hlt | heq
  · have := hdf hk hkss hlt
    linarith
  · rw [heq] at h26; linarith

/-- **Acemoglu, Proposition 17.7 (MS p. 666), corrected**: in any stationary equilibrium of the
Bewley economy with nondegenerate endowments (`w ≠ 0`), the interest rate is below the rate of
time preference, `f′(k*) < β⁻¹ − (1 − δ)` (17.26), and capital exceeds the complete-markets
steady state, `k* > k**` (17.27). The proof replaces the book's sketch (via Exercise 16.10 and
the divergence of expected consumption) by Miao's stationary-martingale argument
(`proposition_17_2_3_lt`): the Euler inequality integrated against the stationary distribution
gives `βR ≤ 1`, and `βR = 1` would make `u′(c)` a stationary bounded martingale, forcing
constant income. -/
theorem proposition_17_7 {S : M.Solution} {lam G : Measure ℝ} {f df : ℝ → ℝ} {δ kstar w : ℝ}
    (heq : bewley_IsStationaryEqm S lam G f df δ kstar w) (hw : w ≠ 0)
    (hG : ∀ c, ¬ ∀ᵐ z ∂G, z = c) :
    M.β * M.R < 1 ∧ df kstar < 1 / M.β - (1 - δ) ∧
      ∀ kss, StrictAntiOn df (Ioi 0) → 0 < kstar → 0 < kss → df kss = 1 / M.β - (1 - δ) →
        kss < kstar := by
  have h26 := equation_17_26 heq hw hG
  refine ⟨?_, h26, fun kss hdf hk hkss h25 => equation_17_27 hdf hk hkss h25 h26⟩
  obtain ⟨hprob, hsupp, hst, hlaw, -, -, -⟩ := heq
  have hnd : ∀ c, ¬ ∀ᵐ y ∂M.law, y = c := by
    rw [hlaw]; exact bewley_law_nondegenerate hw hG
  exact proposition_17_2_3_lt S hsupp hst hnd

/-- **Proposition 17.6 as printed fails in every stationary equilibrium** (with nondegenerate
endowments, `w > 0`, and endowment `z` at the bottom of the income support): Proposition 17.7
gives `βR < 1`, and then the policy is flat in `a` at the borrowing limit. -/
theorem proposition_17_6_printed_fails_in_eqm {S : M.Solution} {lam G : Measure ℝ}
    {f df : ℝ → ℝ} {δ kstar w : ℝ} (heq : bewley_IsStationaryEqm S lam G f df δ kstar w)
    (hw : w ≠ 0) (hG : ∀ c, ¬ ∀ᵐ z ∂G, z = c) {z : ℝ} (hz : w * z = M.ymin) :
    ∃ a₁ a₂, a₁ < a₂ ∧ bewley_pi S w a₁ z = bewley_pi S w a₂ z := by
  obtain ⟨a₁, a₂, -, h12, h1, h2⟩ :=
    proposition_17_6_strict_fails S (proposition_17_7 heq hw hG).1 hz
  exact ⟨a₁, a₂, h12, h1.trans h2.symm⟩

end BewleyEquilibrium

section BewleyExample

/-- The household problem of the degenerate-income Bewley example: `β = 1/2`, `R = 2`, the natural
borrowing limit `b = wz_min/(R − 1) = 1/4` (`w = 1/2`, `z_min = 1/2`), labour income `wz = 1/2`
for sure (`G = δ₁`), `u(c) = 2√c`. -/
noncomputable def bewley_exModel : SIModel where
  β := 1 / 2
  R := 2
  b := 1 / 4
  ymin := 1 / 2
  ymax := 1 / 2
  μ := ⟨Measure.dirac (1 / 2), inferInstance⟩
  u := fun c => 2 * Real.sqrt c
  du := fun c => (Real.sqrt c)⁻¹
  β_pos := by norm_num
  β_lt_one := by norm_num
  R_pos := by norm_num
  b_nonneg := by norm_num
  ymin_le_ymax := le_rfl
  supp := by
    rw [ProbabilityMeasure.coe_mk, ae_dirac_eq]
    exact ⟨le_rfl, le_rfl⟩
  xmin_pos := by norm_num
  u_cont := (continuous_const.mul Real.continuous_sqrt).continuousOn
  hasDerivAt_u := fun c hc => by
    have := (Real.hasDerivAt_sqrt hc.ne').const_mul 2
    convert this using 1
    have : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    field_simp
  du_pos := fun c hc => inv_pos.2 (Real.sqrt_pos.2 hc)
  du_anti := fun a ha b _ hab =>
    inv_strictAnti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_lt_sqrt (le_of_lt ha) hab)
  du_cont := Real.continuous_sqrt.continuousOn.inv₀ fun c hc => (Real.sqrt_pos.2 hc).ne'
  inada_zero := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.sqrt_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact Real.sqrt_pos.2 hc
  inada_top := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop

theorem bewley_ex_xmin : bewley_exModel.xmin = 1 / 4 := by
  simp only [SIModel.xmin, SIModel.r, bewley_exModel]; norm_num

theorem bewley_ex_next (s y : ℝ) : bewley_exModel.next s y = 2 * s + y - 1 / 4 := by
  simp only [SIModel.next, SIModel.r, bewley_exModel]; ring

theorem bewley_ex_integral (f : ℝ → ℝ) : ∫ y, f y ∂bewley_exModel.law = f (1 / 2) := by
  simp [SIModel.law, bewley_exModel]

/-- `√a + √b ≤ 2√((a + b)/2)` for `a, b ≥ 0` (concavity of `√`). -/
theorem bewley_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ 2 * Real.sqrt ((a + b) / 2) := by
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 ≤ p ∧ a = p ^ 2 := ⟨Real.sqrt a, Real.sqrt_nonneg _,
    (Real.sq_sqrt ha).symm⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 ≤ q ∧ b = q ^ 2 := ⟨Real.sqrt b, Real.sqrt_nonneg _,
    (Real.sq_sqrt hb).symm⟩
  rw [Real.sqrt_sq hp, Real.sqrt_sq hq]
  have h1 : ((p + q) / 2) ^ 2 ≤ (p ^ 2 + q ^ 2) / 2 := by nlinarith [sq_nonneg (p - q)]
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (by positivity)] at h2
  linarith

/-- The solution of the example in cash on hand: consumption is permanent income,
`c(x) = x/2 + 1/8`, saving `â(x) = (x − 1/4)/2` (assets constant), `V(x) = 4√(x/2 + 1/8)`. -/
noncomputable def bewley_exSolution : bewley_exModel.Solution where
  V := fun x => 4 * Real.sqrt (x / 2 + 1 / 8)
  dV := fun x => (Real.sqrt (x / 2 + 1 / 8))⁻¹
  sav := fun x => (x - 1 / 4) / 2
  hasDerivAt_V := fun x hx => by
    rw [bewley_ex_xmin] at hx
    have hz : 0 < x / 2 + 1 / 8 := by linarith
    have h1 : HasDerivAt (fun x => x / 2 + 1 / 8) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).div_const 2).add_const (1 / 8)
    have h2 := (h1.sqrt hz.ne').const_mul 4
    convert h2 using 1
    have : Real.sqrt (x / 2 + 1 / 8) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
    field_simp
    ring
  dV_cont := by
    rw [bewley_ex_xmin]
    refine (Real.continuous_sqrt.comp (by fun_prop : Continuous fun x : ℝ => x / 2 + 1 / 8)
      ).continuousOn.inv₀ fun x hx => (Real.sqrt_pos.2 ?_).ne'
    have : (1 : ℝ) / 4 ≤ x := hx
    linarith
  V_mono := by
    rw [bewley_ex_xmin]
    intro a ha b _ hab
    have ha' : (1 : ℝ) / 4 ≤ a := ha
    have := Real.sqrt_lt_sqrt (by linarith) (by linarith : a / 2 + 1 / 8 < b / 2 + 1 / 8)
    simp only
    linarith
  V_concave := by
    rw [bewley_ex_xmin]
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _) ?_ ?_
    · exact (continuous_const.mul (Real.continuous_sqrt.comp
        (by fun_prop : Continuous fun x : ℝ => x / 2 + 1 / 8))).continuousOn
    · rw [interior_Ici]
      intro a ha b hb hab
      have ha' : (1 : ℝ) / 4 < a := ha
      have hza : 0 < a / 2 + 1 / 8 := by linarith
      have hzb : 0 < b / 2 + 1 / 8 := by linarith [show (1 : ℝ) / 4 < b from hb]
      have hd : ∀ x : ℝ, 0 < x / 2 + 1 / 8 →
          deriv (fun x => 4 * Real.sqrt (x / 2 + 1 / 8)) x = (Real.sqrt (x / 2 + 1 / 8))⁻¹ :=
        fun x hz => by
          have h1 : HasDerivAt (fun x => x / 2 + 1 / 8) (1 / 2) x := by
            simpa using ((hasDerivAt_id x).div_const 2).add_const (1 / 8)
          rw [((h1.sqrt hz.ne').const_mul 4).deriv]
          have : Real.sqrt (x / 2 + 1 / 8) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
          field_simp
          ring
      rw [hd a hza, hd b hzb]
      exact inv_strictAnti₀ (Real.sqrt_pos.2 hza) (Real.sqrt_lt_sqrt hza.le (by linarith))
  sav_mem := fun x hx => by
    rw [bewley_ex_xmin] at hx
    exact ⟨by linarith, by linarith⟩
  bellman := fun x hx => by
    rw [bewley_ex_xmin] at hx
    rw [bewley_ex_integral, bewley_ex_next]
    simp only [bewley_exModel]
    have e1 : x - (x - 1 / 4) / 2 = x / 2 + 1 / 8 := by ring
    have e2 : (2 * ((x - 1 / 4) / 2) + 1 / 2 - 1 / 4) / 2 + 1 / 8 = x / 2 + 1 / 8 := by ring
    rw [e1, e2]
    ring
  bellman_le := fun x hx s hs => by
    rw [bewley_ex_xmin] at hx
    rw [bewley_ex_integral, bewley_ex_next]
    simp only [bewley_exModel]
    have e : (2 * s + 1 / 2 - 1 / 4) / 2 + 1 / 8 = s + 1 / 4 := by ring
    rw [e]
    have := bewley_sqrt_add_le (a := x - s) (b := s + 1 / 4) (by linarith [hs.2])
      (by linarith [hs.1])
    have e2 : (x - s + (s + 1 / 4)) / 2 = x / 2 + 1 / 8 := by ring
    rw [e2] at this
    linarith
  envelope := fun x _ => by
    simp only [bewley_exModel]
    congr 2
    ring

/-- **Acemoglu, Proposition 17.7 (MS p. 666), printed form false: income risk is needed.** The
text lets `G` be any distribution on `[z_min, z_max]`. With `G = δ₁` on `[1/2, 2]`, `w = 1/2`,
`f(k) = 2√k`, `δ = 1`, `β = 1/2`, the natural limit `b = 1/4` and `k* = 1/4`, the economy has a
stationary equilibrium (`bewley_exSolution`, cash on hand `5/4` for every household) in which
`βR = 1`: `f′(k*) = 2 = β⁻¹ − (1 − δ)`, so (17.26) fails, and `k* = k** = 1/4`, so (17.27) fails.
(The corrected `proposition_17_7` assumes `G` nondegenerate.) This is also an instance of
`bewley_IsStationaryEqm` and of the hypotheses of `proposition_17_5` and `proposition_17_6`. -/
theorem proposition_17_7_printed_false :
    bewley_IsStationaryEqm bewley_exSolution (Measure.dirac (5 / 4)) (Measure.dirac 1)
      (fun k => 2 * Real.sqrt k) (fun k => (Real.sqrt k)⁻¹) 1 (1 / 4) (1 / 2) ∧
    bewley_exModel.b = bewley_b (1 / 2) (1 / 2) bewley_exModel.R ∧
    bewley_exModel.β * bewley_exModel.R = 1 ∧
    ¬ ((Real.sqrt (1 / 4))⁻¹ < 1 / bewley_exModel.β - (1 - 1)) ∧
    (Real.sqrt (1 / 4))⁻¹ = 1 / bewley_exModel.β - (1 - 1) := by
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hβ : bewley_exModel.β = 1 / 2 := rfl
  have hR : bewley_exModel.R = 2 := rfl
  refine ⟨⟨inferInstance, ?_, fun A _ => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [bewley_ex_xmin, Measure.dirac_apply]
    norm_num [Set.indicator_apply]
  · rw [lintegral_dirac]
    have hn : bewley_exModel.next (bewley_exSolution.sav (5 / 4)) = fun y => y + 3 / 4 := by
      funext y
      rw [bewley_ex_next]
      simp only [bewley_exSolution]
      ring
    rw [hn]
    simp only [SIModel.law, bewley_exModel, ProbabilityMeasure.coe_mk, Measure.dirac_apply]
    have e : (1 / 2 : ℝ) + 3 / 4 = 5 / 4 := by norm_num
    by_cases h : (5 / 4 : ℝ) ∈ A
    · have h' : (1 / 2 : ℝ) + 3 / 4 ∈ A := by rw [e]; exact h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem (s := {y : ℝ | y + 3 / 4 ∈ A}) h']
      rfl
    · have h' : (1 / 2 : ℝ) + 3 / 4 ∉ A := by rw [e]; exact h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (s := {y : ℝ | y + 3 / 4 ∈ A}) h']
  · simp only [SIModel.law, bewley_exModel, ProbabilityMeasure.coe_mk]
    rw [Measure.map_dirac' (f := fun z : ℝ => 1 / 2 * z) (by fun_prop)]
    norm_num
  · simp only [hR, hs]; norm_num
  · simp only [hs]; norm_num
  · rw [integral_dirac]
    simp only [bewley_exSolution, bewley_exModel]
    norm_num
  · simp only [bewley_b, bewley_exModel]; norm_num
  · rw [hβ, hR]; norm_num
  · rw [hs, hβ]; norm_num
  · rw [hs, hβ]; norm_num

end BewleyExample

end Acemoglu.StochasticGrowth
