/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluTradeAndGrowth.ProductCycle

/-! # Learning by doing, trade and growth

Acemoglu, *Introduction to Modern Economic Growth*, §19.7 (MS pp. 792–796), (19.56)–(19.59),
Propositions 19.15–19.16 and Exercises 19.31–19.33 (MS p. 806).

* Closed economy: (19.58)–(19.59) (`equation_19_59`, relative price
  `learningByDoing_relative_price`). The learning dynamics `Ȧ = ηL¹(A)A` has the first integral
  `G((ε−1)log A) = G(v₀) + (ε−1)ηt`, `G(v) = v − e^{−v}`; this gives existence
  (`learningByDoing_closedPath_spec`) and uniqueness (`learningByDoing_closed_unique`).
* Proposition 19.15 (`proposition_19_15`): `L¹` rises monotonically to `1`, income grows at
  `η(L¹)² → η`. **Corrections**: `L¹_s(0) < 1/2` for the South
  (`proposition_19_15_initial_printed_false`); for `ε = 1` income grows at `η/4`, not `η/2`
  (`proposition_19_15_cobb_douglas`, `proposition_19_15_cobb_douglas_printed_false`).
* Free trade (`LBDTradeEqm`): unique full specialisation when `λA_s^ε ≤ A_n`
  (`learningByDoing_trade_static`), Southern learning when `λA_s^ε > A_n`
  (`learningByDoing_south_learns`). World price misprint:
  `learningByDoing_world_price_printed_false`.
* Proposition 19.16 (`proposition_19_16`, `proposition_19_16_exists`): `L¹ = (1, 0)` for all `t`,
  `Y_n/Y_s = A_n^{(ε−1)/ε}`; world growth `→ η` for `ε > 1`; **for `ε = 1` world growth is `η/2`**
  (`proposition_19_16_world_growth_printed_false`).
* Exercise 19.32 (3) (`ε < 1`: equal incomes), (4) (late opening need not give specialisation);
  Exercise 19.33 (1) (corrected size condition), Southern share.
-/

namespace Acemoglu.TradeAndGrowth

open Filter Topology

section LearningByDoing

/-- Acemoglu, (19.59), MS p. 794: the closed-economy employment share of sector 1,
`L¹ = A^{ε−1}/(1 + A^{ε−1})`. -/
noncomputable def learningByDoing_L1 (ε A : ℝ) : ℝ := A ^ (ε - 1) / (1 + A ^ (ε - 1))

/-- Acemoglu, §19.7, MS p. 794: with `γ = 1/2` the final good is the CES index of
`productCycle_ces` with weights `1/2`, and the ratio of marginal products of the two
intermediates is `(X¹/X²)^{−1/ε}` (from `equation_19_49`): this is the relative price
`p¹/p²` set by profit-maximising final-good producers. -/
theorem learningByDoing_relative_price {ε X1 X2 : ℝ} (hε : 1 < ε) (hX1 : 0 < X1) (hX2 : 0 < X2) :
    ∃ d1 d2 : ℝ, HasDerivAt (fun x => productCycle_ces ε (1 / 2) (1 / 2) x X2) (1 / 2 * d1) X1 ∧
      HasDerivAt (fun x => productCycle_ces ε (1 / 2) (1 / 2) X1 x) (1 / 2 * d2) X2 ∧
      d1 / d2 = (X1 / X2) ^ (-(1 / ε)) := by
  obtain ⟨d1, d2, h1, h2, h3, -⟩ := equation_19_49 (Nn := 1 / 2) (No := 1 / 2) (pn := 1)
    (po := 1) hε (by norm_num) (by norm_num) hX1 hX2 one_pos one_pos
  exact ⟨d1, d2, h1, h2, h3⟩

/-- Acemoglu, (19.58)–(19.59), MS pp. 793–794: with both sectors active, equal marginal value
products `p¹A = p²` and `p¹/p² = (AL¹/(1−L¹))^{−1/ε}` hold iff `L¹ = A^{ε−1}/(1+A^{ε−1})`. -/
theorem equation_19_59 {ε A L : ℝ} (hε : 0 < ε) (hA : 0 < A) (hL0 : 0 < L) (hL1 : L < 1) :
    A * (A * L / (1 - L)) ^ (-(1 / ε)) = 1 ↔ L = learningByDoing_L1 ε A := by
  have h1L : 0 < 1 - L := by linarith
  have hx : 0 < A * L / (1 - L) := by positivity
  have hu : 0 < A ^ (ε - 1) := by positivity
  have step1 : A * (A * L / (1 - L)) ^ (-(1 / ε)) = 1 ↔ A * L / (1 - L) = A ^ ε := by
    rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, div_eq_one_iff_eq (by positivity)]
    constructor
    · intro h
      calc A * L / (1 - L) = ((A * L / (1 - L)) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul hx.le, show 1 / ε * ε = 1 by field_simp, Real.rpow_one]
        _ = A ^ ε := by rw [← h]
    · intro h
      rw [h, ← Real.rpow_mul hA.le, show ε * (1 / ε) = 1 by field_simp, Real.rpow_one]
  rw [step1, learningByDoing_L1, div_eq_iff h1L.ne', eq_div_iff (by positivity)]
  have hAe : A ^ ε = A * A ^ (ε - 1) := by
    rw [← Real.rpow_one_add' hA.le (by linarith)]; ring_nf
  rw [hAe]
  constructor
  · intro h
    have : A * (L - A ^ (ε - 1) * (1 - L)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · intro h
    have : L = A ^ (ε - 1) * (1 - L) := by linarith
    rw [mul_assoc, ← this]

/-- The share (19.59) lies in `(0, 1)`. -/
theorem learningByDoing_L1_mem {ε A : ℝ} (hA : 0 < A) :
    0 < learningByDoing_L1 ε A ∧ learningByDoing_L1 ε A < 1 := by
  unfold learningByDoing_L1
  have hu : 0 < A ^ (ε - 1) := by positivity
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

/-- Acemoglu, Proposition 19.15, MS p. 794: with `A(0) = 1` (the North), `L¹(0) = 1/2`. -/
theorem learningByDoing_L1_one (ε : ℝ) : learningByDoing_L1 ε 1 = 1 / 2 := by
  unfold learningByDoing_L1; rw [Real.one_rpow]; norm_num

/-- Acemoglu, Proposition 19.15, MS p. 794 (corrected): with `A(0) = 1−δ < 1` (the South) and
`ε > 1`, `L¹(0) < 1/2`. -/
theorem learningByDoing_L1_lt_half {ε A : ℝ} (hε : 1 < ε) (hA0 : 0 < A) (hA1 : A < 1) :
    learningByDoing_L1 ε A < 1 / 2 := by
  unfold learningByDoing_L1
  have hu : A ^ (ε - 1) < 1 := Real.rpow_lt_one hA0.le hA1 (by linarith)
  have hu0 : 0 < A ^ (ε - 1) := by positivity
  rw [div_lt_iff₀ (by positivity)]; linarith

/-- Acemoglu, Proposition 19.15, MS p. 794: **"`L¹_j(0) = 1/2` for all `j`" is false**: for the
South, `A_s(0) = 1−δ`, and (19.59) gives `L¹_s(0) < 1/2` (here `ε = 2`, `δ = 1/2`: `1/3`). -/
theorem proposition_19_15_initial_printed_false :
    ¬ ∀ ε δ : ℝ, 1 < ε → 0 < δ → δ < 1 → learningByDoing_L1 ε (1 - δ) = 1 / 2 := by
  intro h
  have := h 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 := learningByDoing_L1_lt_half (ε := 2) (A := 1 - 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  linarith

/-- For `ε > 1` the share (19.59) is strictly increasing in `A > 0`. -/
theorem learningByDoing_L1_strictMono {ε : ℝ} (hε : 1 < ε) :
    StrictMonoOn (learningByDoing_L1 ε) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  unfold learningByDoing_L1
  have hu : a ^ (ε - 1) < b ^ (ε - 1) := Real.rpow_lt_rpow ha'.le hab (by linarith)
  have hua : 0 < a ^ (ε - 1) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For `ε > 1` the share (19.59) tends to `1` as `A → ∞`. -/
theorem learningByDoing_L1_tendsto {ε : ℝ} (hε : 1 < ε) :
    Tendsto (learningByDoing_L1 ε) atTop (𝓝 1) := by
  have hu : Tendsto (fun A : ℝ => A ^ (ε - 1)) atTop atTop := tendsto_rpow_atTop (by linarith)
  have h1 : Tendsto (fun A : ℝ => 1 / (1 + A ^ (ε - 1))) atTop (𝓝 0) :=
    (tendsto_const_nhds.add_atTop hu).inv_tendsto_atTop.congr (fun A => (one_div _).symm)
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with A hA
  unfold learningByDoing_L1
  have : 0 < 1 + A ^ (ε - 1) := by positivity
  field_simp
  ring

/-- The first integral of the closed-economy learning dynamics: with `v = (ε−1)log A`, (19.56)
and (19.59) give `v̇ = (ε−1)η/(1+e^{−v})`, i.e. `d/dt G(v) = (ε−1)η` for
`G(v) = v − e^{−v}`. -/
noncomputable def learningByDoing_G (v : ℝ) : ℝ := v - Real.exp (-v)

/-- `G` is strictly increasing. -/
theorem learningByDoing_G_strictMono : StrictMono learningByDoing_G := by
  intro a b hab
  unfold learningByDoing_G
  have : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.2 (by linarith)
  linarith

/-- `G` is continuous. -/
theorem learningByDoing_G_continuous : Continuous learningByDoing_G := by
  unfold learningByDoing_G; fun_prop

/-- `G(v) ≤ v`. -/
theorem learningByDoing_G_le (v : ℝ) : learningByDoing_G v ≤ v := by
  unfold learningByDoing_G; linarith [Real.exp_pos (-v)]

/-- `G : ℝ → ℝ` is onto. -/
theorem learningByDoing_G_surjective : Function.Surjective learningByDoing_G := by
  refine learningByDoing_G_continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with v hv
    unfold learningByDoing_G
    have : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    simp only [id]; linarith
  · exact tendsto_atBot_mono learningByDoing_G_le tendsto_id

/-- `G'(v) = 1 + e^{−v}`. -/
theorem learningByDoing_G_hasDerivAt (v : ℝ) :
    HasDerivAt learningByDoing_G (1 + Real.exp (-v)) v := by
  have h := (hasDerivAt_id' v).sub ((hasDerivAt_neg' v).exp)
  unfold learningByDoing_G
  convert h using 1
  ring

/-- `G` as an order isomorphism of `ℝ`. -/
noncomputable def learningByDoing_Giso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective learningByDoing_G learningByDoing_G_strictMono
    learningByDoing_G_surjective

/-- The order isomorphism applies `G`. -/
theorem learningByDoing_Giso_apply (v : ℝ) : learningByDoing_Giso v = learningByDoing_G v := rfl

/-- The inverse of `G` is differentiable with derivative `1/(1 + e^{−G⁻¹(y)})`. -/
theorem learningByDoing_Ginv_hasDerivAt (y : ℝ) :
    HasDerivAt learningByDoing_Giso.symm
      (1 + Real.exp (-learningByDoing_Giso.symm y))⁻¹ y := by
  refine HasDerivAt.of_local_left_inverse learningByDoing_Giso.symm.continuous.continuousAt
    (learningByDoing_G_hasDerivAt _) (by positivity) (Eventually.of_forall fun z => ?_)
  rw [← learningByDoing_Giso_apply, OrderIso.apply_symm_apply]

/-- At `A = e^{v/(ε−1)}`, the share (19.59) is `1/(1+e^{−v})`. -/
theorem learningByDoing_L1_exp {ε v : ℝ} (hε : 1 < ε) :
    learningByDoing_L1 ε (Real.exp (v / (ε - 1))) = 1 / (1 + Real.exp (-v)) := by
  unfold learningByDoing_L1
  rw [← Real.exp_mul, div_mul_cancel₀ _ (by linarith : ε - 1 ≠ 0), Real.exp_neg]
  have := Real.exp_pos v
  field_simp
  ring

/-- The closed-economy path of productivity from `A(0) = A₀`:
`A(t) = exp(G⁻¹(G((ε−1)log A₀) + (ε−1)ηt)/(ε−1))`. -/
noncomputable def learningByDoing_closedPath (ε η A0 : ℝ) (t : ℝ) : ℝ :=
  Real.exp (learningByDoing_Giso.symm
    (learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * t) / (ε - 1))

/-- Acemoglu, (19.56), (19.59), MS pp. 793–794: **the closed-economy path exists**: it starts
at `A₀`, stays positive, and solves `Ȧ = ηL¹(A)A` on all of `ℝ`. -/
theorem learningByDoing_closedPath_spec {ε η A0 : ℝ} (hε : 1 < ε) (hA0 : 0 < A0) :
    learningByDoing_closedPath ε η A0 0 = A0 ∧
    ∀ t, 0 < learningByDoing_closedPath ε η A0 t ∧
      HasDerivAt (learningByDoing_closedPath ε η A0)
        (η * learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t) *
          learningByDoing_closedPath ε η A0 t) t := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  refine ⟨?_, fun t => ⟨by unfold learningByDoing_closedPath; positivity, ?_⟩⟩
  · unfold learningByDoing_closedPath
    rw [mul_zero, add_zero, ← learningByDoing_Giso_apply, OrderIso.symm_apply_apply,
      mul_div_cancel_left₀ _ hε1, Real.exp_log hA0]
  · set y : ℝ → ℝ := fun s => learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * s
    have hy : HasDerivAt y ((ε - 1) * η) t := by
      have := ((hasDerivAt_id' t).const_mul ((ε - 1) * η)).const_add
        (learningByDoing_G ((ε - 1) * Real.log A0))
      simpa [y] using this
    have hv := (learningByDoing_Ginv_hasDerivAt (y t)).comp t hy
    have hA := (hv.div_const (ε - 1)).exp
    have e : learningByDoing_closedPath ε η A0 = fun s =>
        Real.exp ((learningByDoing_Giso.symm ∘ y) s / (ε - 1)) := rfl
    rw [e]
    convert hA using 1
    simp only [Function.comp]
    rw [learningByDoing_L1_exp hε]
    have := Real.exp_pos (-learningByDoing_Giso.symm (y t))
    field_simp

/-- Along any positive solution of `Ȧ = ηL¹(A)A` on `[0, ∞)`, `G((ε−1)log A)` grows linearly
at rate `(ε−1)η`. -/
theorem learningByDoing_closed_invariant {ε η A0 : ℝ} {A : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ t → 0 < A t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (η * learningByDoing_L1 ε (A t) * A t) t) (h0 : A 0 = A0) :
    ∀ t, 0 ≤ t → learningByDoing_G ((ε - 1) * Real.log (A t)) =
      learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * t := by
  have hw : ∀ s, 0 ≤ s → HasDerivAt (fun x => learningByDoing_G ((ε - 1) * Real.log (A x)))
      ((ε - 1) * η) s := by
    intro s hs
    have hAs := hpos s hs
    have h1 := (((hA s hs).log hAs.ne').const_mul (ε - 1))
    have h2 := (learningByDoing_G_hasDerivAt ((ε - 1) * Real.log (A s))).comp s h1
    have h3 : HasDerivAt (fun x => learningByDoing_G ((ε - 1) * Real.log (A x)))
        ((1 + Real.exp (-((ε - 1) * Real.log (A s)))) *
          ((ε - 1) * (η * learningByDoing_L1 ε (A s) * A s / A s))) s := h2
    convert h3 using 1
    have hu : Real.exp (-((ε - 1) * Real.log (A s))) = 1 / A s ^ (ε - 1) := by
      rw [Real.rpow_def_of_pos hAs, one_div, ← Real.exp_neg]
      ring_nf
    rw [hu]
    unfold learningByDoing_L1
    have : 0 < A s ^ (ε - 1) := by positivity
    field_simp
    ring
  intro t ht
  have := eq_of_has_deriv_right_eq (a := 0) (b := t)
    (f := fun x => learningByDoing_G ((ε - 1) * Real.log (A x)))
    (g := fun x => learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * x)
    (f' := fun _ => (ε - 1) * η)
    (fun x hx => (hw x hx.1).hasDerivWithinAt)
    (fun x _ => by
      have := ((hasDerivAt_id' x).const_mul ((ε - 1) * η)).const_add
        (learningByDoing_G ((ε - 1) * Real.log A0))
      simpa using this.hasDerivWithinAt)
    (fun x hx => (hw x hx.1).continuousAt.continuousWithinAt)
    (by fun_prop) (by simp [h0]) t ⟨ht, le_rfl⟩
  simpa using this

/-- **Uniqueness**: every positive solution of `Ȧ = ηL¹(A)A` on `[0, ∞)` from `A₀` is
`learningByDoing_closedPath`. -/
theorem learningByDoing_closed_unique {ε η A0 : ℝ} {A : ℝ → ℝ} (hε : 1 < ε)
    (hpos : ∀ t, 0 ≤ t → 0 < A t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (η * learningByDoing_L1 ε (A t) * A t) t) (h0 : A 0 = A0) :
    ∀ t, 0 ≤ t → A t = learningByDoing_closedPath ε η A0 t := by
  intro t ht
  have h := learningByDoing_closed_invariant hpos hA h0 t ht
  rw [← learningByDoing_Giso_apply] at h
  have h' := congrArg learningByDoing_Giso.symm h
  rw [OrderIso.symm_apply_apply] at h'
  unfold learningByDoing_closedPath
  rw [← h', mul_div_cancel_left₀ _ (by linarith : ε - 1 ≠ 0), Real.exp_log (hpos t ht)]

/-- Closed-economy output `Y(A) = 2^{−ε/(ε−1)}(1 + A^{ε−1})^{1/(ε−1)}` (`γ = 1/2`). -/
noncomputable def learningByDoing_closedOutput (ε A : ℝ) : ℝ :=
  (1 / 2) ^ (ε / (ε - 1)) * (1 + A ^ (ε - 1)) ^ (1 / (ε - 1))

/-- Acemoglu, §19.7, MS p. 794: at the allocation (19.59), the CES output
`[½(AL¹)^{(ε−1)/ε} + ½(1−L¹)^{(ε−1)/ε}]^{ε/(ε−1)}` equals `learningByDoing_closedOutput`. -/
theorem learningByDoing_closed_output {ε A : ℝ} (hε : 1 < ε) (hA : 0 < A) :
    productCycle_ces ε (1 / 2) (1 / 2) (A * learningByDoing_L1 ε A)
      (1 - learningByDoing_L1 ε A) = learningByDoing_closedOutput ε A := by
  have hε0 : 0 < ε := by linarith
  have hε1 : ε - 1 ≠ 0 := by linarith
  set u := A ^ (ε - 1) with hu
  have hu0 : 0 < u := by positivity
  set q := (ε - 1) / ε with hq
  have hL : learningByDoing_L1 ε A = u / (1 + u) := rfl
  have h1L : 1 - learningByDoing_L1 ε A = 1 / (1 + u) := by rw [hL]; field_simp; ring
  have hAq : A ^ q * u ^ q = u := by
    rw [hu, ← Real.rpow_mul hA.le, ← Real.rpow_add hA, hq]
    congr 1
    field_simp
    ring
  have hX1 : (A * (u / (1 + u))) ^ q = u / (1 + u) ^ q := by
    rw [Real.mul_rpow hA.le (by positivity), Real.div_rpow hu0.le (by positivity),
      mul_div_assoc', hAq]
  have hX2 : (1 / (1 + u)) ^ q = 1 / (1 + u) ^ q := by
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  have hsum : 1 / 2 * (u / (1 + u) ^ q) + 1 / 2 * (1 / (1 + u) ^ q) =
      1 / 2 * (1 + u) ^ (1 / ε) := by
    rw [show (1 : ℝ) / ε = 1 - q by rw [hq]; field_simp; ring, Real.rpow_sub (by positivity),
      Real.rpow_one]
    ring
  unfold productCycle_ces learningByDoing_closedOutput
  rw [← hq, hL, ← hL, h1L, hL, hX1, hX2, hsum,
    Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
  congr 2
  field_simp

/-- Along the closed path, `L¹(t) = 1/(1+e^{−v(t)})` with `v(t) = G⁻¹(G(v₀) + (ε−1)ηt)`. -/
theorem learningByDoing_closedPath_L1 {ε η A0 : ℝ} (hε : 1 < ε) (t : ℝ) :
    learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t) =
      1 / (1 + Real.exp (-learningByDoing_Giso.symm
        (learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * t))) :=
  learningByDoing_L1_exp hε

/-- Along `Ȧ = ηL¹(A)A`, output grows at `Ẏ/Y = η(L¹)²`. -/
theorem learningByDoing_closedOutput_hasDerivAt {ε η : ℝ} {A : ℝ → ℝ} {t : ℝ} (hε : 1 < ε)
    (hpos : 0 < A t) (hA : HasDerivAt A (η * learningByDoing_L1 ε (A t) * A t) t) :
    HasDerivAt (fun s => learningByDoing_closedOutput ε (A s))
      (η * learningByDoing_L1 ε (A t) ^ 2 * learningByDoing_closedOutput ε (A t)) t := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hu : 0 < A t ^ (ε - 1) := by positivity
  have h1 := ((hA.rpow_const (p := ε - 1) (Or.inl hpos.ne')).const_add 1).rpow_const
    (p := 1 / (ε - 1)) (Or.inl (by positivity))
  have h2 := h1.const_mul ((1 / 2 : ℝ) ^ (ε / (ε - 1)))
  unfold learningByDoing_closedOutput
  convert h2 using 1
  have e1 : A t ^ (ε - 1 - 1) = A t ^ (ε - 1) / A t := Real.rpow_sub_one hpos.ne' (ε - 1)
  have e2 : (1 + A t ^ (ε - 1)) ^ (1 / (ε - 1) - 1) =
      (1 + A t ^ (ε - 1)) ^ (1 / (ε - 1)) / (1 + A t ^ (ε - 1)) :=
    Real.rpow_sub_one (by positivity) _
  rw [e1, e2]
  unfold learningByDoing_L1
  field_simp

/-- Acemoglu, Proposition 19.15 (`ε > 1`) and Exercise 19.31, MS p. 794: **learning by doing
in autarky**. From any `A(0) = A₀ > 0`, the equilibrium productivity path exists and is unique;
the employment share `L¹(t)` of (19.59) is strictly increasing and converges to `1`; and income
`Y(t)` grows at `η L¹(t)² → η`. (`L¹(0) = 1/2` for the North: `learningByDoing_L1_one`; the South
starts below `1/2`: `learningByDoing_L1_lt_half`.) -/
theorem proposition_19_15 {ε η A0 : ℝ} (hε : 1 < ε) (hη : 0 < η) (hA0 : 0 < A0) :
    (learningByDoing_closedPath ε η A0 0 = A0 ∧
      ∀ t, 0 < learningByDoing_closedPath ε η A0 t ∧
        HasDerivAt (learningByDoing_closedPath ε η A0)
          (η * learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t) *
            learningByDoing_closedPath ε η A0 t) t) ∧
    (∀ A : ℝ → ℝ, (∀ t, 0 ≤ t → 0 < A t) →
      (∀ t, 0 ≤ t → HasDerivAt A (η * learningByDoing_L1 ε (A t) * A t) t) → A 0 = A0 →
      ∀ t, 0 ≤ t → A t = learningByDoing_closedPath ε η A0 t) ∧
    StrictMono (fun t => learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t)) ∧
    Tendsto (fun t => learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t)) atTop
      (𝓝 1) ∧
    (∀ t, HasDerivAt (fun s => learningByDoing_closedOutput ε (learningByDoing_closedPath ε η A0 s))
      (η * learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t) ^ 2 *
        learningByDoing_closedOutput ε (learningByDoing_closedPath ε η A0 t)) t) ∧
    Tendsto (fun t => η * learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t) ^ 2) atTop
      (𝓝 η) := by
  have hspec := learningByDoing_closedPath_spec (η := η) hε hA0
  set y : ℝ → ℝ := fun t => learningByDoing_G ((ε - 1) * Real.log A0) + (ε - 1) * η * t
  have hy : StrictMono y := by
    intro a b hab
    have : 0 < (ε - 1) * η := mul_pos (by linarith) hη
    simp only [y]; nlinarith
  have hyt : Tendsto y atTop atTop := by
    refine tendsto_atTop_add_const_left _ _ ?_
    exact tendsto_id.const_mul_atTop (mul_pos (by linarith) hη)
  have hL : (fun t => learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t)) =
      fun t => 1 / (1 + Real.exp (-learningByDoing_Giso.symm (y t))) :=
    funext fun t => learningByDoing_closedPath_L1 hε t
  have hv : Tendsto (fun t => learningByDoing_Giso.symm (y t)) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) hyt
    have := learningByDoing_G_le (learningByDoing_Giso.symm (y t))
    rwa [← learningByDoing_Giso_apply, OrderIso.apply_symm_apply] at this
  have hlim : Tendsto (fun t => learningByDoing_L1 ε (learningByDoing_closedPath ε η A0 t))
      atTop (𝓝 1) := by
    rw [hL]
    have he : Tendsto (fun t => Real.exp (-learningByDoing_Giso.symm (y t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hv)
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add he).inv₀ (by norm_num)
    simpa using this
  refine ⟨hspec, fun A hpos hA h0 => learningByDoing_closed_unique hε hpos hA h0, ?_, hlim,
    fun t => learningByDoing_closedOutput_hasDerivAt hε (hspec.2 t).1 (hspec.2 t).2, ?_⟩
  · rw [hL]
    intro a b hab
    have hab' := learningByDoing_Giso.symm.strictMono (hy hab)
    have : Real.exp (-learningByDoing_Giso.symm (y b)) <
        Real.exp (-learningByDoing_Giso.symm (y a)) := Real.exp_lt_exp.2 (by linarith)
    have h1 := Real.exp_pos (-learningByDoing_Giso.symm (y b))
    simp only
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have := (hlim.pow 2).const_mul η
    simpa using this

/-- Acemoglu, Proposition 19.15 (`ε = 1`), MS p. 794: with Cobb–Douglas final good (`γ = 1/2`),
`p¹/p² = X²/X¹`, so `p¹A = p²` iff `L¹ = 1/2`. -/
theorem learningByDoing_cd_allocation {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    A * ((1 - L) / (A * L)) = 1 ↔ L = 1 / 2 := by
  rw [mul_div_assoc', div_eq_one_iff_eq (by positivity)]
  constructor <;> intro h
  · have : A * (1 - 2 * L) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · rw [h]; ring

/-- Cobb–Douglas output at `L¹ = 1/2`: `Y = (A/2)^{1/2}(1/2)^{1/2}`. -/
noncomputable def learningByDoing_cdOutput (A : ℝ) : ℝ := (A * (1 / 2)) ^ (1 / 2 : ℝ) *
  (1 - 1 / 2) ^ (1 / 2 : ℝ)

/-- Acemoglu, Proposition 19.15 (`ε = 1`), MS p. 794, **corrected**: `L¹ ≡ 1/2`, productivity
grows at `η/2` (`A(t) = A₀e^{ηt/2}`), and income `Y = (AL¹)^{1/2}(L²)^{1/2}` grows at `η/4`. -/
theorem proposition_19_15_cobb_douglas {η A0 : ℝ} {A : ℝ → ℝ} (hA0 : 0 < A0) (h0 : A 0 = A0)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (η * learningByDoing_L1 1 (A t) * A t) t) :
    (∀ B, learningByDoing_L1 1 B = 1 / 2) ∧
    (∀ t, 0 ≤ t → A t = A0 * Real.exp (η / 2 * t)) ∧
    ∀ t, 0 ≤ t → learningByDoing_cdOutput (A t) =
      learningByDoing_cdOutput (A 0) * Real.exp (η / 4 * t) := by
  have hL : ∀ B, learningByDoing_L1 1 B = 1 / 2 := fun B => by
    unfold learningByDoing_L1; rw [sub_self, Real.rpow_zero]; norm_num
  have hA' : ∀ t, 0 ≤ t → HasDerivAt A (η / 2 * A t) t := fun t ht => by
    have := hA t ht; rw [hL] at this; convert this using 1; ring
  have hpath : ∀ t, 0 ≤ t → A t = A0 * Real.exp (η / 2 * t) := fun t ht => by
    rw [productCycle_const_ode hA' ht, h0]
  refine ⟨hL, hpath, fun t ht => ?_⟩
  unfold learningByDoing_cdOutput
  rw [hpath t ht, hpath 0 le_rfl, mul_zero, Real.exp_zero, mul_one,
    show A0 * Real.exp (η / 2 * t) * (1 / 2) = A0 * (1 / 2) * Real.exp (η / 2 * t) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
  ring_nf

/-- Acemoglu, Proposition 19.15, MS p. 794: **"the long-run growth rate of each country is
`η/2`" (for `ε = 1`) is false for income**: income grows at `η/4` (counterexample `η = A₀ = 1`).
The rate `η/2` is that of productivity `A`. -/
theorem proposition_19_15_cobb_douglas_printed_false :
    ¬ ∀ η A0 : ℝ, 0 < η → 0 < A0 → ∀ A : ℝ → ℝ, A 0 = A0 →
      (∀ t, 0 ≤ t → HasDerivAt A (η * learningByDoing_L1 1 (A t) * A t) t) →
      ∀ t, 0 ≤ t → learningByDoing_cdOutput (A t) =
        learningByDoing_cdOutput (A 0) * Real.exp (η / 2 * t) := by
  intro h
  set A : ℝ → ℝ := fun t => Real.exp (1 / 2 * t)
  have hL : ∀ B, learningByDoing_L1 1 B = 1 / 2 := fun B => by
    unfold learningByDoing_L1; rw [sub_self, Real.rpow_zero]; norm_num
  have hA : ∀ t, 0 ≤ t → HasDerivAt A (1 * learningByDoing_L1 1 (A t) * A t) t := by
    intro t _
    rw [hL]
    have := ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).exp
    convert this using 1
    simp only [A]; ring
  have h0 : A 0 = 1 := by simp [A]
  have hp := h 1 1 one_pos one_pos A h0 hA 1 zero_le_one
  have ht := (proposition_19_15_cobb_douglas one_pos h0 hA).2.2 1 zero_le_one
  rw [ht] at hp
  have hY : 0 < learningByDoing_cdOutput (A 0) := by
    unfold learningByDoing_cdOutput; rw [h0]; positivity
  have he := mul_left_cancel₀ hY.ne' hp
  have := Real.exp_injective he
  norm_num at this

/-- The world relative price `p¹/p² = (X¹/X²)^{−1/ε}` (MS p. 794, with the misprint corrected:
`X²` is the world supply `X²_n + X²_s`). -/
noncomputable def learningByDoing_price (ε X1 X2 : ℝ) : ℝ := (X1 / X2) ^ (-(1 / ε))

/-- Acemoglu, §19.7, MS pp. 794–795: **a static free-trade equilibrium** with productivities
`A_n, A_s` and a South `λ` times as large as the North (`λ = 1` in the text; `λ > 1` in
Exercise 19.33): employment shares `L¹_n, L¹_s ∈ [0, 1]`, both world supplies positive, and every
worker in the sector paying more: a country with workers in sector 1 has `(p¹/p²)A_j ≥ 1`, one
with workers in sector 2 has `(p¹/p²)A_j ≤ 1`. -/
structure LBDTradeEqm (ε lam An As Ln Ls : ℝ) : Prop where
  ln_nonneg : 0 ≤ Ln
  ln_le : Ln ≤ 1
  ls_nonneg : 0 ≤ Ls
  ls_le : Ls ≤ 1
  x1_pos : 0 < An * Ln + lam * (As * Ls)
  x2_pos : 0 < (1 - Ln) + lam * (1 - Ls)
  north_one : 0 < Ln →
    1 ≤ learningByDoing_price ε (An * Ln + lam * (As * Ls)) ((1 - Ln) + lam * (1 - Ls)) * An
  north_two : Ln < 1 →
    learningByDoing_price ε (An * Ln + lam * (As * Ls)) ((1 - Ln) + lam * (1 - Ls)) * An ≤ 1
  south_one : 0 < Ls →
    1 ≤ learningByDoing_price ε (An * Ln + lam * (As * Ls)) ((1 - Ln) + lam * (1 - Ls)) * As
  south_two : Ls < 1 →
    learningByDoing_price ε (An * Ln + lam * (As * Ls)) ((1 - Ln) + lam * (1 - Ls)) * As ≤ 1

/-- `(X¹/X²)^{−1/ε}A ≥ 1 ↔ X¹/X² ≤ A^ε`, and `≤ 1 ↔ A^ε ≤ X¹/X²`. -/
theorem learningByDoing_price_iff {ε X1 X2 A : ℝ} (hε : 0 < ε) (hX1 : 0 < X1) (hX2 : 0 < X2)
    (hA : 0 < A) :
    (1 ≤ learningByDoing_price ε X1 X2 * A ↔ X1 / X2 ≤ A ^ ε) ∧
      (learningByDoing_price ε X1 X2 * A ≤ 1 ↔ A ^ ε ≤ X1 / X2) := by
  have hx : 0 < X1 / X2 := div_pos hX1 hX2
  have hr : 0 < (X1 / X2) ^ (1 / ε) := by positivity
  have e : learningByDoing_price ε X1 X2 * A = A / (X1 / X2) ^ (1 / ε) := by
    unfold learningByDoing_price; rw [Real.rpow_neg hx.le]; ring
  have hpow : ∀ B : ℝ, 0 ≤ B → ((X1 / X2) ^ (1 / ε) ≤ B ↔ X1 / X2 ≤ B ^ ε) := by
    intro B hB
    rw [← Real.rpow_le_rpow_iff hr.le hB hε, ← Real.rpow_mul hx.le,
      show 1 / ε * ε = 1 by field_simp, Real.rpow_one]
  have hpow' : ∀ B : ℝ, 0 ≤ B → (B ≤ (X1 / X2) ^ (1 / ε) ↔ B ^ ε ≤ X1 / X2) := by
    intro B hB
    rw [← Real.rpow_le_rpow_iff hB hr.le hε, ← Real.rpow_mul hx.le,
      show 1 / ε * ε = 1 by field_simp, Real.rpow_one]
  rw [e, le_div_iff₀ hr, div_le_iff₀ hr, one_mul]
  exact ⟨hpow A hA.le, hpow' A hA.le⟩

/-- If the South makes no good 1 (`L¹_s = 0`), `ε ≥ 1`, `λ ≥ 1` and `A_n ≥ 1`, the North is fully
specialised in sector 1. -/
theorem learningByDoing_north_specialises {ε lam An As Ln Ls : ℝ} (hε : 1 ≤ ε) (hlam : 1 ≤ lam)
    (hAn : 1 ≤ An) (hE : LBDTradeEqm ε lam An As Ln Ls) (hLs : Ls = 0) : Ln = 1 := by
  subst hLs
  have hε0 : 0 < ε := by linarith
  have hAn0 : 0 < An := by linarith
  have hx1 := hE.x1_pos
  simp only [mul_zero, add_zero] at hx1
  have hLn0 : 0 < Ln := pos_of_mul_pos_right hx1 hAn0.le
  by_contra hne
  have hlt : Ln < 1 := lt_of_le_of_ne hE.ln_le hne
  have h := hE.north_two hlt
  have hx2 := hE.x2_pos
  simp only [mul_zero, add_zero, sub_zero, mul_one] at h hx2
  rw [(learningByDoing_price_iff hε0 hx1 hx2 hAn0).2, le_div_iff₀ hx2] at h
  have hpow : An ≤ An ^ ε := Real.self_le_rpow_of_one_le hAn hε
  nlinarith

/-- Acemoglu, §19.7, MS pp. 794–795: **full specialisation**. With `ε ≥ 1`, `λ ≥ 1`,
`A_n ≥ 1`, `0 < A_s < A_n` and `λA_s^ε ≤ A_n`, `(L¹_n, L¹_s) = (1, 0)` is a free-trade
equilibrium, and the only one. -/
theorem learningByDoing_trade_static {ε lam An As : ℝ} (hε : 1 ≤ ε) (hlam : 1 ≤ lam)
    (hAn : 1 ≤ An) (hAs : 0 < As) (hAsn : As < An) (hcond : lam * As ^ ε ≤ An) :
    LBDTradeEqm ε lam An As 1 0 ∧
      ∀ Ln Ls, LBDTradeEqm ε lam An As Ln Ls → Ln = 1 ∧ Ls = 0 := by
  have hε0 : 0 < ε := by linarith
  have hAn0 : 0 < An := by linarith
  have hlam0 : 0 < lam := by linarith
  have hiff := fun A (hA : 0 < A) => learningByDoing_price_iff (X1 := An * 1 + lam * (As * 0))
    (X2 := (1 - 1) + lam * (1 - 0)) hε0 (by simpa using hAn0) (by simpa using hlam0) hA
  refine ⟨⟨zero_le_one, le_rfl, le_rfl, zero_le_one, by simpa using hAn0, by simpa using hlam0,
    fun _ => ?_, fun h => absurd h (lt_irrefl 1), fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩,
    fun Ln Ls hE => ?_⟩
  · rw [(hiff An hAn0).1]
    simp only [mul_one, mul_zero, add_zero, sub_self, zero_add, sub_zero]
    calc An / lam ≤ An := div_le_self hAn0.le hlam
      _ ≤ An ^ ε := Real.self_le_rpow_of_one_le hAn hε
  · rw [(hiff As hAs).2]
    simp only [mul_one, mul_zero, add_zero, sub_self, zero_add, sub_zero]
    rw [le_div_iff₀ hlam0]; linarith
  · have hLs : Ls = 0 := by
      by_contra hne
      have hLs0 : 0 < Ls := lt_of_le_of_ne hE.ls_nonneg (Ne.symm hne)
      have h1 := hE.south_one hLs0
      set p := learningByDoing_price ε (An * Ln + lam * (As * Ls)) ((1 - Ln) + lam * (1 - Ls))
      have hp : 0 < p := by
        simp only [p, learningByDoing_price]
        exact Real.rpow_pos_of_pos (div_pos hE.x1_pos hE.x2_pos) _
      have hLn : Ln = 1 := by
        by_contra hne'
        have := hE.north_two (lt_of_le_of_ne hE.ln_le hne')
        nlinarith
      have hx1 := hE.x1_pos
      have hx2 := hE.x2_pos
      rw [(learningByDoing_price_iff hε0 hx1 hx2 hAs).1, div_le_iff₀ hx2] at h1
      rw [hLn] at h1
      have hpow : 0 < As ^ ε := by positivity
      have e1 : As ^ ε * (1 - 1 + lam * (1 - Ls)) = lam * As ^ ε - lam * As ^ ε * Ls := by ring
      rw [e1] at h1
      nlinarith [mul_pos (mul_pos hlam0 hAs) hLs0, mul_pos (mul_pos hlam0 hpow) hLs0]
    exact ⟨learningByDoing_north_specialises hε hlam hAn hE hLs, hLs⟩

/-- If instead `λA_s^ε > A_n` (with `ε ≥ 1`, `λ ≥ 1`, `A_n ≥ 1`), every free-trade equilibrium
has Southern workers in sector 1 (`L¹_s > 0`). -/
theorem learningByDoing_south_learns {ε lam An As Ln Ls : ℝ} (hε : 1 ≤ ε) (hlam : 1 ≤ lam)
    (hAn : 1 ≤ An) (hAs : 0 < As) (hcond : An < lam * As ^ ε)
    (hE : LBDTradeEqm ε lam An As Ln Ls) : 0 < Ls := by
  have hε0 : 0 < ε := by linarith
  have hlam0 : 0 < lam := by linarith
  by_contra hne
  have hLs : Ls = 0 := le_antisymm (not_lt.1 hne) hE.ls_nonneg
  have hLn := learningByDoing_north_specialises hε hlam hAn hE hLs
  have h := hE.south_two (by rw [hLs]; exact zero_lt_one)
  have hx1 := hE.x1_pos
  have hx2 := hE.x2_pos
  rw [(learningByDoing_price_iff hε0 hx1 hx2 hAs).2, le_div_iff₀ hx2] at h
  rw [hLn, hLs] at h
  simp only [mul_one, mul_zero, add_zero, sub_self, zero_add, sub_zero] at h
  linarith

/-- A function with nonnegative derivative on `[0, ∞)` is monotone there. -/
theorem learningByDoing_mono_of_deriv {f g : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → HasDerivAt f (g t) t)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) : MonotoneOn f (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ici] at hx
    exact (hf x (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    rw [(hf x (le_of_lt hx)).deriv]
    exact hg x (le_of_lt hx)

/-- If `f(0) < 1` and `ḟ = 0` whenever `f < 1`, then `f < 1` on all of `[0, ∞)`
(first-exit argument). -/
theorem learningByDoing_stays_below {f : ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (g t) t) (h0 : f 0 < 1)
    (hg : ∀ t, 0 ≤ t → f t < 1 → g t = 0) : ∀ t, 0 ≤ t → f t < 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hft1⟩ := hcon
  have hcont : ContinuousOn f (Set.Icc 0 t1) :=
    fun x hx => (hf x hx.1).continuousAt.continuousWithinAt
  set S := Set.Icc 0 t1 ∩ f ⁻¹' Set.Ici 1 with hS
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t1, ⟨ht1, le_rfl⟩, hft1⟩
  have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  set T := sInf S with hT
  have hTS : T ∈ S := hSc.csInf_mem hSne hSb
  have hT0 : 0 ≤ T := hTS.1.1
  have hconst := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := T)
    (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt) (fun x hx => ?_) T ⟨hT0, le_rfl⟩
  · have := hTS.2
    simp only [Set.mem_preimage, Set.mem_Ici] at this
    linarith
  · have hxT := hx.2
    have hfx : f x < 1 := by
      by_contra hc
      push Not at hc
      have : T ≤ x := csInf_le hSb ⟨⟨hx.1, by linarith [hTS.1.2]⟩, hc⟩
      linarith
    have := (hf x hx.1).hasDerivWithinAt (s := Set.Ici x)
    rwa [hg x hx.1 hfx] at this

/-- Acemoglu, Proposition 19.16 and Exercise 19.32 (1), MS p. 795: **free trade from `t = 0`**.
In every equilibrium path (positive productivities, (19.56) in both regions, static free-trade
equilibrium at each date, `A_n(0) = 1`, `A_s(0) = 1−δ`, `ε ≥ 1`), `L¹_n ≡ 1`, `L¹_s ≡ 0`,
`A_n(t) = e^{ηt}` and `A_s ≡ 1−δ`. -/
theorem proposition_19_16 {ε η δ : ℝ} {An As Ln Ls : ℝ → ℝ} (hε : 1 ≤ ε) (hη : 0 < η)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hpos : ∀ t, 0 ≤ t → 0 < An t ∧ 0 < As t) (hAn0 : An 0 = 1)
    (hAs0 : As 0 = 1 - δ) (hdn : ∀ t, 0 ≤ t → HasDerivAt An (η * Ln t * An t) t)
    (hds : ∀ t, 0 ≤ t → HasDerivAt As (η * Ls t * As t) t)
    (hE : ∀ t, 0 ≤ t → LBDTradeEqm ε 1 (An t) (As t) (Ln t) (Ls t)) :
    ∀ t, 0 ≤ t → Ln t = 1 ∧ Ls t = 0 ∧ An t = Real.exp (η * t) ∧ As t = 1 - δ := by
  have hε0 : 0 < ε := by linarith
  have hmono := learningByDoing_mono_of_deriv hdn
    (fun t ht => mul_nonneg (mul_nonneg hη.le (hE t ht).ln_nonneg) (hpos t ht).1.le)
  have hAn1 : ∀ t, 0 ≤ t → 1 ≤ An t := fun t ht => by
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    rwa [hAn0] at this
  have hstatic : ∀ t, 0 ≤ t → As t < 1 → Ln t = 1 ∧ Ls t = 0 := by
    intro t ht hlt
    have hpow : As t ^ ε < 1 := Real.rpow_lt_one (hpos t ht).2.le hlt hε0
    exact (learningByDoing_trade_static hε le_rfl (hAn1 t ht) (hpos t ht).2
      (by linarith [hAn1 t ht]) (by linarith [hAn1 t ht])).2 _ _ (hE t ht)
  have hbelow := learningByDoing_stays_below hds (by rw [hAs0]; linarith)
    (fun t ht hlt => by rw [(hstatic t ht hlt).2]; ring)
  have hLL : ∀ t, 0 ≤ t → Ln t = 1 ∧ Ls t = 0 := fun t ht => hstatic t ht (hbelow t ht)
  intro t ht
  refine ⟨(hLL t ht).1, (hLL t ht).2, ?_, ?_⟩
  · have hdn' : ∀ s, 0 ≤ s → HasDerivAt An (η * An s) s := fun s hs => by
      have := hdn s hs; rw [(hLL s hs).1, mul_one] at this; exact this
    rw [productCycle_const_ode hdn' ht, hAn0, one_mul]
  · have hc := constant_of_has_deriv_right_zero (f := As) (a := 0) (b := t)
      (fun x hx => (hds x hx.1).continuousAt.continuousWithinAt) (fun x hx => by
        have := (hds x hx.1).hasDerivWithinAt (s := Set.Ici x)
        rwa [(hLL x hx.1).2, mul_zero, zero_mul] at this) t ⟨ht, le_rfl⟩
    rw [hc, hAs0]

/-- Acemoglu, Proposition 19.16, MS p. 795: the path `A_n = e^{ηt}`, `A_s ≡ 1−δ`,
`L¹ = (1, 0)` is an equilibrium path. -/
theorem proposition_19_16_exists {ε η δ : ℝ} (hε : 1 ≤ ε) (hη : 0 ≤ η) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∀ t, 0 ≤ t → LBDTradeEqm ε 1 (Real.exp (η * t)) (1 - δ) 1 0 ∧
      HasDerivAt (fun s => Real.exp (η * s)) (η * 1 * Real.exp (η * t)) t ∧
      HasDerivAt (fun _ => 1 - δ) (η * 0 * (1 - δ)) t := by
  intro t ht
  have hε0 : 0 < ε := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hAn : 1 ≤ Real.exp (η * t) := Real.one_le_exp (mul_nonneg hη ht)
    have hpow : (1 - δ) ^ ε < 1 := Real.rpow_lt_one (by linarith) (by linarith) hε0
    exact (learningByDoing_trade_static hε le_rfl hAn (by linarith) (by linarith)
      (by linarith)).1
  · have := ((hasDerivAt_id' t).const_mul η).exp
    convert this using 1; ring
  · simpa using hasDerivAt_const t (1 - δ)

/-- Acemoglu, MS p. 794, **misprint**: the denominator of the world price display is printed
`X²_s + X²_s`; it must be `X²_n + X²_s = 2 − L¹_n − L¹_s` as in the display's second line. The
printed form `2(1 − L¹_s)` differs, e.g. at `(L¹_n, L¹_s) = (1, 0)`. -/
theorem learningByDoing_world_price_printed_false :
    ¬ ∀ Ln Ls : ℝ, (1 - Ls) + (1 - Ls) = (1 - Ln) + (1 - Ls) := by
  intro h
  have := h 1 0
  norm_num at this

/-- Acemoglu, Proposition 19.16, MS p. 795: at full specialisation, relative income
`Y_n/Y_s = (p¹A_nL¹_n + p²L²_n)/(p¹A_sL¹_s + p²L²_s)` is `A_n^{(ε−1)/ε}`. -/
theorem proposition_19_16_income {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    (learningByDoing_price ε (A * 1 + 1 * (A * 0)) ((1 - 1) + 1 * (1 - 0)) * A * 1 + (1 - 1)) /
      (1 - 0) = A ^ ((ε - 1) / ε) := by
  unfold learningByDoing_price
  simp only [mul_one, mul_zero, add_zero, sub_self, zero_add, sub_zero, div_one]
  rw [← Real.rpow_add_one hA.ne']
  congr 1
  field_simp
  ring

/-- Acemoglu, Proposition 19.16, MS p. 795: for `ε > 1`, `Y_n/Y_s = e^{ηt(ε−1)/ε} → ∞`. -/
theorem proposition_19_16_divergence {ε η : ℝ} (hε : 1 < ε) (hη : 0 < η) :
    Tendsto (fun t => Real.exp (η * t) ^ ((ε - 1) / ε)) atTop atTop := by
  have hq : 0 < (ε - 1) / ε := div_pos (by linarith) (by linarith)
  exact (tendsto_rpow_atTop hq).comp
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hη))

/-- Acemoglu, Proposition 19.16, MS p. 795: for `ε = 1`, `Y_n/Y_s = A_n^0 = 1` for all `t`. -/
theorem proposition_19_16_cobb_douglas (A : ℝ) : A ^ ((1 - 1) / (1 : ℝ)) = 1 := by
  simp

/-- World output per North–South pair at full specialisation (`X¹ = e^{ηt}`, `X² = 1`):
`[½e^{(ε−1)ηt/ε} + ½]^{ε/(ε−1)}`. -/
theorem proposition_19_16_world_output (ε η t : ℝ) :
    productCycle_ces ε (1 / 2) (1 / 2) (Real.exp (η * t)) 1 =
      (1 / 2 * Real.exp ((ε - 1) / ε * η * t) + 1 / 2) ^ (ε / (ε - 1)) := by
  unfold productCycle_ces
  rw [← Real.exp_mul, Real.one_rpow]
  ring_nf

/-- Acemoglu, Proposition 19.16, MS p. 795 (`ε > 1`): world output grows at
`η e^{kt}/(e^{kt}+1)`, `k = (ε−1)η/ε`, which converges to `η`. -/
theorem proposition_19_16_world_growth {ε η : ℝ} (hε : 1 < ε) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (fun s => productCycle_ces ε (1 / 2) (1 / 2) (Real.exp (η * s)) 1)
      (η * (Real.exp ((ε - 1) / ε * η * t) / (Real.exp ((ε - 1) / ε * η * t) + 1)) *
        productCycle_ces ε (1 / 2) (1 / 2) (Real.exp (η * t)) 1) t ∧
    Tendsto (fun t => η * (Real.exp ((ε - 1) / ε * η * t) /
      (Real.exp ((ε - 1) / ε * η * t) + 1))) atTop (𝓝 η) := by
  have hε1 : ε - 1 ≠ 0 := by linarith
  have hε0 : ε ≠ 0 := by linarith
  set k := (ε - 1) / ε * η with hk
  have e : (fun s => productCycle_ces ε (1 / 2) (1 / 2) (Real.exp (η * s)) 1) =
      fun s => (1 / 2 * Real.exp (k * s) + 1 / 2) ^ (ε / (ε - 1)) :=
    funext fun s => by rw [proposition_19_16_world_output, hk]
  constructor
  · rw [e]
    have hS : 0 < 1 / 2 * Real.exp (k * t) + 1 / 2 := by positivity
    have h1 := ((((hasDerivAt_id' t).const_mul k).exp.const_mul (1 / 2 : ℝ)).add_const
      (1 / 2 : ℝ)).rpow_const (p := ε / (ε - 1)) (Or.inl hS.ne')
    convert h1 using 1
    have e2 : (1 / 2 * Real.exp (k * t) + 1 / 2) ^ (ε / (ε - 1) - 1) =
        (1 / 2 * Real.exp (k * t) + 1 / 2) ^ (ε / (ε - 1)) / (1 / 2 * Real.exp (k * t) + 1 / 2) :=
      Real.rpow_sub_one hS.ne' _
    rw [e2, proposition_19_16_world_output, ← hk]
    have := Real.exp_pos (k * t)
    field_simp
    rw [hk]
    field_simp
  · have hk0 : 0 < k := by rw [hk]; exact mul_pos (div_pos (by linarith) (by linarith)) hη
    have hex : Tendsto (fun t => Real.exp (k * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk0)
    have h1 : Tendsto (fun t => 1 / (Real.exp (k * t) + 1)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ 1 hex).inv_tendsto_atTop.congr (fun _ => (one_div _).symm)
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul η
    rw [sub_zero, mul_one] at h2
    refine h2.congr fun t => ?_
    have := Real.exp_pos (k * t)
    field_simp
    ring

/-- World output per pair for `ε = 1` (Cobb–Douglas, `γ = 1/2`) at full specialisation. -/
noncomputable def learningByDoing_worldCD (η t : ℝ) : ℝ :=
  Real.exp (η * t) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ)

/-- Acemoglu, Proposition 19.16 (`ε = 1`), MS p. 795, corrected: world output is `e^{ηt/2}`
and grows at `η/2`. -/
theorem proposition_19_16_world_cd (η t : ℝ) :
    learningByDoing_worldCD η t = Real.exp (η / 2 * t) ∧
      HasDerivAt (learningByDoing_worldCD η) (η / 2 * learningByDoing_worldCD η t) t := by
  have e : learningByDoing_worldCD η = fun s => Real.exp (η / 2 * s) := by
    funext s
    unfold learningByDoing_worldCD
    rw [Real.one_rpow, mul_one, ← Real.exp_mul]
    ring_nf
  rw [e]
  refine ⟨rfl, ?_⟩
  have := ((hasDerivAt_id' t).const_mul (η / 2)).exp
  convert this using 1
  ring

/-- Acemoglu, Proposition 19.16, MS p. 795: **"the world economy converges to growth rate `η`"
is false for `ε = 1`**: the growth rate is `η/2` at every date (counterexample `η = 1`). -/
theorem proposition_19_16_world_growth_printed_false :
    ¬ ∀ η : ℝ, 0 < η → Tendsto (fun t => deriv (learningByDoing_worldCD η) t /
      learningByDoing_worldCD η t) atTop (𝓝 η) := by
  intro h
  have h1 := h 1 one_pos
  have e : (fun t => deriv (learningByDoing_worldCD 1) t / learningByDoing_worldCD 1 t) =
      fun _ => 1 / 2 := by
    funext t
    obtain ⟨h0, hd⟩ := proposition_19_16_world_cd 1 t
    rw [hd.deriv, h0]
    have := Real.exp_pos (1 / 2 * t)
    field_simp
  rw [e] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this

/-- Acemoglu, Exercise 19.32 (3), MS p. 806: **`ε < 1`**. With `A_n ≥ 1` and `A_s ≤ A_n`, the
allocation `L¹_n = 2A_n^{ε−1}/(1+A_n^{ε−1})`, `L¹_s = 0` is a free-trade equilibrium in which the
North is indifferent between sectors (`(p¹/p²)A_n = 1`); full specialisation of the North is not
an equilibrium once `A_n > 1`. -/
theorem exercise_19_32_3 {ε An As : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hAn : 1 ≤ An)
    (hAs : 0 < As) (hAsn : As ≤ An) :
    LBDTradeEqm ε 1 An As (2 * An ^ (ε - 1) / (1 + An ^ (ε - 1))) 0 ∧
    learningByDoing_price ε (An * (2 * An ^ (ε - 1) / (1 + An ^ (ε - 1))) + 1 * (As * 0))
        ((1 - 2 * An ^ (ε - 1) / (1 + An ^ (ε - 1))) + 1 * (1 - 0)) * An = 1 ∧
    (1 < An → ¬ LBDTradeEqm ε 1 An As 1 0) := by
  have hAn0 : 0 < An := by linarith
  set u := An ^ (ε - 1) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hAn (by linarith)
  set L := 2 * u / (1 + u) with hL
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 := by rw [hL, div_le_one (by positivity)]; linarith
  have hX1 : 0 < An * L + 1 * (As * 0) := by simp only [mul_zero, add_zero]; positivity
  have hX2 : 0 < (1 - L) + 1 * (1 - 0) := by linarith
  have hratio : (An * L + 1 * (As * 0)) / ((1 - L) + 1 * (1 - 0)) = An ^ ε := by
    have hAe : An ^ ε = An * u := by
      rw [hu, ← Real.rpow_one_add' hAn0.le (by linarith)]; ring_nf
    rw [hAe, hL, div_eq_iff hX2.ne', hL]
    field_simp
    ring
  have hN := learningByDoing_price_iff hε0 hX1 hX2 hAn0
  have hS := learningByDoing_price_iff hε0 hX1 hX2 hAs
  have hpN : learningByDoing_price ε (An * L + 1 * (As * 0)) ((1 - L) + 1 * (1 - 0)) * An = 1 :=
    le_antisymm (hN.2.2 hratio.ge) (hN.1.2 hratio.le)
  refine ⟨⟨hL0.le, hL1, le_rfl, zero_le_one, hX1, hX2, fun _ => hpN.ge, fun _ => hpN.le,
    fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩, hpN, fun h1 hE => ?_⟩
  · rw [hS.2, hratio]
    exact Real.rpow_le_rpow hAs.le hAsn hε0.le
  · have h := hE.north_one one_pos
    have hX1' : 0 < An * 1 + 1 * (As * 0) := by simp only [mul_zero, add_zero, mul_one]; linarith
    have hX2' : 0 < (1 - 1) + 1 * (1 - (0 : ℝ)) := by norm_num
    rw [(learningByDoing_price_iff hε0 hX1' hX2' hAn0).1] at h
    simp only [mul_one, mul_zero, add_zero, sub_self, zero_add, sub_zero, div_one] at h
    have : An ^ ε < An ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h1 hε1
    rw [Real.rpow_one] at this
    linarith

/-- Acemoglu, Exercise 19.32 (3), MS p. 806: when `(p¹/p²)A_n = 1` and the South makes only
good 2, incomes per worker are equal (`1` in units of good 2): trade does not open an income gap
for `ε < 1`. -/
theorem exercise_19_32_3_incomes {p An As L : ℝ} (hp : p * An = 1) :
    p * An * L + (1 - L) = 1 ∧ p * As * 0 + (1 - 0) = 1 := by
  rw [hp]; constructor <;> ring

/-- Acemoglu, Exercise 19.32 (4), MS p. 806, and the claim on MS p. 795 that infant-industry
protection changes nothing: closed until `T`, then open. Along the closed paths from `1` and
`1−δ` (`ε > 1`), `A_s(T) < A_n(T)` and `A_n(T) ≥ 1`; if `A_s(T)^ε ≤ A_n(T)` the post-opening
allocation is Proposition 19.16's `(1, 0)`; **but for some `T > 0`, `A_s(T)^ε > A_n(T)` and
every free-trade equilibrium at `T` has `L¹_s > 0`**, so the outcome is not that of
Proposition 19.16 at the opening date. -/
theorem exercise_19_32_4 {ε η δ : ℝ} (hε : 1 < ε) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ T, 0 ≤ T → 1 ≤ learningByDoing_closedPath ε η 1 T ∧
      learningByDoing_closedPath ε η (1 - δ) T < learningByDoing_closedPath ε η 1 T) ∧
    (∀ T, 0 ≤ T → learningByDoing_closedPath ε η (1 - δ) T ^ ε ≤
        learningByDoing_closedPath ε η 1 T →
      ∀ Ln Ls, LBDTradeEqm ε 1 (learningByDoing_closedPath ε η 1 T)
        (learningByDoing_closedPath ε η (1 - δ) T) Ln Ls → Ln = 1 ∧ Ls = 0) ∧
    ∃ T, 0 < T ∧ learningByDoing_closedPath ε η 1 T <
        learningByDoing_closedPath ε η (1 - δ) T ^ ε ∧
      ∀ Ln Ls, LBDTradeEqm ε 1 (learningByDoing_closedPath ε η 1 T)
        (learningByDoing_closedPath ε η (1 - δ) T) Ln Ls → 0 < Ls := by
  have hε1 : 0 < ε - 1 := by linarith
  set c := (ε - 1) * Real.log (1 - δ) with hc
  have hc0 : c < 0 := mul_neg_of_pos_of_neg hε1 (Real.log_neg (by linarith) (by linarith))
  set vn : ℝ → ℝ := fun T => learningByDoing_Giso.symm
    (learningByDoing_G ((ε - 1) * Real.log 1) + (ε - 1) * η * T) with hvn
  set vs : ℝ → ℝ := fun T => learningByDoing_Giso.symm
    (learningByDoing_G c + (ε - 1) * η * T) with hvs
  have hGvn : ∀ T, learningByDoing_G (vn T) = learningByDoing_G 0 + (ε - 1) * η * T := by
    intro T
    simp only [hvn, Real.log_one, mul_zero]
    rw [← learningByDoing_Giso_apply, OrderIso.apply_symm_apply]
  have hGvs : ∀ T, learningByDoing_G (vs T) = learningByDoing_G c + (ε - 1) * η * T := by
    intro T
    simp only [hvs]
    rw [← learningByDoing_Giso_apply, OrderIso.apply_symm_apply]
  have hPn : ∀ T, learningByDoing_closedPath ε η 1 T = Real.exp (vn T / (ε - 1)) := fun T => rfl
  have hPs : ∀ T, learningByDoing_closedPath ε η (1 - δ) T = Real.exp (vs T / (ε - 1)) :=
    fun T => rfl
  have hvn0 : ∀ T, 0 ≤ T → 0 ≤ vn T := by
    intro T hT
    have : learningByDoing_G 0 ≤ learningByDoing_G (vn T) := by
      rw [hGvn]; nlinarith [mul_pos hε1 hη]
    exact learningByDoing_G_strictMono.le_iff_le.1 this
  have hvsn : ∀ T, vs T < vn T := by
    intro T
    apply learningByDoing_G_strictMono.lt_iff_lt.1
    rw [hGvn, hGvs]
    linarith [learningByDoing_G_strictMono hc0]
  have hAn1 : ∀ T, 0 ≤ T → 1 ≤ learningByDoing_closedPath ε η 1 T := fun T hT => by
    rw [hPn]; exact Real.one_le_exp (div_nonneg (hvn0 T hT) hε1.le)
  have hlt : ∀ T, learningByDoing_closedPath ε η (1 - δ) T < learningByDoing_closedPath ε η 1 T :=
    fun T => by
      rw [hPn, hPs]
      exact Real.exp_lt_exp.2 (div_lt_div_of_pos_right (hvsn T) hε1)
  refine ⟨fun T hT => ⟨hAn1 T hT, hlt T⟩, fun T hT hcond Ln Ls hE =>
    (learningByDoing_trade_static hε.le le_rfl (hAn1 T hT) (by rw [hPs]; positivity) (hlt T)
      (by rw [one_mul]; exact hcond)).2 Ln Ls hE, ?_⟩
  set D := learningByDoing_G 0 - learningByDoing_G c with hD
  set T := |D + 1 - (ε - 1) * learningByDoing_G c| / ((ε - 1) ^ 2 * η) + 1 with hT
  have hT0 : 0 < T := by positivity
  have hkey : vn T < ε * vs T := by
    have h1 : vn T - vs T < D + 1 := by
      have e : vn T - vs T = D + Real.exp (-vn T) - Real.exp (-vs T) := by
        have h1 := hGvn T
        have h2 := hGvs T
        unfold learningByDoing_G at h1 h2
        rw [hD]
        unfold learningByDoing_G
        linarith
      have : Real.exp (-vn T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hvn0 T hT0.le])
      linarith [Real.exp_pos (-vs T)]
    have h2 : learningByDoing_G c + (ε - 1) * η * T ≤ vs T := by
      rw [← hGvs]; exact learningByDoing_G_le _
    have h3 : D + 1 ≤ (ε - 1) * (learningByDoing_G c + (ε - 1) * η * T) := by
      have habs := le_abs_self (D + 1 - (ε - 1) * learningByDoing_G c)
      have hpos : 0 < (ε - 1) ^ 2 * η := by positivity
      have : (ε - 1) ^ 2 * η * T =
          |D + 1 - (ε - 1) * learningByDoing_G c| + (ε - 1) ^ 2 * η := by
        rw [hT]; field_simp
      nlinarith
    nlinarith
  have hcond : learningByDoing_closedPath ε η 1 T <
      1 * learningByDoing_closedPath ε η (1 - δ) T ^ ε := by
    rw [one_mul, hPn, hPs, ← Real.exp_mul]
    apply Real.exp_lt_exp.2
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hε1]
    linarith
  refine ⟨T, hT0, by simpa using hcond, fun Ln Ls hE => ?_⟩
  exact learningByDoing_south_learns hε.le le_rfl (hAn1 T hT0.le) (by rw [hPs]; positivity)
    hcond hE

/-- Acemoglu, Exercise 19.33 (1), MS p. 806, **corrected**: with a South `λ ≥ 1` times as large
and `t = 0` productivities `1`, `1−δ`: if `λ(1−δ)^ε > 1`, every free-trade equilibrium has some
Southern workers in sector 1 (so there is learning in the South); if `λ(1−δ)^ε ≤ 1`, full
specialisation `(1, 0)` is the unique equilibrium. -/
theorem exercise_19_33_1 {ε lam δ : ℝ} (hε : 1 ≤ ε) (hlam : 1 ≤ lam) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    (1 < lam * (1 - δ) ^ ε → ∀ Ln Ls, LBDTradeEqm ε lam 1 (1 - δ) Ln Ls → 0 < Ls) ∧
    (lam * (1 - δ) ^ ε ≤ 1 → LBDTradeEqm ε lam 1 (1 - δ) 1 0 ∧
      ∀ Ln Ls, LBDTradeEqm ε lam 1 (1 - δ) Ln Ls → Ln = 1 ∧ Ls = 0) := by
  constructor
  · intro h Ln Ls hE
    exact learningByDoing_south_learns hε hlam le_rfl (by linarith) h hE
  · intro h
    exact learningByDoing_trade_static hε hlam le_rfl (by linarith) (by linarith) h

/-- Acemoglu, Exercise 19.33 (1), MS p. 806: **"if the South is bigger, not all Southern workers
work in sector 2" is false without a size condition**: at `ε = 2`, `λ = 2`, `δ = 1/2`,
`λ(1−δ)^ε = 1/2 ≤ 1`, and full specialisation is an equilibrium. -/
theorem exercise_19_33_1_printed_false :
    ¬ ∀ ε lam δ : ℝ, 1 < ε → 1 < lam → 0 < δ → δ < 1 →
      ∀ Ln Ls, LBDTradeEqm ε lam 1 (1 - δ) Ln Ls → 0 < Ls := by
  intro h
  have hc : (2 : ℝ) * (1 - 1 / 2) ^ (2 : ℝ) ≤ 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hE := ((exercise_19_33_1 (ε := 2) (lam := 2) (δ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 hc).1
  have := h 2 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0 hE
  exact lt_irrefl 0 this

/-- Acemoglu, Exercise 19.33, MS p. 806: with the North fully in sector 1 and the South interior,
Southern indifference holds iff `L¹_s = (λA_s^ε − A_n)/(λ(A_s^ε + A_s))`. -/
theorem exercise_19_33_share {ε lam An As Ls : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hAn : 0 < An) (hAs : 0 < As) (hLs0 : 0 ≤ Ls) (hLs1 : Ls < 1) :
    learningByDoing_price ε (An * 1 + lam * (As * Ls)) ((1 - 1) + lam * (1 - Ls)) * As = 1 ↔
      Ls = (lam * As ^ ε - An) / (lam * (As ^ ε + As)) := by
  have hX1 : 0 < An * 1 + lam * (As * Ls) := by positivity
  have hX2 : 0 < (1 - 1) + lam * (1 - Ls) := by
    have : 0 < 1 - Ls := by linarith
    simp only [sub_self, zero_add]; positivity
  have hiff := learningByDoing_price_iff hε hX1 hX2 hAs
  have hp : 0 < As ^ ε := by positivity
  have key : learningByDoing_price ε (An * 1 + lam * (As * Ls)) ((1 - 1) + lam * (1 - Ls)) * As
      = 1 ↔ (An * 1 + lam * (As * Ls)) / ((1 - 1) + lam * (1 - Ls)) = As ^ ε :=
    ⟨fun h => le_antisymm (hiff.1.1 h.ge) (hiff.2.1 h.le),
      fun h => le_antisymm (hiff.2.2 h.ge) (hiff.1.2 h.le)⟩
  rw [key, div_eq_iff hX2.ne', eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

end LearningByDoing

end Acemoglu.TradeAndGrowth
