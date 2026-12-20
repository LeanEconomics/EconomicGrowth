/-
SPDX-License-Identifier: Unlicense
Developed with Claude (Anthropic).
-/
import AcemogluDirectedTechnicalChange.SpilloverDTC

/-! # Transitional dynamics with knowledge spillovers (Acemoglu, Proposition 15.7)

Acemoglu, *Introduction to Modern Economic Growth*, §15.4, Proposition 15.7 (MS p. 588) and
Exercise 15.12(1). With `N = N_H/N_L`, the technology-market-clearing ratio
`η N^δ π_H/π_L = (N*/N)^{(1−δσ)/σ}` (`spilloverDTC_clearing_eq`) says which research line is more
profitable. When all scientists work in one line the other stock is constant and the active stock
obeys `Ṅ_H = η_H N_L^{(1−δ)/2} N_H^{(1+δ)/2} S` (or the `L` analogue), an ODE `ẋ = a x^q` with
`a > 0`.

* The scalar ODE `ẋ = a x^q` with `x > 0`: `x` is strictly increasing
  (`spilloverDTC_ode_strictMono`), reaches every level `X > x(0)` in finite time and stays below
  it before (`spilloverDTC_ode_reach`), and tends to infinity (`spilloverDTC_ode_tendsto`).
* Direction of research: with `δσ < 1`, `H`-research is strictly more profitable iff `N < N*`
  (`spilloverDTC_direction_stable`); with `δσ > 1` the comparison is reversed
  (`spilloverDTC_direction_unstable`); free entry in both lines forces `N = N*`
  (`exercise_15_12_1`).
* **Proposition 15.7** (`σ < 1/δ`): from `N(0) < N*` the bang-bang path with only `H`-research
  reaches `N*` in finite time, with `H`-research the profitable one throughout
  (`proposition_15_7_stable_below`); from `N(0) > N*` the path with only `L`-research reaches `N*`
  in finite time (`proposition_15_7_stable_above`). The book's second case has the inequality
  reversed (`proposition_15_7_printed_false`).
* **Proposition 15.7** (`σ > 1/δ`): from `N(0) > N*`, `H`-research stays the profitable line and
  `N → ∞` (`proposition_15_7_unstable_above`); from `N(0) < N*`, `L`-research stays profitable and
  `N → 0` (`proposition_15_7_unstable_below`).

What is formalised is the bang-bang path consistent at every date with the comparison of the
two free-entry conditions at constant BGP interest rates (values proportional to flow profits);
the uniqueness of the full equilibrium path with time-varying values is not formalised.
-/

namespace Acemoglu.DirectedTechnicalChange

open Real Filter Topology Set

section SpilloverODE

/-- The solution of `ẋ = a x^q` (`a > 0`, `x > 0`) is strictly increasing on `[0, ∞)`. -/
theorem spilloverDTC_ode_strictMono {f : ℝ → ℝ} {a q : ℝ} (ha : 0 < a)
    (hpos : ∀ t, 0 ≤ t → 0 < f t) (hf : ∀ t, 0 ≤ t → HasDerivAt f (a * f t ^ q) t) :
    StrictMonoOn f (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
  rw [interior_Ici] at ht
  rw [(hf t (le_of_lt ht)).deriv]
  have := hpos t (le_of_lt ht)
  positivity

/-- `x^q ≥ min(x₀^q, M^q)` for `x ∈ [x₀, M]`, `x₀ > 0`. -/
theorem spilloverDTC_rpow_ge_min {x x0 M q : ℝ} (hx0 : 0 < x0) (h1 : x0 ≤ x) (h2 : x ≤ M) :
    min (x0 ^ q) (M ^ q) ≤ x ^ q := by
  rcases le_total 0 q with hq | hq
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow hx0.le h1 hq)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hx0.trans_le h1) h2 hq)

/-- The solution of `ẋ = a x^q` reaches every level `X > x(0)` in finite time `T > 0`, staying
below `X` on `[0, T)`. -/
theorem spilloverDTC_ode_reach {f : ℝ → ℝ} {a q X : ℝ} (ha : 0 < a)
    (hpos : ∀ t, 0 ≤ t → 0 < f t) (hf : ∀ t, 0 ≤ t → HasDerivAt f (a * f t ^ q) t)
    (hX : f 0 < X) : ∃ T, 0 < T ∧ f T = X ∧ ∀ t ∈ Ico 0 T, f t < X := by
  have hmono := spilloverDTC_ode_strictMono ha hpos hf
  have hf0 : 0 < f 0 := hpos 0 le_rfl
  have hcont : ContinuousOn f (Ici 0) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  set c := a * min (f 0 ^ q) (X ^ q) with hc
  have hcpos : 0 < c := by
    have : 0 < min (f 0 ^ q) (X ^ q) := lt_min (by positivity) (by positivity [hf0.trans hX])
    positivity
  set T0 := (X - f 0) / c with hT0
  have hT0pos : 0 < T0 := div_pos (by linarith) hcpos
  -- some time in `[0, T0]` has `X ≤ f t`
  have hex : ∃ t ∈ Icc 0 T0, X ≤ f t := by
    by_contra hne
    push Not at hne
    have hlow : c * (T0 - 0) ≤ f T0 - f 0 := by
      refine (convex_Icc 0 T0).mul_sub_le_image_sub_of_le_deriv (hcont.mono Icc_subset_Ici_self)
        (fun t ht => ?_) (fun t ht => ?_) 0 (left_mem_Icc.2 hT0pos.le) T0
        (right_mem_Icc.2 hT0pos.le) hT0pos.le
      · rw [interior_Icc] at ht
        exact (hf t ht.1.le).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        rw [(hf t ht.1.le).deriv]
        have h1 : f 0 ≤ f t := hmono.monotoneOn (Set.mem_Ici.2 le_rfl) (le_of_lt ht.1) ht.1.le
        have h2 : f t ≤ X := (hne t ⟨ht.1.le, ht.2.le⟩).le
        exact mul_le_mul_of_nonneg_left (spilloverDTC_rpow_ge_min hf0 h1 h2) ha.le
    have : c * T0 = X - f 0 := by rw [hT0]; field_simp
    have := hne T0 (right_mem_Icc.2 hT0pos.le)
    linarith
  set A := Icc 0 T0 ∩ f ⁻¹' Ici X with hA
  have hAclosed : IsClosed A :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAne : A.Nonempty := by
    obtain ⟨t, ht, hft⟩ := hex
    exact ⟨t, ht, hft⟩
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf A with hTdef
  have hTA : T ∈ A := hAclosed.csInf_mem hAne hAbdd
  have hbelow : ∀ t ∈ Ico 0 T, f t < X := by
    intro t ht
    by_contra hge
    push Not at hge
    have htA : t ∈ A := ⟨⟨ht.1, ht.2.le.trans hTA.1.2⟩, hge⟩
    have := csInf_le hAbdd htA
    linarith [ht.2]
  have hTpos : 0 < T := by
    rcases eq_or_lt_of_le hTA.1.1 with h | h
    · have : f T = f 0 := by rw [← h]
      have := hTA.2
      simp only [Set.mem_preimage, Set.mem_Ici] at this
      linarith
    · exact h
  refine ⟨T, hTpos, ?_, hbelow⟩
  have hge : X ≤ f T := hTA.2
  rcases eq_or_lt_of_le hge with h | h
  · exact h.symm
  · exfalso
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hTpos.le (hcont.mono Icc_subset_Ici_self)
      ⟨hX.le, h.le⟩
    rcases eq_or_lt_of_le hs.2 with hsT | hsT
    · rw [hsT] at hfs; linarith
    · have := hbelow s ⟨hs.1, hsT⟩; linarith

/-- The solution of `ẋ = a x^q` (`a > 0`, `x > 0` on `[0, ∞)`) tends to infinity. -/
theorem spilloverDTC_ode_tendsto {f : ℝ → ℝ} {a q : ℝ} (ha : 0 < a)
    (hpos : ∀ t, 0 ≤ t → 0 < f t) (hf : ∀ t, 0 ≤ t → HasDerivAt f (a * f t ^ q) t) :
    Tendsto f atTop atTop := by
  have hmono := spilloverDTC_ode_strictMono ha hpos hf
  refine tendsto_atTop_atTop.2 fun b => ?_
  obtain ⟨T, hT, hfT, -⟩ := spilloverDTC_ode_reach (X := max b (f 0) + 1) ha hpos hf
    (by linarith [le_max_right b (f 0)])
  refine ⟨T, fun t ht => ?_⟩
  have := hmono.monotoneOn (mem_Ici.2 hT.le) (mem_Ici.2 (hT.le.trans ht)) ht
  linarith [le_max_left b (f 0)]

end SpilloverODE

section SpilloverDirection

/-- Acemoglu, Proposition 15.7 and Exercise 15.12(1), MS pp. 588, 605: with `σ > 0` and `δσ < 1`,
`η_H N_H^δ π_H > η_L N_L^δ π_L` (ratio `> 1`) iff `N < N*`, and `< 1` iff `N > N*`: research is
directed at the relatively scarce technology. -/
theorem spilloverDTC_direction_stable {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hN : 0 < N) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ) (hds : δ * σ < 1) :
    (N < spilloverDTC_Nstar η γ ε σ δ h → 1 < spilloverDTC_clearing η γ ε β σ δ N h) ∧
      (spilloverDTC_Nstar η γ ε σ δ h < N → spilloverDTC_clearing η γ ε β σ δ N h < 1) := by
  rw [spilloverDTC_clearing_eq hη hγ hN hh hβ hσ.ne' hds.ne]
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  have he : 0 < (1 - δ * σ) / σ := div_pos (by linarith) hσ
  refine ⟨fun hlt => Real.one_lt_rpow ((one_lt_div hN).2 hlt) he, fun hlt => ?_⟩
  exact Real.rpow_lt_one (by positivity) ((div_lt_one hN).2 hlt) he

/-- Acemoglu, Proposition 15.7 and Exercise 15.12(1), MS pp. 588, 605: with `σ > 0` and `δσ > 1`
the comparison is reversed: `H`-research is strictly more profitable iff `N > N*`: research is
directed at the relatively abundant technology. -/
theorem spilloverDTC_direction_unstable {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hN : 0 < N) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ) (hds : 1 < δ * σ) :
    (spilloverDTC_Nstar η γ ε σ δ h < N → 1 < spilloverDTC_clearing η γ ε β σ δ N h) ∧
      (N < spilloverDTC_Nstar η γ ε σ δ h → spilloverDTC_clearing η γ ε β σ δ N h < 1) := by
  rw [spilloverDTC_clearing_eq hη hγ hN hh hβ hσ.ne' hds.ne']
  have hS := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) hη hγ hh
  have he : (1 - δ * σ) / σ < 0 := div_neg_of_neg_of_pos (by linarith) hσ
  refine ⟨fun hlt => Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by positivity)
    ((div_lt_one hN).2 hlt) he, fun hlt => ?_⟩
  exact Real.rpow_lt_one_of_one_lt_of_neg ((one_lt_div hN).2 hlt) he

/-- Acemoglu, Exercise 15.12(1), MS p. 605: when (15.37) fails, the two free-entry conditions
cannot both hold with equality: `η_H N_H^δ π_H ≠ η_L N_L^δ π_L` whenever `N ≠ N*` (`δσ ≠ 1`). -/
theorem exercise_15_12_1 {η γ ε β σ δ N h : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hN : 0 < N)
    (hh : 0 < h) (hβ : β ≠ 0) (hσ : σ ≠ 0) (hds : δ * σ ≠ 1)
    (hne : N ≠ spilloverDTC_Nstar η γ ε σ δ h) :
    spilloverDTC_clearing η γ ε β σ δ N h ≠ 1 :=
  fun h1 => hne ((equation_15_37 hη hγ hN hh hβ hσ hds).1 h1)

end SpilloverDirection

section SpilloverProp157

/-- Acemoglu, Proposition 15.7, MS p. 588, case `σ < 1/δ`, `N_H(0)/N_L(0) < N*`: with all
scientists in `H`-research (`S_H = S`, `S_L = 0`, so `N_L ≡ N_L(0)`) and
`Ṅ_H = η_H N_L^{(1−δ)/2} N_H^{(1+δ)/2} S`, the ratio `N_H/N_L` reaches `N*` at a finite date `T`;
before `T` it is below `N*` and `H`-research is strictly the more profitable line, so this
allocation is consistent with free entry. -/
theorem proposition_15_7_stable_below {ηL ηH γ ε β σ δ h S NL0 : ℝ} {NH : ℝ → ℝ}
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : δ * σ < 1) (hS : 0 < S) (hNL0 : 0 < NL0) (hpos : ∀ t, 0 ≤ t → 0 < NH t)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt NH (ηH * NL0 ^ ((1 - δ) / 2) * NH t ^ ((1 + δ) / 2) * S) t)
    (h0 : NH 0 / NL0 < spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) :
    ∃ T, 0 < T ∧ NH T / NL0 = spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧
      ∀ t ∈ Ico 0 T, NH t / NL0 < spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧
        1 < spilloverDTC_clearing (ηH / ηL) γ ε β σ δ (NH t / NL0) h := by
  have hode' : ∀ t, 0 ≤ t →
      HasDerivAt NH ((ηH * NL0 ^ ((1 - δ) / 2) * S) * NH t ^ ((1 + δ) / 2)) t :=
    fun t ht => (hode t ht).congr_deriv (by ring)
  obtain ⟨T, hT, hfT, hbelow⟩ := spilloverDTC_ode_reach
    (X := spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h * NL0) (by positivity) hpos hode'
    ((div_lt_iff₀ hNL0).1 h0)
  refine ⟨T, hT, by rw [hfT]; field_simp, fun t ht => ?_⟩
  have hlt : NH t / NL0 < spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h :=
    (div_lt_iff₀ hNL0).2 (hbelow t ht)
  exact ⟨hlt, (spilloverDTC_direction_stable (div_pos hηH hηL) hγ
    (div_pos (hpos t ht.1) hNL0) hh hβ hσ hds).1 hlt⟩

/-- Acemoglu, Proposition 15.7, MS p. 588, case `σ < 1/δ`, `N_H(0)/N_L(0) > N*` (**corrected**:
the book prints `<` here): with all scientists in `L`-research (`N_H ≡ N_H(0)`) and
`Ṅ_L = η_L N_L^{(1+δ)/2} N_H^{(1−δ)/2} S`, the ratio `N_H/N_L` falls to `N*` at a finite date
`T`; before `T` it is above `N*` and `L`-research is strictly the more profitable line. -/
theorem proposition_15_7_stable_above {ηL ηH γ ε β σ δ h S NH0 : ℝ} {NL : ℝ → ℝ}
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : δ * σ < 1) (hS : 0 < S) (hNH0 : 0 < NH0) (hpos : ∀ t, 0 ≤ t → 0 < NL t)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt NL (ηL * NL t ^ ((1 + δ) / 2) * NH0 ^ ((1 - δ) / 2) * S) t)
    (h0 : spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h < NH0 / NL 0) :
    ∃ T, 0 < T ∧ NH0 / NL T = spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧
      ∀ t ∈ Ico 0 T, spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h < NH0 / NL t ∧
        spilloverDTC_clearing (ηH / ηL) γ ε β σ δ (NH0 / NL t) h < 1 := by
  have hNs := spilloverDTC_Nstar_pos (ε := ε) (σ := σ) (δ := δ) (div_pos hηH hηL) hγ hh
  have hode' : ∀ t, 0 ≤ t →
      HasDerivAt NL ((ηL * NH0 ^ ((1 - δ) / 2) * S) * NL t ^ ((1 + δ) / 2)) t :=
    fun t ht => (hode t ht).congr_deriv (by ring)
  have hL0 := hpos 0 le_rfl
  obtain ⟨T, hT, hfT, hbelow⟩ := spilloverDTC_ode_reach
    (X := NH0 / spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) (by positivity) hpos hode'
    (by rw [lt_div_iff₀ hNs]; rw [lt_div_iff₀ hL0] at h0; linarith)
  refine ⟨T, hT, by rw [hfT]; field_simp, fun t ht => ?_⟩
  have hLt := hpos t ht.1
  have hlt : spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h < NH0 / NL t := by
    have := hbelow t ht
    rw [lt_div_iff₀ hNs] at this
    rw [lt_div_iff₀ hLt]; linarith
  exact ⟨hlt, (spilloverDTC_direction_stable (div_pos hηH hηL) hγ (div_pos hNH0 hLt) hh hβ hσ
    hds).2 hlt⟩

/-- Acemoglu, Proposition 15.7, MS p. 588, **printed second case refuted**: the book says that if
`N_H(0)/N_L(0) < N*` then `Z_H = 0` and `Z_L > 0` (research only in the `L` line). With `σ < 1/δ`
this is impossible: below `N*`, `H`-research is strictly more profitable, so free entry rules out
active `L`-research with idle `H`-research (instance `δ = 0`, `σ = 3/2`, `β = 1/2`,
`η = γ = h = 1`, `N = 1/2 < N* = 1`). -/
theorem proposition_15_7_printed_false :
    ¬ ∀ η γ ε β σ δ N h : ℝ, 0 < η → 0 < γ → 0 < N → 0 < h → 0 < β → 0 < σ → δ * σ < 1 →
      N < spilloverDTC_Nstar η γ ε σ δ h → spilloverDTC_clearing η γ ε β σ δ N h ≤ 1 := by
  intro H
  have hS : spilloverDTC_Nstar 1 1 2 (3 / 2) 0 1 = 1 := by simp [spilloverDTC_Nstar]
  have h1 := H 1 1 2 (1 / 2) (3 / 2) 0 (1 / 2) 1 one_pos one_pos (by norm_num) one_pos
    (by norm_num) (by norm_num) (by norm_num) (by rw [hS]; norm_num)
  have h2 := (spilloverDTC_direction_stable (η := 1) (γ := 1) (ε := 2) (β := 1 / 2) (σ := 3 / 2)
    (δ := 0) (N := 1 / 2) (h := 1) one_pos one_pos (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num)).1 (by rw [hS]; norm_num)
  linarith

/-- Acemoglu, Proposition 15.7, MS p. 588, case `σ > 1/δ`, `N_H(0)/N_L(0) > N*`: along the path
with only `H`-research, `N_H/N_L` stays above `N*`, `H`-research stays strictly the more
profitable line, and `N_H/N_L → ∞`. -/
theorem proposition_15_7_unstable_above {ηL ηH γ ε β σ δ h S NL0 : ℝ} {NH : ℝ → ℝ}
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : 1 < δ * σ) (hS : 0 < S) (hNL0 : 0 < NL0) (hpos : ∀ t, 0 ≤ t → 0 < NH t)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt NH (ηH * NL0 ^ ((1 - δ) / 2) * NH t ^ ((1 + δ) / 2) * S) t)
    (h0 : spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h < NH 0 / NL0) :
    (∀ t, 0 ≤ t → spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h < NH t / NL0 ∧
        1 < spilloverDTC_clearing (ηH / ηL) γ ε β σ δ (NH t / NL0) h) ∧
      Tendsto (fun t => NH t / NL0) atTop atTop := by
  have hode' : ∀ t, 0 ≤ t →
      HasDerivAt NH ((ηH * NL0 ^ ((1 - δ) / 2) * S) * NH t ^ ((1 + δ) / 2)) t :=
    fun t ht => (hode t ht).congr_deriv (by ring)
  have hmono := spilloverDTC_ode_strictMono (by positivity) hpos hode'
  refine ⟨fun t ht => ?_, (spilloverDTC_ode_tendsto (by positivity) hpos hode').atTop_div_const
    hNL0⟩
  have hge : NH 0 / NL0 ≤ NH t / NL0 :=
    div_le_div_of_nonneg_right (hmono.monotoneOn (Set.mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht) hNL0.le
  have hlt := h0.trans_le hge
  exact ⟨hlt, (spilloverDTC_direction_unstable (div_pos hηH hηL) hγ (div_pos (hpos t ht) hNL0) hh
    hβ hσ hds).1 hlt⟩

/-- Acemoglu, Proposition 15.7, MS p. 588, case `σ > 1/δ`, `N_H(0)/N_L(0) < N*`: along the path
with only `L`-research, `N_H/N_L` stays below `N*`, `L`-research stays strictly the more
profitable line, and `N_H/N_L → 0`. -/
theorem proposition_15_7_unstable_below {ηL ηH γ ε β σ δ h S NH0 : ℝ} {NL : ℝ → ℝ}
    (hηL : 0 < ηL) (hηH : 0 < ηH) (hγ : 0 < γ) (hh : 0 < h) (hβ : β ≠ 0) (hσ : 0 < σ)
    (hds : 1 < δ * σ) (hS : 0 < S) (hNH0 : 0 < NH0) (hpos : ∀ t, 0 ≤ t → 0 < NL t)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt NL (ηL * NL t ^ ((1 + δ) / 2) * NH0 ^ ((1 - δ) / 2) * S) t)
    (h0 : NH0 / NL 0 < spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h) :
    (∀ t, 0 ≤ t → NH0 / NL t < spilloverDTC_Nstar (ηH / ηL) γ ε σ δ h ∧
        spilloverDTC_clearing (ηH / ηL) γ ε β σ δ (NH0 / NL t) h < 1) ∧
      Tendsto (fun t => NH0 / NL t) atTop (𝓝 0) := by
  have hode' : ∀ t, 0 ≤ t →
      HasDerivAt NL ((ηL * NH0 ^ ((1 - δ) / 2) * S) * NL t ^ ((1 + δ) / 2)) t :=
    fun t ht => (hode t ht).congr_deriv (by ring)
  have hmono := spilloverDTC_ode_strictMono (by positivity) hpos hode'
  refine ⟨fun t ht => ?_,
    (spilloverDTC_ode_tendsto (by positivity) hpos hode').const_div_atTop NH0⟩
  have hle : NH0 / NL t ≤ NH0 / NL 0 :=
    div_le_div_of_nonneg_left hNH0.le (hpos 0 le_rfl)
      (hmono.monotoneOn (Set.mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht)
  have hlt := hle.trans_lt h0
  exact ⟨hlt, (spilloverDTC_direction_unstable (div_pos hηH hηL) hγ (div_pos hNH0 (hpos t ht)) hh
    hβ hσ hds).2 hlt⟩

end SpilloverProp157

end Acemoglu.DirectedTechnicalChange
